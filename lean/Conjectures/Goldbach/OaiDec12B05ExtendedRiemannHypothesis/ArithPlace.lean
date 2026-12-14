import Mathlib.Topology.Algebra.Group.Units
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.Convergence

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean -/
section

/- # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`). -/

section
noncomputable section

-- APIs intended for uniform use over number fields

open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := inferInstanceAs (AddGroup.FG (𝓞 K))
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := inferInstanceAs (AddGroup.FG (𝓞 K))
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ := {
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩, add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _) }

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

/- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

/- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

/- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl

@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

namespace Place

variable (v : Place K)

lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)

/- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance : NormedField v.Completion :=
  letI : NormedField v.Completion := v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  by
    change ‖algebraMap K v.abv.Completion x‖ = v.abv x
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
    rfl

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp (AbsoluteValue.Completion.denseRange_coe v.abv) e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  refine ⟨y.ofAbs, congrArg v.completionEquiv.symm ?_⟩
  exact AbsoluteValue.Completion.algebraMap_def (v := v.abv) y.ofAbs

instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

/- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp
      ((AbsoluteValue.Completion.toCompletion (v := v.abv)).comp v.completionEquiv.toRingHom)

lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp
    ((AbsoluteValue.Completion.isometry_toCompletion v.abv).comp v.completionEquiv_isometry)

@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  by
    change UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
      (v.isometry_comp_withAbs f hf).continuous
      ((algebraMap K v.abv.Completion x).toCompletion) = f x
    rw [AbsoluteValue.Completion.toCompletion_algebraMap]
    exact UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
      (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Value.lean -/
section

/- # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support. -/

section
noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp only [WithZero.log_exp]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp, add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime

@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

namespace Place

variable (v : Place K)

@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..

lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)

lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)

lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim

instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype

lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩

instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype

lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm

instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Padic.lean -/
section

/- # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal. -/

section
noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

/- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose

@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]

variable {p}

lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp

@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩

variable (v : PPlace K p)

lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm

lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm

instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]

variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)

instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩

instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _

lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional

lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)

lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy

lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x

lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)

/- Extend a field embedding to a completion. -/
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose

@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x

variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)

/- A chosen embedding into an algebraic closure of ℚ_p. -/
def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val

@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property

@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x

lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ

lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]

end PPlace

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]

end PPlace

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Below.lean -/
section

/- # Sets of places above finite primes -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

/- Finite places over `p`. -/
def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset

variable {K}

@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

variable (K) in
lemma pPlaces_nonempty (p : ℕ) [Fact p.Prime] : (pPlaces K p).Nonempty := by
  let v : PPlace K p := Classical.ofNonempty
  exact ⟨v.1, mem_pPlaces.mpr v.2⟩

variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  exact ⟨w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding⟩

/- Finite places over a finite set of finite places. -/
def overPlaces (f : K →+* L) (S : Finset (FinPlace K)) : Finset (FinPlace L) :=
  (S.biUnion fun v => pPlaces L v.resPrime.val).filter fun w => w.comap f ∈ S

@[simp] lemma mem_overPlaces {f : K →+* L} {S : Finset (FinPlace K)} {w : FinPlace L} :
    w ∈ overPlaces f S ↔ w.comap f ∈ S := by
  rw [overPlaces, Finset.mem_filter, Finset.mem_biUnion]
  exact and_iff_right_of_imp fun h => ⟨_, h, by simp⟩

lemma overPlaces_mono (f : K →+* L) : Monotone (overPlaces f) := by
  intro S T h w
  rw [mem_overPlaces, mem_overPlaces]
  exact fun hw => h hw

@[simp] lemma overPlaces_pPlaces (f : K →+* L) (p : ℕ) :
    overPlaces f (pPlaces K p) = pPlaces L p := by
  ext
  simp

lemma card_overPlaces_le (f : K →+* L) (S : Finset (FinPlace K)) :
    (overPlaces f S).card ≤ S.card * Module.finrank ℚ L := by
  unfold overPlaces
  refine (Finset.card_filter_le ..).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => ?_)
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  exact card_pPlaces_le L v.resPrime.val

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean -/
section

/- # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ. -/

section
noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl

lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl

def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom

lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)

@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  by
    change InfinitePlace.Completion.extensionEmbedding v
      (equivMathlib v (algebraMap K (Place.inf v).Completion x)) = v.embedding x
    rw [AlgEquiv.commutes]
    change InfinitePlace.Completion.extensionEmbedding v
      ((InfinitePlace.Completion.equiv v).symm (algebraMap K v.val.Completion x)) = v.embedding x
    rw [AbsoluteValue.Completion.algebraMap_def]
    exact InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)

@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x

variable {v}

def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _

lemma isometry_ringEquivReal (hv : v.IsReal) : Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)

def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

lemma ringEquivComplex_apply (hv : v.IsComplex) (x) :
    ringEquivComplex hv x = embedding v x := rfl

variable (v)

lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩

instance : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]

@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r

variable {v}

def equivReal (hv : v.IsReal) : (Place.inf v).Completion ≃ₐ[ℝ] ℝ where
  __ := ringEquivReal hv
  commutes' x := Complex.ofReal_injective
    ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x))

@[simp] lemma coe_equivReal (hv : v.IsReal) (x) :
    (equivReal hv x : ℂ) = embedding v x :=
  coe_ringEquivReal hv x

lemma isometry_equivReal (hv : v.IsReal) : Isometry (equivReal hv) :=
  isometry_ringEquivReal hv

@[simp] lemma norm_equivReal (hv : v.IsReal) (x) : ‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x

@[simp] lemma equivReal_algebraMap (hv : v.IsReal) (x : K) :
    equivReal hv (algebraMap K _ x) = InfinitePlace.embedding_of_isReal hv x :=
  Complex.ofReal_injective (by simp)

def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v

lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl

lemma isometry_equivComplex (hv : v.IsComplex) : Isometry (equivComplex hv) :=
  isometry_embedding v

@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _

@[simp] lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _

variable (v)

lemma finrank : Module.finrank ℝ (Place.inf v).Completion = v.mult := by
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq, Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

instance : FiniteDimensional ℝ (Place.inf v).Completion :=
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)

lemma proper : ProperSpace (Place.inf v).Completion := inferInstance

end Place.Infinity

/- A chosen square root of -1. -/
structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1

namespace RootI
open NumberField.InfinitePlace

variable (i : RootI K) (v : InfinitePlace K)
include i

section
omit i
variable {A B : Type*} [Field A] [Field B]

def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]

@[simp] lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl

end

omit [NumberField K] in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]

omit [NumberField K] in
lemma mult_eq : v.mult = 2 := mult_isComplex ⟨v, i.isComplex v⟩

lemma exists_equiv : ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]

def algEquiv : (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose

def equiv : (Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv

def embedding : K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)

lemma isometry_equiv : Isometry (i.equiv v) :=
  (i.exists_equiv v).choose_spec.1

@[simp] lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2

@[simp] lemma equiv_algebraMap (x : K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl

@[simp] lemma equiv_algebraMap_real (x : ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x

lemma algEquiv_apply (x) :
    i.algEquiv v x = i.equiv v x := rfl

@[simp] lemma norm_equiv (x) : ‖i.equiv v x‖ = ‖x‖ :=
  (i.isometry_equiv v).norm_map_of_map_zero (map_zero _) x

@[simp] lemma norm_equiv_symm (x) : ‖(i.equiv v).symm x‖ = ‖x‖ := by
  rw [← i.norm_equiv v, RingEquiv.apply_symm_apply]

@[simp] lemma norm_embedding (x) : ‖i.embedding v x‖ = v x := by
  rw [← equiv_algebraMap, norm_equiv, Place.norm_algebraMap]
  rfl

@[simp] lemma mk_embedding : InfinitePlace.mk (i.embedding v) = v :=
  InfinitePlace.ext _ _ (i.norm_embedding v)

lemma embedding_injective : Function.Injective i.embedding :=
  Function.LeftInverse.injective (i.mk_embedding)

lemma embedding_eq_iff (σ : K →+* ℂ) :
    i.embedding v = σ ↔ InfinitePlace.mk σ = v ∧ σ i.val = Complex.I := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨i.mk_embedding _, i.embedding_val _⟩
  · rintro ⟨h, hs⟩
    rcases InfinitePlace.mk_eq_iff.mp ((i.mk_embedding v).trans h.symm) with e | e
    · exact e
    · rw [←e, ComplexEmbedding.conjugate_coe_eq, i.embedding_val, Complex.conj_I] at hs
      exfalso
      exact (neg_ne_self.mpr Complex.I_ne_zero) hs

lemma embedding_mk (σ : K →+* ℂ) (hσ : σ i.val = Complex.I) :
    i.embedding (.mk σ) = σ :=
  (i.embedding_eq_iff _ _).mpr ⟨rfl, hσ⟩

lemma embedding_comap (f : K →+* L) (w : InfinitePlace L) :
    i.embedding (w.comap f) = ((i.map f).embedding w).comp f := by
  rw [embedding_eq_iff, ← InfinitePlace.comap_mk, mk_embedding]
  exact ⟨rfl, (i.map f).embedding_val w⟩

lemma embedding_map_apply (f : K →+* L) (w : InfinitePlace L) (x : K) :
    (i.map f).embedding w (f x) = i.embedding (w.comap f) x :=
  RingHom.congr_fun (i.embedding_comap f w).symm x

lemma place_abv (w : Place K) : w.abv i.val = 1 := by
  apply (sq_eq_sq₀ (w.abv.nonneg _) zero_le_one).mp
  rw [← map_pow, i.sq]
  simp

lemma infinitePlace_apply : v i.val = 1 := i.place_abv (.inf v)

end RootI

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Approx.lean -/
section

/- # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees. -/

section
noncomputable section

open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

instance (v : Place K) : ProperSpace v.Completion := by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩ : PPlace K w.resPrime.val)

private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)

lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩

lemma denseRange_diagonal (K : Type*) [Field K] [NumberField K] :
    DenseRange (algebraMap K ((v : Place K) → v.Completion)) :=
  denseRange_algebraMap_pi injective_id

lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi

end Place

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le

/- Approximate at every finite place. The targets are integral and the radii
are at least one at all but finitely many places. -/
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2

lemma approx_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : K, (∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s, v.abv x ≤ 1 := by
  let R v := if v ∈ s then ε v / 2 else 1
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩ := strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x, fun v hv => ?_, fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv] using hx v

lemma approx_integer_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion) (ha : ∀ v ∈ s, ‖a v‖ ≤ 1)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : 𝓞 K, ∀ v ∈ s, ‖algebraMap K _ (x:K) - a v‖ < ε v := by
  obtain ⟨x,hx,hx'⟩ := approx_set hs a (ε := fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi : IsIntegral ℤ x := by
    rw [isIntegral_iff]
    intro v
    by_cases hv : v ∈ s
    · have h := IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel, Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩, fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩

variable (v : FinPlace K)

lemma approx_integer (a : v.place.Completion) (ha : ‖a‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : 𝓞 K, ‖algebraMap K _ (x:K) - a‖ < ε := by
  obtain ⟨x,hx⟩ := approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε := fun _ => ε) (fun _ _ => hε)
  exact ⟨x, by simpa using hx v rfl⟩

lemma exists_abv_eq_norm (a : v.place.Completion) : ∃ x, v.abv x = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨x,hx⟩ := v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm, dist_eq_norm] at hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel, Place.norm_algebraMap, max_eq_right hx.le] at e
  exact ⟨x,e⟩

lemma norm_eq_step {a : v.place.Completion} (ha : a ≠ 0) :
    ∃ n : ℤ, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  have hx0 : x ≠ 0 := v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_, hx.symm.trans (v.abv_eq_step hx0)⟩

lemma norm_lt_step_iff (a : v.place.Completion) : ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]

lemma exists_norm_eq_step_zpow (n : ℤ) : ∃ a : v.place.Completion, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x, by simpa⟩

end FinPlace

/- ### Fractional ideals and radii -/

open FractionalIdeal

abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

/- Local radius of a fractional ideal: the maximum absolute value it attains. -/
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := ite_eq_left rfl
  map_one' := by rw [ite_eq_right one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

lemma eventually_radius (hI : I ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, v.radius I = 1 := by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI, hv, neg_zero, zpow_zero]

lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)

lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩

lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp

lemma approx_fracIdeal (hI : I ≠ 0) (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ v, ‖a v‖ ≤ v.radius I) {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x ∈ I, ∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v := by
  let R v := if v ∈ s then min (ε v / 2) (v.radius I) else v.radius I
  have ha' : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1 :=
    (eventually_radius hI).mono fun v hv => (ha v).trans hv.le
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · exact (lt_min (half_pos (hε v hv)) (v.radius_pos hI)).trans_le (ite_eq_left hv).symm.le
    · exact (v.radius_pos hI).trans_le (ite_eq_right hv).symm.le
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  obtain ⟨x,hx⟩ := strong_approx a ha' hR (by
    filter_upwards [hs', eventually_radius hI] with v hv e; simp [R,hv,e])
  refine ⟨x, mem_iff_le_radius.mpr fun v => ?_, fun v hv => ?_⟩
  · have h := IsUltrametricDist.norm_add_le_max (algebraMap K _ x - a v) (a v)
    rw [sub_add_cancel, Place.norm_algebraMap] at h
    exact h.trans (max_le ((hx v).trans (by unfold R; split <;> simp)) (ha v))
  · have h := hx v
    simp [R,hv] at h
    exact h.1.trans_lt (half_lt_self (hε v hv))

lemma exists_abv_eq_radius (I : FracIdeal K) : ∃ x ∈ I, v.abv x = v.radius I := by
  rcases eq_or_ne I 0 with rfl | hI
  · exact ⟨0, by simp, by simp⟩
  choose a ha using (fun w : FinPlace K =>
    show ∃ y : w.place.Completion, ‖y‖ = w.radius I by
      rw [radius_eq _ hI]
      exact w.exists_norm_eq_step_zpow _)
  obtain ⟨x,hx,h⟩ := approx_fracIdeal hI a (fun w => (ha w).le) (Set.finite_singleton v)
    (ε := fun w => w.radius I) (fun w _ => w.radius_pos hI)
  have hlt : ‖algebraMap K _ x - a v‖ < ‖a v‖ := (h v rfl).trans_le (ha v).ge
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, ha, Place.norm_algebraMap] at e
  exact ⟨x,hx,e⟩

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

/- Round down a log-radius, in steps. -/
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋

@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]

lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]

lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl

lemma exp_lt_step_floorLog_mul (r : ℝ) :
    Real.exp r < v.step ^ (v.floorLog r) * v.step := by
  rw [← zpow_add_one₀ v.step_pos.ne', ← not_le, ← le_floorLog_iff]
  exact not_le_of_gt (lt_add_one _)

lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]

lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))

/- Fractional ideal of a box. The input should have finite support. -/
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))

lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))

variable {R : FinPlace K → ℝ}

lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])

lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]

lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]

lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]

end FinPlace

/- ### Maps on completions -/

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {u : Place M} {v : Place K} {w : Place L}

lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w := by
  subst v
  exact ext (by simp)

lemma continuous_ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g : v.Completion →+* E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g :=
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))

/- Map on completions when one place extends another. -/
def map (i : K →+* L) (h : w.comap i = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _

lemma map_isometry (i : K →+* L) (h : w.comap i = v) : Isometry (map i h) :=
  v.extend_isometry _ _

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..

lemma continuous_map (i : K →+* L) (h : w.comap i = v) : Continuous (map i h) :=
  (map_isometry i h).continuous

@[simp] lemma map_id (v : Place K) :
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp)

lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  continuous_ringHom_ext (continuous_map _ _)
    ((continuous_map j h').comp (continuous_map i h)) (by simp)

lemma map_comp_apply (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) (x) :
    map (j.comp i) (comap_comp_eq h h') x = map j h' (map i h x) :=
  RingHom.congr_fun (map_comp i j h h') _

lemma map_symm_apply_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x := by
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.Completion ≃+* w.Completion where
  __ := map e.toRingHom h
  invFun := map e.symm.toRingHom (comap_symm_eq e h)
  left_inv := map_symm_apply_apply e h
  right_inv := map_symm_apply_apply e.symm (comap_symm_eq e h)

lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

/- Not an instance; scalar extension between compatible completions. -/
abbrev mapAlgebra (i : K →+* L) (h : w.comap i = v) :
    NormedAlgebra v.Completion w.Completion where
  toAlgebra := (map i h).toAlgebra
  norm_smul_le x y := by
    change ‖map i h x * y‖ ≤ _
    rw [norm_mul, norm_map]

lemma mapAlgebra_finite (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    FiniteDimensional v.Completion w.Completion := by
  let := mapAlgebra i h
  exact FiniteDimensional.of_locallyCompactSpace _

lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]

lemma map_commutes_real (i : K →+* L) {z : InfinitePlace K} {z' : InfinitePlace L}
    (h : (inf z').comap i = inf z) (y : ℝ) :
    map i h (algebraMap ℝ _ y) = algebraMap ℝ _ y :=
  map_commutes_of_dense Rat.denseRange_cast _ _ _

set_option synthInstance.maxHeartbeats 200000 in
lemma deg_eq_mul_finrank (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    w.deg = v.deg * Module.finrank v.Completion w.Completion := by
  subst v
  cases w with
  | inf z =>
    let v := inf (z.comap i)
    let := mapAlgebra (v := v) (w := inf z) i rfl
    have : IsScalarTower ℝ v.Completion (inf z).Completion :=
      IsScalarTower.of_algebraMap_eq (fun y =>
        (map_commutes_real (z' := z) (z := z.comap i) i rfl y).symm)
    change z.mult = (z.comap i).mult * Module.finrank v.Completion (inf z).Completion
    simpa only [v, Infinity.finrank] using
      (Module.finrank_mul_finrank ℝ v.Completion (inf z).Completion).symm
  | fin z =>
    let p := z.resPrime.val
    have : Fact p.Prime := ⟨z.resPrime.property⟩
    let y : PPlace L p := ⟨z,rfl⟩
    let x := y.comap i
    let := mapAlgebra (v := x.place) (w := y.place) i rfl
    have : IsScalarTower ℚ_[p] x.place.Completion y.place.Completion :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (map_commutes_of_dense (v := x.place) (w := y.place)
          (Padic.denseRange_ratCast p) i rfl a).symm)
    change y.val.deg = x.val.deg * Module.finrank x.place.Completion y.place.Completion
    simpa only [PPlace.finrank] using
      (Module.finrank_mul_finrank ℚ_[p] x.place.Completion y.place.Completion).symm

section
variable (K) [Algebra K L]

/- Non-instance for a subfield acting. -/
abbrev subAlgebra (w : Place L) : Algebra K w.Completion :=
  Algebra.compHom _ (algebraMap K L)

omit [NumberField K] in
lemma subAlgebra_tower (w : Place L) :
    letI := w.subAlgebra K
    IsScalarTower K L w.Completion := by
  let := w.subAlgebra K
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end

lemma mapAlgebra_tower [Algebra K L] [Algebra K w.Completion]
    [IsScalarTower K L w.Completion] (h : w.comap (algebraMap K L) = v) :
    letI := mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion := by
  let := mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)

end Place

namespace PPlace

variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}

lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)

lemma place_comap (i : K →+* L) (w : PPlace L p) :
    (w.comap i).place = w.place.comap i := rfl

lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm

@[simp] lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id

lemma comap_comp (j : L →+* M) (i : K →+* L) (u : PPlace M p) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  place_injective (u.place.comap_comp j i)

lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))

variable [Fact p.Prime]

def map (i : K →+* L) (h : w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.map i ((comap_eq_iff i).mp h)
  commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _

lemma map_apply (i : K →+* L) (h : w.comap i = v) (x) :
    map i h x = Place.map i ((comap_eq_iff i).mp h) x := rfl

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : ‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x

@[simp] lemma map_id (v : PPlace K p) :
    map (RingHom.id K) v.comap_id = AlgHom.id _ _ :=
  v.algHom_ext (by simp)

lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  v.algHom_ext (by simp)

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.mapEquiv e ((comap_eq_iff _).mp h)
  commutes' := (map e.toRingHom h).commutes

lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

end PPlace

namespace RootI

open Place

variable (i : RootI K) (j : K →+* L) (w : InfinitePlace L)

lemma equiv_map (x : (inf (w.comap j)).Completion) :
    (i.map j).equiv w (Place.map j (w := inf w) (v := inf (w.comap j)) rfl x) =
      i.equiv (w.comap j) x := by
  refine (inf (w.comap j)).denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((isometry_equiv _ _).continuous.comp (continuous_map _ _))
      (isometry_equiv _ _).continuous
  · intro a
    erw [Place.map_algebraMap j (v := inf (w.comap j)) (w := inf w) rfl a]
    exact i.embedding_map_apply j w a

lemma map_equiv_symm (z : ℂ) :
    Place.map j (w := inf w) (v := inf (w.comap j)) rfl ((i.equiv (w.comap j)).symm z) =
      ((i.map j).equiv w).symm z :=
  ((i.map j).equiv w).injective (by rw [equiv_map]; simp)

end RootI

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Place/Relative.lean -/
section

/- # Relative places, orders, local norms -/

section
noncomputable section

open NumberField Function Filter

namespace OAI.NumberTheory.Transcendence.Arith

variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

instance [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)

omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    g • w = w.comap (g.symm : L →+* L) := rfl

end Place

namespace FinPlace

instance [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))

omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    g • w = w.comap (g.symm : L →+* L) := rfl

def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)

def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)

end FinPlace

namespace Place

def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg

/- Multiplicative group embedding into the completion. -/
def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom

@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl

variable {i : K →+* L} {v : Place K} {w : Place L}

/- Completion map on units. -/
def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom

/- Local field norm on units. -/
def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)

end Place

namespace FinPlace
open Place
variable (v : FinPlace K)

/- Normalized discrete valuation (positive for small elements). -/
def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose

lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec

lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]

@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]

@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]

def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul

lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩

def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose

@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec

end FinPlace
end OAI.NumberTheory.Transcendence.Arith

end
end

end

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

/- OAI/NumberTheory/Transcendence/Arith/Artin/AnalyticDedekind.lean -/
section

/- # Dedekind zeta and ideals -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Filter
open scoped Topology

namespace Artin.Dedekind

variable (K : Type) [Field K] [NumberField K]

def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (I.absNorm : ℂ) ^ (-s)

abbrev count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

variable {s : ℂ}

lemma lsum (hs : 1 < s.re) : LSeriesSummable (fun n => count K n) s := by
  obtain ⟨x,hx,hx'⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs))).exists
  have h : LSeriesSummable (fun n => count K n) x := by
    by_contra hn
    exact right_ne_zero_of_mul hx (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx'))

lemma weight_sum (hs : 1 < s.re) : HasSum (weight K s) (dedekindZeta K s) := by
  let T (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let e : (Σ n, T n) ≃ Ideal (𝓞 K) := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
  have hfin (n) : Finite (T n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let ft (n) := Fintype.ofFinite (T n)
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  apply e.hasSum_iff.mp
  have hw : weight K s ∘ e = (fun i => (i.1 : ℂ)^(-s)) := by
    funext ⟨n,I⟩; change ((I.val.absNorm : ℕ) : ℂ)^_ = _
    rw [I.prop]
  let f (n : ℕ) := LSeries.term (fun n => count K n) s n
  have hf (n) : f n = (Nat.card (T n) : ℂ) * (n : ℂ)^(-s) := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv]
    unfold f LSeries.term; split
    · subst n; simp [Complex.zero_cpow hz]
    rfl
  have hsum : Summable f := lsum K hs
  rw [hw]
  let g (i : Σ n, T n) := (i.1 : ℂ)^(-s)
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg (fun i => norm_nonneg (g i)) |>.mpr
      ⟨fun _ => (hasSum_fintype _).summable, hsum.norm.congr (fun n => ?_)⟩).of_norm
    rw [hf]; simp [g]
  apply hg.hasSum_iff.mpr
  rw [hg.tsum_sigma]
  change _ = ∑' n, f n
  exact tsum_congr fun n => by rw [hf]; simp [g]

open scoped Classical
variable {K}

def omitWeight (S : Finset (FinPlace K)) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then weight K s I else 0

lemma omitWeight_le (S : Finset (FinPlace K)) (I) :
    ‖omitWeight S s I‖ ≤ ‖weight K s I‖ := by unfold omitWeight; split <;> simp

lemma weight_insert (S : Finset (FinPlace K)) {v} (hv : v ∉ S) (I) :
    omitWeight S s (v.asIdeal * I) = weight K s v.asIdeal * omitWeight S s I := by
  have he : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ S, ¬ w.asIdeal ∣ I) := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    have h : ¬ w.asIdeal ∣ v.asIdeal := fun hd =>
      hv ((IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le (w.isPrime.ne_top) (Ideal.dvd_iff_le.mp hd))).symm ▸ hw)
    simp only [w.prime.dvd_mul,h,false_or]
  rw [omitWeight, omitWeight]
  simp only [he]; split
  · simp [weight,Complex.natCast_mul_natCast_cpow]
  · rw [mul_zero]

lemma excise (S : Finset (FinPlace K)) (hs : 1 < s.re) :
    ∑' I, omitWeight S s I =
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s := by
  have hw (T) : Summable (omitWeight T s) :=
    (weight_sum K hs).summable.norm.of_norm_bounded (omitWeight_le T)
  induction S using Finset.induction_on with
  | empty => simpa [omitWeight] using (weight_sum K hs).tsum_eq
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv,mul_assoc,← ih,sub_mul,one_mul]
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← (hw S).tsum_sub (hw _)]
    have hj := mul_right_injective₀ v.prime.ne_zero
    rw [← hj.tsum_eq (f := fun I => omitWeight S s I - omitWeight (insert v S) s I)]
    · rw [← tsum_mul_left]
      refine tsum_congr fun I => ?_
      rw [weight_insert S hv, show omitWeight (insert v S) s (v.asIdeal * I) = 0 from
        ite_eq_right (fun h => h v (by simp) (dvd_mul_right ..)),sub_zero]
    · intro I hI
      by_cases hd : v.asIdeal ∣ I
      · obtain ⟨J,rfl⟩ := hd
        exact ⟨J,rfl⟩
      · simp [omitWeight,hd] at hI

variable (K)

lemma excise_tendsto (hs : 1 < s.re) :
    Tendsto (fun S : Finset (FinPlace K) =>
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s) atTop (𝓝 1) := by
  simp_rw [← fun S => excise S hs]
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 from by simp]
  refine tendsto_tsum_of_dominated_convergence (weight_sum K hs).summable.norm
    (fun I => ?_) (Eventually.of_forall omitWeight_le)
  refine tendsto_nhds_of_eventually_eq ?_
  split
  · next h =>
    subst I
    exact Eventually.of_forall fun S => by
      rw [omitWeight,ite_eq_left (fun v _ => v.prime.not_dvd_one)]; simp [weight]
  next hi =>
    by_cases hz : I = 0
    · have h : s ≠ 0 := by rintro rfl; norm_num at hs
      subst I
      exact Eventually.of_forall fun S => by simp [omitWeight,weight,h]
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal I (by simpa using hi)
    let v : FinPlace K := ⟨M,hM.isPrime,ne_bot_of_le_ne_bot hz hm⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (FinPlace K))] with S hS
    exact ite_eq_right (fun h => h v (hS (by simp)) (Ideal.dvd_iff_le.mpr hm))

theorem euler (hs : 1 < s.re) :
    HasProd (fun v : FinPlace K => (1 - weight K s v.asIdeal)⁻¹) (dedekindZeta K s) := by
  have h := excise_tendsto K hs
  rw [← div_one (dedekindZeta K s)]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.div h one_ne_zero)
  filter_upwards [h.eventually_ne one_ne_zero] with S hS
  dsimp
  rw [Finset.prod_inv_distrib, mul_comm _ (dedekindZeta K s), ← div_div,
    div_self (right_ne_zero_of_mul hS), one_div]

variable {K}

theorem transport {F : Type} [Field F] [NumberField F] (e : F ≃+* K) :
    dedekindZeta F = dedekindZeta K := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply,Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

end Artin.Dedekind

end OAI.NumberTheory.Transcendence

end
end

end
