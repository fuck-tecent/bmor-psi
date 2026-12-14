import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Dirichlet.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/- The residue function `r` of a prime-weight Dirichlet series in
the half-plane of interest. More precisely, we exhibit a meromorphic
continuation `F` with at most simple poles. At poles `F` returns the
regular part (constant term); this convention is convenient for
taking linear combinations. -/
def HasResidues (w : Nat.Primes → ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s - z)) z) ∧
    (∀ z : ℂ, 1 < z.re → r z = 0 ∧
      HasSum (fun p => w p * Complex.exp ((1 - z) * ↑(Real.log p.val))) (F z))

open scoped Classical in
/- Analytic properties of prime weights. The main term on the
boundary is normalized here with the field degree `d`. -/
structure PrimeAnalytic (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (d : ℕ) : Prop where
  hasResidues : HasResidues (fun p => w p) r
  boundary (z : ℂ) (hz : z.re = 1) : r z = if z = 1 then 1 / (d : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  le (p) : w p ≤ Real.log p.val / p.val

/- The numerical weight `d_p log p` from the local tensor estimate. -/
def dLog (p : Nat.Primes) : ℝ := ((p.val : ℝ) - 1) / p.val ^ 2 * Real.log p.val

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Frob.lean -/
section

/- # Frobenius and prime weights

The `mass` used here is the place sum on the left of (a:placeweight).
We'll directly express its Dirichlet series in terms of *abelian*
characters over a cyclic subextension. In particular there's no
need to choose a representative of a conjugacy class here. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/- The place is unramified, and `g` acts as *arithmetic* Frobenius.
Thus to get `h(x)^p ≡ x`, use `g = h⁻¹`. -/
def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal

/- The places above `p` with prescribed Frobenius. -/
def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)

theorem mem_frobPlaces {g : Gal(K/ℚ)} {p : Nat.Primes} {v : FinPlace K} :
    v ∈ frobPlaces g p ↔ v.resPrime = p ∧ IsFrob v g := by
  rw [frobPlaces, Finset.mem_filter, mem_pPlaces]
  exact and_congr_left fun _ => Nat.Primes.coe_nat_injective.eq_iff

/- Total place weight with prescribed Frobenius. -/
def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight

/- `mass` times the local weight `d_p log p`. -/
def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p

variable (K)

/- Completely split in `K`. -/
def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1

/- Analytic properties of all prime weights over `K`. -/
def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Band.lean -/
section

/- # Bands

Finite unions of nondegenerate closed intervals in the positive reals, with a chosen
partition into intervals (allowed to touch at endpoints). These are used for the
regular bands of Definition a:regular and as frequency sets of low signals. -/

section
noncomputable section

open Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/- A band, with its partition. -/
structure Band where
  intervals : Finset (ℝ × ℝ)
  pos : ∀ i ∈ intervals, 0 < i.1
  lt : ∀ i ∈ intervals, i.1 < i.2
  separated : ∀ i ∈ intervals, ∀ j ∈ intervals, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1

namespace Band

variable (B : Band)

/- Underlying set, union of the closed intervals. -/
def carrier : Set ℝ := ⋃ i ∈ B.intervals, Icc i.1 i.2

/- Number of intervals in the partition. -/
def card : ℕ := B.intervals.card

/- Length in log coordinates. -/
def logLength : ℝ := ∑ i ∈ B.intervals, (Real.log i.2 - Real.log i.1)

/- The closed intervals cover all positive numbers up to dilation by powers of `r`. -/
def Covers (r : ℝ) : Prop := ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * r ^ n ∈ B.carrier

/- Fundamental band: covering + exact logarithmic length. -/
structure Fundamental (r : ℝ) : Prop where
  covers : B.Covers r
  length : B.logLength = Real.log r

lemma mem_carrier {x : ℝ} : x ∈ B.carrier ↔ ∃ i ∈ B.intervals, x ∈ Icc i.1 i.2 := by
  simp only [carrier, mem_iUnion, exists_prop]

lemma interval_subset {i} (hi : i ∈ B.intervals) : Icc i.1 i.2 ⊆ B.carrier :=
  fun _ hx ↦ B.mem_carrier.mpr ⟨i, hi, hx⟩

lemma pos_of_mem {x} (hx : x ∈ B.carrier) : 0 < x := by
  obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hx
  exact (B.pos i hi).trans_le h.1

lemma isCompact : IsCompact B.carrier :=
  B.intervals.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

lemma finite_primes (s : ℝ) : {p : Nat.Primes | s * p.val ∈ B.carrier}.Finite := by
  by_cases hs : 0 < s
  · obtain ⟨a, ha⟩ := B.isCompact.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (a / s)
    refine ((Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp
    change p.val ≤ n
    exact_mod_cast ((le_div_iff₀' hs).mpr (ha hp)).trans hn.le
  · refine Set.finite_empty.subset ?_
    intro p hp
    exact ((B.pos_of_mem hp).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (Nat.cast_nonneg _))).elim

/- Primes whose scaled value lies in the band. -/
def primes (s : ℝ) : Finset Nat.Primes := (B.finite_primes s).toFinset

lemma mem_primes {s : ℝ} {p : Nat.Primes} :
    p ∈ B.primes s ↔ s * p.val ∈ B.carrier := by
  simp [primes]

/- Total prime weight in band at scale `s`. -/
def weight (s : ℝ) (w : Nat.Primes → ℝ) : ℝ := ∑ p ∈ B.primes s, w p

end Band

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Chebotarev.lean -/
section

/- # Qualitative Chebotarev input for activation

Activation (the manuscript's `r:boost` and choice of auxiliary split prime)
uses a consequence of the qualitative Chebotarev asymptotic for the fixed
Galois extension. In the `band` statement only the lower bound is needed.
No uniformity in the band (hence none in e.g. digit count).

See `ChebotarevProof` for the derivation from `FrobAnalytic`. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped Topology

structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean -/
section

/- # Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`. -/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/- Prime scale. -/
def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100

/- The fundamental band `L` and its trimmed core. -/
structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier
  buffer : ∀ x ∈ core.carrier, ∀ y : ℝ, |y - x| ≤ 1 / (m : ℝ)^100 → y ∈ interior L.carrier
  core_length : log q - 1 / (m : ℝ)^3 ≤ core.logLength

/- The band of dilations `H`. The constant `c` is a fixed positive real. -/
structure RegularH (b m : ℕ) (c : ℝ) (H : Band) : Prop where
  subset : H.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  le_card : c * log m ≤ H.card
  card_le : (H.card : ℝ) ≤ c⁻¹ * log m
  length : ∀ i ∈ H.intervals, c ≤ log i.2 - log i.1

/- Prime excess persists throughout `H` for the given weight. -/
def BandExcess (b m q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier, log q / d + (b : ℝ) / m ≤ core.weight (s / Xval b m) w

/- Parameters held fixed in asymptotics, apart from field data and `q`. -/
structure ScaleParams where
  J : ℕ
  J_large : 100000 ≤ J
  c : ℝ
  c_pos : 0 < c

/- Regular data at one scale, without field data. -/
structure Scale (q : ℕ) (P : ScaleParams) where
  b : ℕ
  m : ℕ
  u : ℕ
  b_ge : 2 ≤ b
  m_eq : m = b ^ P.J
  m_pow : m = q ^ u
  L : Band
  core : Band
  H : Band
  regL : RegularL b m q L core
  regH : RegularH b m P.c H

namespace Scale

/- Asymptotic filter: `b` hence `m` and `X` tending to infinity.
Nontriviality need not be assumed; the prime excess lemma produces frequent excess at its
chosen parameters. -/
def large (q : ℕ) (P : ScaleParams) : Filter (Scale q P) :=
  comap b atTop

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/- Prime scale. -/
def X : ℝ := Xval s.b s.m

lemma X_eq : s.X = (s.m : ℝ)^2 * (s.b : ℝ)^100 := rfl

lemma b_pos : 0 < s.b := lt_of_lt_of_le (by decide) s.b_ge

lemma b_le_m : s.b ≤ s.m := by
  rw [s.m_eq]
  simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ P.J from le_trans (by decide) P.J_large)

lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma u_pos : 0 < s.u := by
  by_contra! h
  exact absurd s.m_ge (by rw [s.m_pow, Nat.eq_zero_of_le_zero h]; simp)

lemma X_pos : 0 < s.X := by
  rw [s.X_eq]
  have := s.b_pos
  have := s.m_pos
  positivity

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b

lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b

lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m

lemma tendsto_X : Tendsto X (large q P) atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_m_real).atTop_mul_atTop₀
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_b_real)

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Excess.lean -/
section

/- # Prime excess -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/- Prime excess at a regular scale (equation a:excess).
`h` is the *inverse* of the selected arithmetic Frobenius.
The weight already includes `(p-1)/p^2 * log p`. -/
def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Defs.lean -/
section

/- # Widths, balanced generators and representatives: shared data

See “Widths and representatives” and “What one digit must do” in the manuscript.
`DigitPrime K` packages a principal degree-one unramified prime and auxiliary choices.
The residue maps take values in `ZMod`, convenient e.g. when cyclic additive structure
is used. Archimedean estimates use a width predicate: the second argument is a
**log width** (positive in final uses as a height allowance, not required positive
by the definition; impose nonnegativity separately when needed). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain

/- For elements of rings of integers (or `ℤ`), a bound at every embedding.
The ring-generic form makes it easy to use, e.g., on `ℤ` and `𝓞 K` together;
of course for some rings (e.g., a finite field) it would hold vacuously. -/
def WidthLE {R : Type*} [Semiring R] (x : R) (h : ℝ) : Prop :=
  ∀ σ : R →+* ℂ, ‖σ x‖ ≤ Real.exp h

/- Main-term log width per digit. -/
def digitCost (K : Type) [Field K] [NumberField K] (q : ℕ) : ℝ :=
  Real.log q / Module.finrank ℚ K

/- Data attached to a fixed digit prime.
`p` is the ideal over the rational prime `q`, generated by `α = β 1`.
`β j` generates the `j`th ideal power and is balanced at infinity. It needn't
equal the `j`th power of `α`. `red j` reduces to a canonical cyclic ring,
with `rep j` bounded-width representatives. The constant in the width
bounds is bundled data for easy use, fixed once the prime is fixed.
(In the construction it could be taken uniform in the prime.) -/
structure DigitPrime (K : Type) [Field K] [NumberField K] where
  q : ℕ
  prime_q : Nat.Prime q
  p : HeightOneSpectrum (𝓞 K)
  β : ℕ → 𝓞 K
  β_zero : β 0 = 1
  span_β (j) : Ideal.span {β j} = p.asIdeal ^ j
  red (j : ℕ) : 𝓞 K →+* ZMod (q ^ j)
  ker_red (j) : RingHom.ker (red j) = p.asIdeal ^ j
  rep (j : ℕ) : ZMod (q ^ j) → 𝓞 K
  red_rep (j) (x) : red j (rep j x) = x
  C : ℝ
  C_pos : 0 < C
  width_rep' (j) (x) : WidthLE (rep j x) (j * digitCost K q + C)
  width_β' (j) : WidthLE (β j) (j * digitCost K q + C)
  β_lower' (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp ((j : ℝ) * digitCost K q - C) ≤ ‖σ (β j)‖

/- Existence with arbitrarily large rational prime. -/
abbrev HasDigitPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ P : DigitPrime K, n < P.q

namespace DigitPrime

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

@[simp] lemma beta_at_zero : P.β 0 = 1 := P.β_zero

@[simp] lemma reduce_rep (j : ℕ) (x : ZMod (P.q ^ j)) : P.red j (P.rep j x) = x :=
  P.red_rep j x

instance : Fact (Nat.Prime P.q) := ⟨P.prime_q⟩

/- Main-term log width per digit. -/
abbrev c : ℝ := digitCost K P.q

/- Generator of the digit prime. -/
abbrev α : 𝓞 K := P.β 1

/- The residue map to the prime field. -/
def res : 𝓞 K →+* ZMod P.q :=
  (ZMod.ringEquivCongr (pow_one P.q)).toRingHom.comp (P.red 1)

/- Representatives modulo `α`. -/
def repOne : ZMod P.q → 𝓞 K :=
  fun x => P.rep 1 ((ZMod.ringEquivCongr (pow_one P.q)).symm x)

end DigitPrime

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobAPI.lean -/
section

/- # Frobenius and prime weights: elementary API

* Finite-place weights above a prime and their behavior on
  restriction to a subfield (finset versions).
* Bounds for `mass` and `primeWeight`.
* `mass` on the identity detects completely split primes. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]

lemma mem_pPlaces_iff {v : FinPlace K} {p : Nat.Primes} :
    v ∈ pPlaces K p.val ↔ v.resPrime = p :=
  mem_pPlaces.trans Subtype.ext_iff.symm

lemma finsum_pPlaces (p : Nat.Primes) (F : Place K → ℝ)
    (hF : ∀ v, F v ≠ 0 → v.base = some p) :
    ∑ᶠ v, F v = ∑ v ∈ pPlaces K p.val, F (.fin v) := by
  rw [finsum_eq_sum_of_support_subset F (s := (pPlaces K p.val).image Place.fin),
    Finset.sum_image]
  · exact fun _ _ _ _ => Place.fin.inj
  · rintro (v|v) hv
    · cases hF _ hv
    · exact Finset.mem_image.mpr
        ⟨v, mem_pPlaces_iff.mpr (Option.some.inj (hF _ hv)), rfl⟩

variable (K) in
lemma sum_weight_pPlaces (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight = 1 := by
  rw [← Place.sum_weight_base K (some p), finsum_pPlaces p]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [ite_eq_left (by simp [mem_pPlaces_iff.mp hv])]
  · intro v h
    exact of_not_not fun h' => h (ite_eq_right h')

lemma weight_fiber (i : k →+* K) {p : Nat.Primes}
    (u : FinPlace k) (hu : u ∈ pPlaces k p.val) :
    ∑ v ∈ (pPlaces K p.val).filter (fun v => v.comap i = u), v.place.weight =
      u.place.weight := by
  rw [← Place.sum_weight_comap i u.place, finsum_pPlaces p, Finset.sum_filter]
  · simp [Place.comap_fin]
  · intro v h
    split at h
    · rename_i he
      rw [← Place.base_comap i, he]
      simp [mem_pPlaces_iff.mp hu]
    · contradiction

/- Restricted places, weighted by normalized absolute local degree,
again have that distribution. -/
lemma weight_push (i : k →+* K) (p : Nat.Primes) (F : FinPlace k → ℂ) :
    ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) =
    ∑ u ∈ pPlaces k p.val, (u.place.weight : ℂ) * F u := by
  have hm : ∀ v ∈ pPlaces K p.val, v.comap i ∈ pPlaces k p.val := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← weight_fiber i u hu, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]

lemma IsFrob.pow_smul_sub_mem {v : FinPlace K} {h : Gal(K/ℚ)}
    (hf : IsFrob v h⁻¹) (x : 𝓞 K) :
    (h • x) ^ v.resPrime.val - x ∈ v.asIdeal := by
  simpa using neg_mem (hf.2 (h • x))

lemma mass_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ mass g p :=
  Finset.sum_nonneg fun v _ => v.place.weight_pos.le

lemma mass_le_one (g : Gal(K/ℚ)) (p : Nat.Primes) : mass g p ≤ 1 := by
  rw [← sum_weight_pPlaces K p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    fun v _ _ => v.place.weight_pos.le

lemma dLog_pos (p : Nat.Primes) : 0 < dLog p := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact mul_pos (div_pos (sub_pos.mpr hp) (by positivity)) (Real.log_pos hp)

lemma primeWeight_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ primeWeight g p :=
  mul_nonneg (mass_nonneg ..) (dLog_pos p).le

lemma primeWeight_le (g : Gal(K/ℚ)) (p : Nat.Primes) :
    primeWeight g p ≤ Real.log p.val / p.val := by
  refine (mul_le_of_le_one_left (dLog_pos p).le (mass_le_one g p)).trans ?_
  unfold dLog
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  field_simp
  nlinarith [Real.log_pos hp]

open Polynomial in
/- Absolute inertia degree one iff the residue-field Frobenius
is trivial. -/
lemma pow_fixed_iff (v : FinPlace K) :
    (∀ x : 𝓞 K, x - x ^ v.resPrime.val ∈ v.asIdeal) ↔ v.f = 1 := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := by
    rw [← Nat.card_eq_fintype_card]
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, v.absNorm_eq]
  simp only [← Ideal.Quotient.eq, map_pow]
  constructor
  · intro h
    by_contra hf
    have hp := v.resPrime.property.one_lt
    have heq : (X : Polynomial (𝓞 K ⧸ v.asIdeal)) = X ^ v.resPrime.val := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id ?_ ?_
      · intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        simpa using h x
      · rw [hc, natDegree_X, natDegree_X_pow, max_eq_right hp.le]
        simpa using Nat.pow_lt_pow_right hp
          (lt_of_le_of_ne v.f_pos (Ne.symm hf) : 1 < v.f)
    exact hp.ne (by simpa using congrArg natDegree heq)
  · intro h x
    rw [h, pow_one] at hc
    rw [← hc, FiniteField.pow_card]

lemma isFrob_one_iff (v : FinPlace K) :
    IsFrob v 1 ↔ v.deg = 1 := by
  simp [IsFrob, pow_fixed_iff, FinPlace.deg]

lemma Splits.exists_map {p : Nat.Primes} (h : Splits K p) :
    Nonempty (𝓞 K →+* ZMod p.val) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  have he := mem_pPlaces_iff.mp hv
  have hf : v.f = 1 := (mul_eq_one.mp (h v he)).2
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = p.val := by
    rw [← Nat.card_eq_fintype_card]
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    rw [v.absNorm_eq, hf, pow_one, he]
  exact ⟨(ZMod.ringEquivOfPrime _ p.property hc).symm.toRingHom.comp (Ideal.Quotient.mk _)⟩

variable [IsGalois ℚ K]

lemma deg_eq_of_resPrime {v w : FinPlace K}
    (h : v.resPrime = w.resPrime) :
    v.deg = w.deg := by
  have h' : v.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    rw [v.under_int, w.under_int, h]
  unfold FinPlace.deg FinPlace.e FinPlace.f
  have e := fun v : FinPlace K =>
    Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  have f := fun v : FinPlace K =>
    Ideal.inertiaDegIn_eq_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  rw [← e v, ← f v, h', e w, f w]

lemma splits_iff_deg {p : Nat.Primes} {v : FinPlace K} (hv : v.resPrime = p) :
    Splits K p ↔ v.deg = 1 :=
  ⟨fun h => h v hv, fun h _ hw => (deg_eq_of_resPrime (hw.trans hv.symm)).trans h⟩

variable (K)

/- Identity Frobenius mass detects split primes. -/
lemma mass_one (p : Nat.Primes) :
    mass (1 : Gal(K/ℚ)) p = if Splits K p then 1 else 0 := by
  rw [mass, frobPlaces, Finset.sum_filter]
  rw [← sum_weight_pPlaces K p, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun v hv => by
    simp only [isFrob_one_iff, splits_iff_deg (mem_pPlaces_iff.mp hv)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/DirichletAPI.lean -/
section

/- # API for the analytic interface

Linearity, uniqueness, conjugation symmetry and locally finite support
of the residue functions. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues

open Complex Filter
open scoped Topology ComplexConjugate

variable {w w' : Nat.Primes → ℂ} {r r' : ℂ → ℂ}

lemma zero : HasResidues (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun z _ => by simp [analyticAt_const], fun z _ => by simp⟩

lemma add (h : HasResidues w r) (h' : HasResidues w' r') :
    HasResidues (fun p => w p + w' p) (fun z => r z + r' z) := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  refine ⟨fun z => F z + F' z, fun z hz => ?_, fun z hz => ?_⟩
  · apply ((ha z hz).add (ha' z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.add_apply]; ring
  · exact ⟨by simp [(hs z hz).1, (hs' z hz).1],
      by simpa [add_mul] using (hs z hz).2.add (hs' z hz).2⟩

lemma mul (h : HasResidues w r) (c : ℂ) :
    HasResidues (fun p => c * w p) (fun z => c * r z) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => c * F z, fun z hz => ?_, fun z hz => ?_⟩
  · apply (analyticAt_const (v := c) |>.mul (ha z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.mul_apply]; ring
  · exact ⟨by simp [(hs z hz).1],
      by simpa [mul_assoc] using (hs z hz).2.mul_left c⟩

lemma sum {ι : Type*} {t : Finset ι} {w : ι → Nat.Primes → ℂ} {r : ι → ℂ → ℂ}
    (h : ∀ i ∈ t, HasResidues (w i) (r i)) :
    HasResidues (fun p => ∑ i ∈ t, w i p) (fun z => ∑ i ∈ t, r i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/- Changing finitely many coefficients adds an entire function. -/
lemma congr_cofinite (h : HasResidues w r) (he : w =ᶠ[cofinite] w') :
    HasResidues w' r := by
  classical
  suffices HasResidues (fun p => w' p - w p) (fun _ => 0) by
    simpa using this.add h
  have hb : {p | w p ≠ w' p}.Finite := he
  let F (z : ℂ) := ∑ p ∈ hb.toFinset,
    (w' p - w p) * Complex.exp ((1 - z) * ↑(Real.log p.val))
  refine ⟨F, fun z _ => ?_, fun z _ => ⟨rfl, hasSum_sum_of_ne_finset_zero ?_⟩⟩
  · simp only [zero_div, sub_zero]
    unfold F
    fun_prop
  · intro p hp
    have : w p = w' p := by simpa using hp
    simp [this]

lemma tendsto_residue {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    Tendsto (fun s => (s - z) * F s) (𝓝[≠] z) (𝓝 c) := by
  have h' : Tendsto (fun s => (s - z) * (F s - c / (s - z)) + c) (𝓝 z) (𝓝 c) := by
    simpa using ((tendsto_id.sub_const z).mul h.continuousAt).add_const c
  refine (h'.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ z)
  field_simp [sub_ne_zero.mpr hs]
  ring

lemma meromorphic {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    MeromorphicAt F z := by
  have : MeromorphicAt (fun s => c / (s - z)) z := by fun_prop
  simpa [Pi.add_def] using h.meromorphicAt.add this

lemma unique (h : HasResidues w r) (h' : HasResidues w r')
    {z : ℂ} (hz : 1 / 2 < z.re) :
    r z = r' z := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  have hm : MeromorphicOn (F - F') {z : ℂ | 1 / 2 < z.re} :=
    fun z hz => (meromorphic (ha z hz)).sub (meromorphic (ha' z hz))
  have he : meromorphicOrderAt (F - F') 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s h
    exact sub_eq_zero.mpr ((hs s h).2.unique (hs' s h).2)
  have hz' : meromorphicOrderAt (F - F') z = ⊤ := by
    by_contra hz'
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt _).isPreconnected hz (by norm_num) hz' he
  refine tendsto_nhds_unique ((tendsto_residue (ha z hz)).congr' ?_)
    (tendsto_residue (ha' z hz))
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz'] with s h
  exact congrArg ((s - z) * ·) (sub_eq_zero.mp h)

/- Finitely many poles in any compact part of the half-plane. -/
lemma finite (h : HasResidues w r) {s : Set ℂ}
    (hs : IsCompact s) (hRe : ∀ z ∈ s, 1 / 2 < z.re) :
    (s ∩ Function.support r).Finite := by
  obtain ⟨F, ha, -⟩ := h
  have hm : MeromorphicOn F s := fun z hz => meromorphic (ha z (hRe z hz))
  refine (hs.finite_sdiff_of_mem_codiscreteWithin hm.analyticAt_mem_codiscreteWithin).subset ?_
  rintro z ⟨hz, hr⟩
  refine ⟨hz, fun han => hr ?_⟩
  exact tendsto_nhds_unique (tendsto_residue (ha z (hRe z hz)))
    (tendsto_residue (by simpa using han))

lemma conjugate (h : HasResidues w r) :
    HasResidues (fun p => conj (w p)) (fun z => conj (r (conj z))) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => conj (F (conj z)), fun z hz => ?_, fun z hz => ?_⟩
  · let G := fun s => F s - r (conj z) / (s - conj z)
    have : AnalyticAt ℂ G (conj z) := ha (conj z) hz
    have h' : AnalyticAt ℂ (conj ∘ G ∘ conj) z := by
      rw [analyticAt_iff_eventually_differentiableAt] at this ⊢
      filter_upwards [(continuous_conj.tendsto z).eventually this] with s hs
      exact differentiableAt_conj_conj_iff.mpr hs
    simpa [Function.comp_def, G] using h'
  · obtain ⟨hr, hsum⟩ := hs (conj z) hz
    refine ⟨by simp [hr], ?_⟩
    simpa only [Function.comp_def, map_mul, ← exp_conj, map_sub, map_one, conj_conj,
      conj_ofReal] using hsum.map conj continuous_conj

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open scoped ComplexConjugate

lemma PrimeAnalytic.conj {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d) {z : ℂ} (hz : 1 / 2 < z.re) :
    r (conj z) = conj (r z) := by
  have h' : HasResidues (fun p => w p) (fun z => conj (r (conj z))) := by
    simpa using h.hasResidues.conjugate
  simpa using h.hasResidues.unique h' (z := conj z) hz

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Spec.lean -/
section

/- # Gaussian finite-height explicit formula (specification)

The form needed for the prime excess lemma (Chapter 2). Compared with
the global explicit formula of the paper, we:

* use a rectangle of fixed, sufficiently large height instead of
  crossing all the zeros; variance grows like log of prime scale so
  even losses on horizontal segments are exponentially small;
* work with a Dirichlet series already omitting higher prime powers;
  we need meromorphicity only to the right of 1/2;
* only state a lower bound, with loose constants, after truncating on
  the prime side.

No zero-counting estimate, growth condition at infinity, or even
separation estimate for poles is needed: all poles crossed are from
one finite set. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter
open scoped Topology ComplexConjugate

/- Finite explicit formula used to detect an off-line pole.

`w` is a family of real prime weights (including the analogue of
`log p / p`), `r` a family of residue functions on the half-plane
strictly right of 1/2.

Given one pole `ρ` of one of these series, bounded away from the
critical line, we pick a common finite set of poles `S` (strictly
inside the strip) including `ρ`, stable by conjugation. Repeated
poles across the family are allowed.

`T` is the logarithmic prime scale, `u` the log dilation, `c*T`
the variance, `b` the period on log scale. `W` is the smoothed
log-interval weight from the paper; only nonnegativity, a Lipschitz
bound and an upper bound for its periodization are used downstream.
`A` can be taken as the transform of the unsmoothed interval. -/
def Explicit {G : Type} (w : G → Nat.Primes → ℝ) (r : G → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 1000 →
    ∀ ρ : ℂ, 1 / 2 + 10 * δ < ρ.re → ρ.re < 1 → (∃ g, r g ρ ≠ 0) →
    ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
    ∃ S : Finset ℂ, ρ ∈ S ∧
      (∀ z ∈ S, conj z ∈ S) ∧
      (∀ z ∈ S, 1 / 2 < z.re ∧ z.re < 1) ∧
      (∀ z ∈ S, ∃ g, r g z ≠ 0) ∧
      ∀ b : ℝ, 0 < b →
      ∃ A : ℂ → ℂ, (∀ z ∈ S, A z ≠ 0) ∧
        (∀ z ∈ S, A (conj z) = conj (A z)) ∧
        (∀ z ∈ S, z.im = 0 → 0 < (A z).re) ∧
        ∀ᶠ T : ℝ in atTop, ∃ W : ℝ → ℝ,
          (∀ x, 0 ≤ W x) ∧
          (∀ x y, W x ≤ W y + |x - y|) ∧
          (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * b) ≤ 1) ∧
          ∀ g : G, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
            b * (r g 1).re +
                ∑ z ∈ S, (r g z * A z * Complex.exp
                  ((z - 1) * ((T : ℂ) - u) + (c : ℂ) * T / 2 * (z - 1) ^ 2)).re
              - Real.exp ((-1 / 2 + 5 * δ) * T) ≤
            ∑' p : Nat.Primes, w g p * (if |Real.log p.val - T + u| ≤ R then
              W (Real.log p.val - T + u) else 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Kernel.lean -/
section

/- # Gaussian kernels

The real-space density and the contour-shift kernel for variance `v`. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

variable {v : ℝ}

/- Centered Gaussian density of variance `v` (for `v > 0`). -/
def density (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * π * v)

lemma density_nonneg (v x : ℝ) : 0 ≤ density v x := by
  unfold density
  positivity

lemma continuous_density (v : ℝ) : Continuous (density v) := by
  unfold density
  fun_prop

lemma integral_density (hv : 0 < v) : ∫ x, density v x = 1 := by
  unfold density
  rw [integral_div,
    show (fun x => Real.exp (-x ^ 2 / (2 * v))) =
      (fun x => Real.exp (-(1 / (2 * v)) * x ^ 2)) by funext; congr 1; ring,
    integral_gaussian, show π / (1 / (2 * v)) = 2 * π * v by field_simp,
    div_self (by positivity)]

lemma integrable_density (hv : 0 < v) : Integrable (density v) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (integral_density hv))

lemma density_le_exp (hv : 1 ≤ v) (x : ℝ) :
    density v x ≤ Real.exp (-x ^ 2 / (2 * v)) := by
  apply div_le_self (by positivity)
  rw [Real.one_le_sqrt]
  nlinarith [Real.two_le_pi]

lemma density_le_one (hv : 1 ≤ v) (x : ℝ) : density v x ≤ 1 := by
  refine (density_le_exp hv x).trans ?_
  exact Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by linarith)

/- Kernel paired with the prime Dirichlet series. -/
def kernel (v t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - 1) * t + (v : ℂ) / 2 * (z - 1) ^ 2)

lemma differentiable_kernel (v t : ℝ) : Differentiable ℂ (kernel v t) := by
  unfold kernel
  fun_prop

lemma norm_kernel (v t : ℝ) (z : ℂ) :
    ‖kernel v t z‖ = Real.exp ((z.re - 1) * t +
      v / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)) := by
  simp [kernel, Complex.norm_exp, pow_two]

open Complex (I)

private lemma normalization (hv : 0 < v) :
    ((π : ℂ) / -(- (v : ℂ) / 2)) ^ ((1 : ℂ) / 2) =
      (2 * π : ℂ) / Real.sqrt (2 * π * v) := by
  have h : Real.sqrt (π / -(-v / 2)) = (2 * π) / Real.sqrt (2 * π * v) := by
    rw [show π / -(-v / 2) = (2 * π) ^ 2 / (2 * π * v) by field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs := congrArg Complex.ofReal h
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by rw [neg_div, neg_neg]; positivity)] at hs
  push_cast at hs
  exact hs

/- Inversion on `Re z = 2`, by completing the square. -/
lemma inversion (hv : 0 < v) (t x : ℝ) :
    (∫ y : ℝ, Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I)) =
      (2 * π : ℂ) * density v (x - t) := by
  have hexp (y : ℝ) :
      Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I) =
        Complex.exp ((-(v : ℂ) / 2) * y ^ 2 +
          ((t : ℂ) - x + v) * I * y + ((t : ℂ) - x + (v : ℂ) / 2)) := by
    rw [kernel, ← Complex.exp_add]
    congr 1
    linear_combination (v : ℂ) / 2 * (y : ℂ) ^ 2 * Complex.I_sq
  simp_rw [hexp]
  rw [integral_cexp_quadratic (by simp; linarith), normalization hv, density]
  push_cast
  rw [mul_pow, Complex.I_sq, div_mul_eq_mul_div, mul_div_assoc]
  congr 3
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

/- ## Smoothing an interval -/

def weight (b v x : ℝ) : ℝ := ∫ y in (0 : ℝ)..b, density v (x - y)

lemma weight_nonneg {b : ℝ} (hb : 0 ≤ b) (v x : ℝ) : 0 ≤ weight b v x :=
  intervalIntegral.integral_nonneg hb (fun _ _ => density_nonneg _ _)

lemma weight_eq (b v x : ℝ) :
    weight b v x = ∫ y in x - b..x, density v y := by
  simp [weight]

lemma weight_lipschitz (hv : 1 ≤ v) (b x y : ℝ) :
    |weight b v x - weight b v y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have hi := (continuous_density v).intervalIntegrable (μ := volume)
  have bound {s t : ℝ} (hst : s ≤ t) :
      (∫ u in s..t, density v u) ∈ Icc 0 (t - s) := by
    refine ⟨intervalIntegral.integral_nonneg hst (fun _ _ => density_nonneg _ _), ?_⟩
    simpa using intervalIntegral.integral_mono_on hst (hi _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => density_le_one hv _)
  rw [weight_eq, weight_eq,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    abs_of_nonpos (sub_nonpos.mpr h)]
  obtain ⟨h₁, h₂⟩ := bound h
  obtain ⟨h₃, h₄⟩ := bound (sub_le_sub_right h b)
  rw [abs_le]
  constructor <;> linarith

lemma weight_periodic_sum {b : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, weight b v (x + k * b) ≤ 1 := by
  let I (k : ℤ) := Ioc (x + k * b - b) (x + k * b)
  have hw (k : ℤ) : weight b v (x + k * b) = ∫ y in I k, density v y := by
    rw [weight_eq, intervalIntegral.integral_of_le (sub_le_self _ hb)]
  have hd {i j : ℤ} (hij : i < j) : Disjoint (I i) (I j) := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    linarith [hyi.2, hyj.1, mul_le_mul_of_nonneg_right h hb]
  have hi := integrable_density hv
  simp_rw [hw]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) ?_
      (fun _ _ => hi.integrableOn), ← integral_density hv]
  · exact setIntegral_le_integral hi (Eventually.of_forall (density_nonneg v))
  · intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim hd fun h => (hd h).symm

def intervalFactor (b : ℝ) (z : ℂ) : ℂ := ∫ y : ℝ in 0..b, Complex.exp ((z - 1) * y)

lemma intervalFactor_one (b : ℝ) : intervalFactor b 1 = b := by
  simp [intervalFactor]

lemma intervalFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 1) :
    intervalFactor b z ≠ 0 := by
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; simp at hz)
  rw [intervalFactor, integral_exp_mul_complex h, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have hlt : ‖Complex.exp ((z - 1) * b)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_neg_of_pos (sub_neg.mpr hz) hb
  intro e
  simp [e] at hlt

lemma intervalFactor_conj {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    intervalFactor b (conj z) = conj (intervalFactor b z) := by
  simp [intervalFactor, intervalIntegral.integral_of_le hb, ← integral_conj, ← Complex.exp_conj]

lemma intervalFactor_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.im = 0) :
    0 < (intervalFactor b z).re := by
  change 0 < Complex.reCLM (intervalFactor b z)
  rw [intervalFactor, ← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_pos hb (by fun_prop)
    · intro x _
      simpa [Complex.exp_re, hz] using (Real.exp_pos ((z.re - 1) * x)).le
    · exact ⟨0, left_mem_Icc.mpr hb.le, by simp⟩
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma integral_residue_kernel (b v t : ℝ) (z r : ℂ) :
    ∫ y in (0 : ℝ)..b, (r * kernel v (t + y) z).re =
      (r * intervalFactor b z * kernel v t z).re := by
  change ∫ y in (0 : ℝ)..b, Complex.reCLM (r * kernel v (t + y) z) = Complex.reCLM (r * intervalFactor b z * kernel v t z)
  rw [Complex.reCLM.intervalIntegral_comp_comm]
  · congr 1
    rw [intervalFactor, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [kernel, kernel, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  · refine Continuous.intervalIntegrable ?_ _ _
    unfold kernel
    fun_prop

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Bounds.lean -/
section

/- # Exponential rates for the Gaussian argument

`T` is the logarithm of the prime scale; variance is `c*T`.
We work uniformly for `t` close to `T`, within relative `2*δ`.

With variance parameter `c` sufficiently small compared to `δ^2`
and rectangle height sufficiently large compared to `1/√c`, we can
truncate **both** in prime-log space (outside a very narrow window)
and in frequency space (even at fixed height). Both tail estimates
are arranged so we can use absolute convergence on the line at 2. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/- A common (loose) rate for errors before summing over primes or contour pieces. -/
def err (δ T : ℝ) : ℝ := Real.exp ((-1 / 2 + 3 * δ) * T)

lemma err_nonneg (δ T : ℝ) : 0 ≤ err δ T := (Real.exp_pos _).le

structure Window (δ c T t : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1 / 1000
  cpos : 0 < c
  narrow : c ≤ δ ^ 2 / 10 ^ 12
  large : 2 ≤ c * T
  near : |t - T| ≤ 2 * δ * T

namespace Window

variable {δ c T t : ℝ} (h : Window δ c T t)
include h

lemma Tpos : 0 < T :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.large) h.cpos.le

lemma tpos : 0 < t := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).1]

lemma t_le : t ≤ 3 / 2 * T := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).2]

lemma thin : c ≤ δ := by nlinarith [h.narrow, h.pos, h.small]

lemma var_pos : 0 < c * T := mul_pos h.cpos h.Tpos

lemma density_tail (x : ℝ) (hx : δ * T / 20000 ≤ |x - t|) :
    density (c * T) (x - t) ≤ Real.exp (-x) * err δ T := by
  have hd : 0 ≤ δ * T := mul_nonneg h.pos.le h.Tpos.le
  have ha : 32 * c * T ^ 2 ≤ (x - t) ^ 2 := calc
    _ ≤ (δ * T / 20000) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h.narrow (sq_nonneg T),
        mul_nonneg h.cpos.le (sq_nonneg T)]
    _ ≤ _ := by simpa using pow_le_pow_left₀ (by positivity) hx 2
  refine (density_le_exp (by linarith [h.large]) _).trans ?_
  rw [err, ← Real.exp_add, Real.exp_le_exp,
    div_le_iff₀ (mul_pos (by norm_num) h.var_pos)]
  have hc : c ≤ 1 := by linarith [h.thin, h.small]
  linarith only [ha, sq_nonneg (x - t - 2 * c * T),
    mul_le_mul_of_nonneg_left h.t_le h.var_pos.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h.cpos.le (sq_nonneg T)),
    mul_nonneg hd h.var_pos.le, mul_nonneg h.cpos.le (sq_nonneg T)]

lemma left {z : ℂ} (hz : z.re ∈ Icc (1 / 2) (1 / 2 + δ)) :
    ‖kernel (c * T) t z‖ ≤ err δ T := by
  have hs : (z.re - 1) ^ 2 - z.im ^ 2 ≤ 1 := by
    nlinarith [hz.1, hz.2, h.small, sq_nonneg z.im]
  rw [norm_kernel, err, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    mul_le_mul_of_nonneg_left h.t_le h.pos.le, (abs_le.mp h.near).1]

lemma high {z : ℂ} (hz : z.re ∈ Icc (1 / 2) 2) (hi : 32 ≤ c * z.im ^ 2) :
    ‖kernel (c * T) t z‖ ≤ err δ T * Real.exp (-(1 / 2) * z.im ^ 2) := by
  have hs : (z.re - 1) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  rw [norm_kernel, err, ← Real.exp_add, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    h.t_le,
    mul_le_mul_of_nonneg_right h.large (sq_nonneg z.im),
    mul_le_mul_of_nonneg_right hi h.Tpos.le,
    h.Tpos, mul_pos h.pos h.Tpos]

end Window
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Mellin.lean -/
section

/- # Gaussian inversion on a line of absolute convergence

Here `w` already includes the analog of `log p / p`. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

open Complex (I)

/- Integral along the full vertical line at 2. -/
def vertical (f : ℂ → ℂ) : ℂ := (∫ y : ℝ, f (2 + y * I)) / (2 * π)

lemma integrable_norm_kernel {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => ‖kernel v t (2 + y * I)‖) := by
  have he (y : ℝ) : ‖kernel v t (2 + y * I)‖ =
      Real.exp (t + v / 2) * Real.exp (-(v / 2) * y ^ 2) := by
    rw [norm_kernel, ← Real.exp_add]
    congr 1
    simp
    ring
  simp_rw [he]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

def AtTwo (F : ℂ → ℂ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ z : ℂ, z.re = 2 →
    HasSum (fun p => w p * Complex.exp ((1 - z) * Real.log p.val)) (F z)

/- Series of absolute values along the right edge. -/
def massTwo (w : Nat.Primes → ℝ) : ℝ :=
  ∑' p, |w p| * Real.exp (-Real.log p.val)

lemma massTwo_nonneg (w : Nat.Primes → ℝ) : 0 ≤ massTwo w :=
  tsum_nonneg (fun _ => by positivity)

variable {F : ℂ → ℂ} {w : Nat.Primes → ℝ}

private lemma norm_term (p : Nat.Primes) {z : ℂ} (hz : z.re = 2) :
    ‖(w p : ℂ) * Complex.exp ((1 - z) * Real.log p.val)‖ =
      |w p| * Real.exp (-Real.log p.val) := by
  generalize Real.log p.val = x
  norm_num [Complex.norm_exp, hz]

lemma AtTwo.mass (h : AtTwo F w) :
    HasSum (fun p => |w p| * Real.exp (-Real.log p.val)) (massTwo w) := by
  have hs := (h 2 (by norm_num)).summable.norm
  exact (hs.congr fun p => norm_term p (by norm_num)).hasSum

lemma AtTwo.bound (h : AtTwo F w) {z : ℂ} (hz : z.re = 2) :
    ‖F z‖ ≤ massTwo w :=
  (h z hz).norm_le_of_bounded h.mass fun p => (norm_term p hz).le

/- Gaussian inversion, moving the series through the right-edge integral. -/
lemma AtTwo.hasSum_density (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasSum (fun p => w p * density v (Real.log p.val - t))
      (vertical (fun z => F z * kernel v t z)).re := by
  have rz (y : ℝ) : (2 + y * I).re = 2 := by simp
  have hs : HasSum
      (fun p : Nat.Primes => ∫ y : ℝ,
        (w p : ℂ) * Complex.exp ((1 - (2 + y * I)) * Real.log p.val) *
          kernel v t (2 + y * I))
      (∫ y : ℝ, F (2 + y * I) * kernel v t (2 + y * I)) := by
    apply hasSum_integral_of_dominated_convergence
      (fun p (y : ℝ) => |w p| * Real.exp (-Real.log p.val) * ‖kernel v t (2 + y * I)‖)
    · intro p
      unfold kernel
      fun_prop
    · intro p
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_term _ (rz y)]
    · exact Eventually.of_forall fun _ => h.mass.summable.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrable_norm_kernel hv t).const_mul _
    · exact Eventually.of_forall fun y => (h _ (rz y)).mul_right _
  refine (Complex.hasSum_re (hs.div_const (2 * π))).congr_fun fun p => ?_
  simp_rw [mul_assoc, integral_const_mul, inversion hv]
  rw [mul_left_comm, mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma AtTwo.integrable_vertical (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => F (2 + y * I) * kernel v t (2 + y * I)) := by
  have hc : Continuous (fun y : ℝ => F (2 + y * I)) := by
    have he (y : ℝ) := (h (2 + y * I) (by simp)).tsum_eq
    simp_rw [← he]
    exact continuous_tsum (fun _ => by fun_prop) h.mass.summable
      (fun p y => (norm_term p (by simp)).le)
  refine ((integrable_norm_kernel hv t).const_mul (massTwo w)).mono' ?_ ?_
  · unfold kernel
    exact (hc.mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.bound (by simp)) (norm_nonneg _)

/- Truncation error controlled by the same absolute series. -/
lemma AtTwo.vertical_le (h : AtTwo F w) {v t E : ℝ}
    (hv : 0 < v) (hE : 0 ≤ E) (s : Finset Nat.Primes)
    (hout : ∀ p ∉ s, density v (Real.log p.val - t) ≤ Real.exp (-Real.log p.val) * E) :
    (vertical (fun z => F z * kernel v t z)).re ≤
      (∑ p ∈ s, w p * density v (Real.log p.val - t)) + massTwo w * E := by
  let f (p : Nat.Primes) := w p * density v (Real.log p.val - t)
  have hs : HasSum (fun p => if p ∈ s then f p else 0) (∑ p ∈ s, f p) := by
    rw [show ∑ p ∈ s, f p = ∑ p ∈ s, if p ∈ s then f p else 0 from
      Finset.sum_congr rfl (fun _ hp => (ite_eq_left hp).symm)]
    exact hasSum_sum_of_ne_finset_zero (fun _ hp => ite_eq_right hp)
  refine hasSum_le ?_ (h.hasSum_density hv t) (hs.add (h.mass.mul_right E))
  intro p
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i hp
    rw [zero_add, mul_assoc]
    exact mul_le_mul (le_abs_self _) (hout p hp) (density_nonneg _ _) (abs_nonneg _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Statement.lean -/
section

/- Rounding statement for the prime excess (lines 920–1011). It converts excess relative to a
smooth **subprobability** on lifts into excess on a single fundamental domain for *all* scales
in the dilation band, even after trimming. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real

/- Smoothed excess. Only count primes in a slightly smaller window than the one available for
the desired rounded fundamental domain. No support or exact normalization requirement on
`W`: missing probability can be assigned arbitrarily. -/
def Smoothed (b m q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ W : ℝ → ℝ,
    (∀ x, 0 ≤ W x) ∧
    (∀ x y, W x ≤ W y + |x - y|) ∧
    (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * log q) ≤ 1) ∧
    ∀ s ∈ H.carrier,
      log q / d + 2 * ((b : ℝ) / m) ≤ ∑' p, w p *
        (if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
          W (log p.val - log (Xval b m) + log s)
        else 0)

def RoundStatement : Prop :=
  ∀ q J : ℕ, 1 < q → 100000 ≤ J →
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b →
        (∀ p, 0 ≤ w p) →
        (∀ p, w p ≤ log p.val / p.val) →
        Smoothed b m q H d w →
        ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Mesh.lean -/
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset

noncomputable section

section

/- A near-uniform mesh on `[0, B]`. -/
structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))

namespace Mesh

variable {B : ℝ} {N : ℕ} (g : Mesh B N)

def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B

def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B

theorem bounds (i : Fin N) (k : ℤ) :
    k * B ≤ g.left i k ∧ g.right i k ≤ k * B + B := by
  constructor
  · have : 0 ≤ g.cut i := g.zero ▸ g.mono (Nat.zero_le _)
    exact le_add_of_nonneg_left this
  · unfold right
    rw [add_comm _ B]
    exact add_le_add_left ((g.mono i.isLt).trans_eq g.last) _

theorem length (i : Fin N) (k : ℤ) :
    g.right i k - g.left i k ∈ Set.Icc (B / N / 2) (2 * (B / N)) := by
  simpa [left, right] using g.width i

private theorem ordered {k l : ℤ} (i j : Fin N) (h : k < l) :
    g.right i k ≤ g.left j l := by
  have : k * B + B ≤ l * B := by
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ g.period_pos.le
    exact_mod_cast Int.add_one_le_iff.mpr h
  exact ((g.bounds i k).2.trans this).trans (g.bounds j l).1

theorem separated {i j : Fin N} (hne : i ≠ j) (k l : ℤ) :
    g.right i k ≤ g.left j l ∨ g.right j l ≤ g.left i k := by
  rcases lt_trichotomy k l with h | rfl | h
  · left; exact g.ordered _ _ h
  · rcases lt_or_gt_of_ne hne with h | h
    · left; exact add_le_add_left (g.mono h) _
    · right; exact add_le_add_left (g.mono h) _
  · right; exact g.ordered _ _ h

theorem right_eq_left (i : Fin N) (k : ℤ) :
    ∃ j l, (l = k ∨ l = k + 1) ∧ g.right i k = g.left j l := by
  rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
  · exact ⟨⟨_, h⟩, k, Or.inl rfl, rfl⟩
  · refine ⟨⟨0, g.size_pos⟩, k + 1, Or.inr rfl, ?_⟩
    simp [left, right, h, g.last, g.zero]
    ring

/- Every real number lies in some lifted cell. -/
theorem cover (x : ℝ) : ∃ i k, g.left i k ≤ x ∧ x ≤ g.right i k := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico g.period_pos x 0
  rw [zero_add, zsmul_eq_mul] at hk
  -- Find first right endpoint after x.
  have H : ∃ n, x - k * B < g.cut n := ⟨N, by rw [g.last]; exact hk.2⟩
  have hright := Nat.find_spec H
  have hle : Nat.find H ≤ N := Nat.find_min' H (show x - k * B < g.cut N by
    rw [g.last]; exact hk.2)
  rcases Nat.eq_zero_or_pos (Nat.find H) with h | h
  · rw [h, g.zero] at hright
    exact False.elim (not_lt_of_ge hk.1 hright)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hleft := Nat.find_min H (m := i) (by omega)
    rw [hi] at hright hle
    exact ⟨⟨i, hle⟩, k, le_sub_iff_add_le.mp (not_lt.mp hleft),
      sub_le_iff_le_add.mp hright.le⟩

end Mesh

end

private theorem avoid {ι : Type*} (I : Finset ι) (f : ι → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Set.Icc a (a + I.card * (3 * r)), ∀ i ∈ I, r < |x - f i| := by
  by_contra! h
  have h' (n : ℕ) : ∃ i ∈ I, n ≤ I.card → |a + n * (3 * r) - f i| ≤ r := by
    let j := min n I.card
    obtain ⟨i, hi, hij⟩ := h (a + j * (3 * r)) (by
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right ..)) (by positivity)) _)
    refine ⟨i, hi, fun hn ↦ ?_⟩
    rwa [show j = n from min_eq_left hn] at hij
  choose k hk hk' using h'
  obtain ⟨n, hn, m, hm, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show I.card < (range (I.card + 1)).card by simp)
    (f := k) (fun j _ ↦ hk j)
  wlog hnm : n < m generalizing n m
  · exact this m hm n hn hne.symm he.symm ((not_lt.mp hnm).lt_of_ne hne.symm)
  have hu : n + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnk := (abs_le.mp (hk' n (Nat.le_of_lt_succ (mem_range.mp hn)))).1
  have hmk := (abs_le.mp (hk' m (Nat.le_of_lt_succ (mem_range.mp hm)))).2
  rw [he] at hnk
  linarith [mul_le_mul_of_nonneg_right hu hr.le]

variable {B : ℝ} {N : ℕ}

/- All but the last cell have the same width `d`. -/
private theorem fixedWidthMesh (hB : 0 < B) (hN : 0 < N) (d : ℝ)
    (hd : B / N / 2 ≤ d) (hdef : B - B / N ≤ N * d) (hd' : d ≤ B / N) :
    ∃ g : Mesh B N, ∀ i : Fin N, g.cut i = i.val * d := by
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ B / N / 2).trans hd
  have hNd : N * d ≤ B := (le_div_iff₀' (by positivity : 0 < (N : ℝ))).mp hd'
  let cut : ℕ → ℝ := fun i ↦ if i < N then i * d else B
  refine ⟨⟨hB, hN, cut, by simp [cut, hN], by simp [cut], ?_, ?_⟩,
    fun i ↦ ite_eq_left i.isLt⟩
  · intro i j hij
    unfold cut
    split_ifs with hi hj hj
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd0
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hd0).trans hNd
    · omega
    · exact le_rfl
  · intro i
    have : cut i = i.val * d := ite_eq_left i.isLt
    rw [this]
    rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
    · have : cut (i.val + 1) = (i.val + 1) * d := by simp [cut, h]
      rw [this]; constructor <;> linarith
    · rw [h, show cut N = B by simp [cut]]
      have he : (i.val : ℝ) = N - 1 := eq_sub_of_add_eq (by exact_mod_cast h)
      rw [he]
      constructor <;> linarith

/- Every translate has at most one sample within `3 * δ` of a left endpoint in a
fixed period. -/
def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q

/- Disperse trim losses deterministically. Choose a common step `d` avoiding
`n * d ≈ x p - x q` for `0 < n < N`. Then on the copy of the mesh in any fixed
period, two near hits on distinct left endpoints are impossible for any translate.
Two near hits on the same endpoint are excluded by sample spacing alone. -/
theorem exists_dispersing_mesh {ι : Type*} (hB : 0 < B) (hN : 0 < N)
    (P : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 6 * δ < |x p - x q|)
    (hroom : (N * (P.card * P.card) : ℝ) * (18 * δ) ≤ (B / N / 2) / N) :
    ∃ g : Mesh B N, g.Disperses P x δ := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨d, ⟨hlo, hhi⟩, hd⟩ := avoid ((range N) ×ˢ (P ×ˢ P))
    (fun j ↦ (x j.2.1 - x j.2.2) / j.1)
    (B / N - B / N / 2 / N) (by positivity : 0 < 6 * δ)
  have hn0 : 0 < (N : ℝ) := by positivity
  have hlo' : B / N / 2 ≤ d := by
    linarith only [hlo, div_le_self (by positivity : 0 ≤ B / N / 2) hn]
  have hdef : B - B / N ≤ N * d := by
    have : (N : ℝ) * (B / N - B / N / 2 / N) = B - B / N / 2 := by field_simp
    linarith only [this, mul_le_mul_of_nonneg_left hlo hn0.le,
      show 0 ≤ B / N by positivity]
  have hhi' : d ≤ B / N := by
    simp only [card_product, card_range, Nat.cast_mul] at hhi
    linarith only [hhi, hroom]
  obtain ⟨g, hg⟩ := fixedWidthMesh hB hN d hlo' hdef hhi'
  refine ⟨g, ?_⟩
  intro t k p hp q hq i j hpi hqj
  obtain rfl | hne := eq_or_ne i j
  · by_contra h
    apply not_le.mpr (hspace p hp q hq h)
    rw [abs_le]
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hpi
    obtain ⟨hq₁, hq₂⟩ := abs_le.mp hqj
    constructor <;> linarith
  wlog hji : j < i generalizing p q i j
  · exact (this q hq p hp j i hqj hpi hne.symm ((not_lt.mp hji).lt_of_ne hne)).symm
  let n := i.val - j.val
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have he : (n : ℝ) = i.val - (j.val : ℝ) := Nat.cast_sub (show j.val ≤ i.val from hji.le)
  have hnear : |(n : ℝ) * d - (x p - x q)| ≤ 6 * δ := by
    rw [he, abs_le]
    simp only [Mesh.left, hg, abs_le] at hpi hqj
    constructor <;> linarith only [hpi.1, hpi.2, hqj.1, hqj.2]
  have havoid : 6 * δ < |d - (x p - x q) / n| :=
    hd (n, p, q) (mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_product.mpr ⟨hp, hq⟩⟩)
  exfalso
  apply not_le.mpr havoid
  rw [← mul_div_cancel_left₀ d hn'.ne', ← sub_div, abs_div, abs_of_pos hn']
  exact (div_le_self (abs_nonneg _) hn1).trans hnear

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Choice.lean -/
section

/- An elementary exponential-moment method (the Hoeffding + union bound step). We include a
deterministic greedy proof, so no probability space formalization is needed. Choose one
option per cell, retaining a lower bound on total score for each of finitely many tests. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι κ τ : Type*}

-- Scores play the role of information gained in each round. A loss below is a *deficit*
-- against a prescribed baseline on one of the tests; it can be positive or negative.

/- If today's losses are bounded and nonpositive on average for yesterday's weights
`exp u`, the sum of weights grows by at most a factor `exp (M^2)`. -/
private theorem potential_step (T : Finset τ) (u x : τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ t ∈ T, |x t| ≤ M) (h : ∑ t ∈ T, exp (u t) * x t ≤ 0) :
    ∑ t ∈ T, exp (x t + u t) ≤ (∑ t ∈ T, exp (u t)) * exp (M ^ 2) := by
  calc
    _ ≤ ∑ t ∈ T, exp (u t) * (exp (M ^ 2) + x t) := by
      apply sum_le_sum
      intro t ht
      rw [add_comm, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hs : x t ^ 2 ≤ M ^ 2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hx t ht) 2
      have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hx t ht).trans hM))).2
      linarith [add_one_le_exp (M ^ 2)]
    _ ≤ _ := by
      simp_rw [mul_add]
      rwa [sum_add_distrib, ← sum_mul, add_le_iff_nonpos_right]

private theorem potential (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (loss : ι → κ → τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ i, ∀ k ∈ K, ∀ t ∈ T, |loss i k t| ≤ M)
    (hresp : ∀ i (w : τ → ℝ), (∀ t, 0 ≤ w t) →
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0)
    (I : Finset ι) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧
      ∑ t ∈ T, exp (∑ i ∈ I, loss i (a i) t) ≤ T.card * exp (I.card * M ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := hK
    exact ⟨fun _ ↦ k, fun _ ↦ hk, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha, h⟩ := ih
    let u t := ∑ j ∈ I, loss j (a j) t
    obtain ⟨k, hk, hresp'⟩ := hresp i (fun t ↦ exp (u t)) (fun _ ↦ (exp_pos _).le)
    let a' j := if j = i then k else a j
    refine ⟨a', ?_, ?_⟩
    · intro j
      dsimp [a']
      split
      · exact hk
      · exact ha j
    · have hsum (t : τ) :
          ∑ j ∈ insert i I, loss j (a' j) t = loss i k t + u t := by
        rw [sum_insert hi, show a' i = k by simp [a'], add_right_inj]
        refine sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [a', hji]
      simp only [hsum, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, exp_add, ← mul_assoc]
      apply (potential_step T u (loss i k) hM (hx i k hk) hresp').trans
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le

private theorem average_le (K : Finset κ) {p f : κ → ℝ} {y : ℝ}
    (hp : ∀ k ∈ K, 0 ≤ p k) (hprob : ∑ k ∈ K, p k ≤ 1) (hy : 0 ≤ y)
    (hf : ∀ k ∈ K, f k ≤ y) :
    ∑ k ∈ K, p k * f k ≤ y :=
  calc
    _ ≤ ∑ k ∈ K, p k * y :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf k hk) (hp k hk)
    _ ≤ y := by rw [← sum_mul]; exact mul_le_of_le_one_left hy hprob

theorem choose_options [Fintype ι] (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (score : ι → κ → τ → ℝ) (p : ι → κ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hprob : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    {M θ ε : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, score i k t ∈ Set.Icc 0 M)
    (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : T.card ≤ exp (θ * ε - Fintype.card ι * (θ * M) ^ 2)) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      ∑ i, ∑ k ∈ K, p i k * score i k t ≤ (∑ i, score i (a i) t) + ε := by
  let base i t := ∑ k ∈ K, p i k * score i k t
  let loss i k t := θ * (base i t - score i k t)
  have hx (i : ι) (k : κ) (hk : k ∈ K) (t : τ) (ht : t ∈ T) :
      |loss i k t| ≤ θ * M := by
    have h0 : 0 ≤ base i t := sum_nonneg fun j hj ↦
      mul_nonneg (hp i j hj) (hs i j hj t ht).1
    have h1 : base i t ≤ M :=
      average_le K (hp i) (hprob i) hM (fun j hj ↦ (hs i j hj t ht).2)
    dsimp [loss]
    rw [abs_mul, abs_of_pos hθ]
    obtain ⟨h2, h3⟩ := hs i k hk t ht
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hθ.le <;> linarith
  have resp (i : ι) (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t) :
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0 := by
    let total k := ∑ t ∈ T, w t * score i k t
    obtain ⟨k, hk, hk'⟩ := K.exists_max_image total hK
    have htotal : 0 ≤ total k := sum_nonneg fun t ht ↦
      mul_nonneg (hw t) (hs i k hk t ht).1
    refine ⟨k, hk, ?_⟩
    suffices ∑ t ∈ T, w t * base i t ≤ total k by
      calc
        _ = θ * ((∑ t ∈ T, w t * base i t) - total k) := by
          dsimp [loss, total]
          rw [← sum_sub_distrib, mul_sum]
          apply sum_congr rfl
          intros; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr this)
    calc
      _ = ∑ j ∈ K, p i j * total j := by
        simp only [base, total, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ mul_left_comm _ _ _
      _ ≤ total k := average_le K (hp i) (hprob i) htotal hk'
  obtain ⟨a, ha, H⟩ := potential T hK loss hsmall hx resp univ
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  have h : ∑ i, loss i (a i) t ≤ θ * ε := by
    apply exp_le_exp.mp
    refine le_trans ?_ (H.trans ?_)
    · exact single_le_sum (fun t _ ↦ (exp_pos (∑ i, loss i (a i) t)).le) ht
    · rw [card_univ]
      rwa [← le_div_iff₀ (exp_pos _), ← exp_sub]
  rw [show ∑ i, loss i (a i) t = θ * ∑ i, (base i t - score i (a i) t)
        by rw [mul_sum], sum_sub_distrib] at h
  rw [add_comm _ ε, ← sub_le_iff_le_add]
  exact le_of_mul_le_mul_left h hθ

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Sampling.lean -/
section

/- Rounding smoothed excess for a finite separated sample. See manuscript lines 920–1011.

* Take a fine mesh on the log circle of circumference `B`, much finer than sample spacing.
* Choose one lift per mesh cell. Use probabilities suggested by `W`, so that a sample point
  with shifted log coordinate `y` in an inner window belongs to the chosen cells with
  probability at least `W y` up to a small Lipschitz error.
* We actually count membership in the **trimmed** cells. The mesh has been chosen to
  prevent simultaneous losses to boundary strips (in each period).
* With a fixed shift, each cell contributes at most the maximum sample weight. Use exponential
  moments to round the lift choices simultaneously for a net of shifts; this is only a loss
  logarithmic in the net size in the exponent of the concentration estimate.
* Transfer to all shifts by relaxing the trim.

The quantitative parameters differ slightly from the manuscript. In particular, our number
of cells will be closer to the sample size, so the crude score bound per cell already gives
the needed concentration (no extra argument for independence at spaced sample points). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι : Type*} {B R : ℝ} {N : ℕ}

theorem sum_ite_le_unique {I : Finset ι} {p : ι → Prop} [DecidablePred p]
    {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ I, p i → f i ≤ M)
    (hu : ∀ i ∈ I, p i → ∀ j ∈ I, p j → i = j) :
    (∑ i ∈ I, if p i then f i else 0) ≤ M := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simpa [hpi] using hf i hi hpi
    · intro j hj hne
      exact ite_eq_right (fun hpj ↦ hne (hu _ hj hpj _ hi hpi))
  · push Not at h
    rw [sum_eq_zero (fun i hi ↦ ite_eq_right (h i hi))]
    exact hM

/- ## Periods available in the outer window -/

private def periods (B R : ℝ) : Finset ℤ :=
  Icc ⌈-R / B⌉ ⌊(R - B) / B⌋

private theorem mem_periods (hB : 0 < B) (k : ℤ) :
    k ∈ periods B R ↔ -R ≤ k * B ∧ k * B + B ≤ R := by
  rw [periods, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hB, le_div_iff₀ hB,
    le_sub_iff_add_le]

private theorem zero_mem_periods (hB : 0 < B) (hR : 4 * B ≤ R) : 0 ∈ periods B R := by
  rw [mem_periods hB]
  push_cast
  constructor <;> linarith

private theorem card_periods (hB : 0 < B) (hR : 4 * B ≤ R) :
    ((periods B R).card : ℝ) ≤ 2 * R / B := by
  have hlo := (mem_Icc.mp (zero_mem_periods hB hR))
  have h := congrArg (fun v : ℤ ↦ (v : ℝ)) (Int.card_Icc_of_le _ _ (show
    ⌈-R / B⌉ ≤ ⌊(R - B) / B⌋ + 1 by omega))
  push_cast at h
  rw [periods, h]
  have : (R - B) / B = R / B - 1 := by rw [sub_div, div_self hB.ne']
  calc
    _ ≤ (R - B) / B + 1 - -R / B :=
      sub_le_sub (add_le_add_left (Int.floor_le _) _) (Int.le_ceil _)
    _ = _ := by rw [this]; ring

namespace Mesh

/- ## Expected score estimate -/

/- Score in one lifted cell at trim `r` and shift `t`. -/
def score (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ) (r : ℝ)
    (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k + r ≤ x p + t ∧ x p + t ≤ g.right i k - r then w p else 0

-- Pointwise expected inclusion score, before multiplying by the sample weight
private def inclusion (g : Mesh B N) (W : ℝ → ℝ) (R r y : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ periods B R,
    if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0

private def boundaryCharge (g : Mesh B N) (R r y : ℝ) : ℝ :=
  ∑ k ∈ periods B R, if ∃ i, |y - g.left i k| ≤ r then 1 else 0

variable {P : Finset ι} {x w : ι → ℝ} {W : ℝ → ℝ} {δ M : ℝ}

private theorem inclusion_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|) (r y : ℝ) :
    (if |y| ≤ R / 2 then W y else 0) ≤
      g.inclusion W R r y + (g.boundaryCharge R r y + 2 * (B / N)) := by
  have hB := g.period_pos
  have hw : 0 ≤ 2 * (B / N) := by positivity
  have hrow (i : Fin N) :
      0 ≤ ∑ k ∈ periods B R,
        if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0 :=
    sum_nonneg fun _ _ ↦ by split <;> [apply hW; exact le_rfl]
  have hi : 0 ≤ g.inclusion W R r y := sum_nonneg fun i _ ↦ hrow i
  have hc : 0 ≤ g.boundaryCharge R r y := sum_nonneg fun _ _ ↦ by split <;> norm_num
  by_cases hy : |y| ≤ R / 2
  swap
  · rw [ite_eq_right hy]
    exact add_nonneg hi (add_nonneg hc hw)
  rw [ite_eq_left hy]
  obtain ⟨i, k, hl, hr⟩ := g.cover y
  have hk : k ∈ periods B R := by
    rw [mem_periods hB]
    obtain ⟨hu, hv⟩ := abs_le.mp hy
    obtain ⟨hl', hr'⟩ := g.bounds i k
    constructor <;> linarith
  by_cases h : g.left i k + r ≤ y ∧ y ≤ g.right i k - r
  · have hcost : W (g.left i k) ≤ g.inclusion W R r y := by
      apply le_trans _ (single_le_sum (fun i _ ↦ hrow i) (mem_univ i))
      rw [← ite_eq_left h (t := W (g.left i k)) (e := 0)]
      exact single_le_sum (f := fun l : ℤ ↦
        if g.left i l + r ≤ y ∧ y ≤ g.right i l - r then W (g.left i l) else 0)
        (fun _ _ ↦ by split <;> [apply hW; exact le_rfl]) hk
    have hvalue := hlip y (g.left i k)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hvalue
    linarith [(g.length i k).2]
  · obtain ⟨l, hlk, hl'⟩ : ∃ l ∈ periods B R, ∃ j, |y - g.left j l| ≤ r := by
      by_cases h' : g.left i k + r ≤ y
      · have : g.right i k - r < y := not_le.mp fun hn ↦ h ⟨h', hn⟩
        obtain ⟨j, l, hl', he⟩ := g.right_eq_left i k
        refine ⟨l, ?_, j, by rw [← he, abs_le]; constructor <;> linarith⟩
        rcases hl' with rfl | rfl
        · exact hk
        · rw [mem_periods hB]
          push_cast
          obtain ⟨hu, hv⟩ := abs_le.mp hy
          obtain ⟨hl'', hr''⟩ := g.bounds i k
          constructor <;> linarith
      · exact ⟨k, hk, i, by rw [abs_le]; constructor <;> linarith⟩
    have : 1 ≤ g.boundaryCharge R r y := by
      have := single_le_sum
        (f := fun l : ℤ ↦ if ∃ j, |y - g.left j l| ≤ r then (1 : ℝ) else 0)
        (fun _ _ ↦ by split <;> norm_num) hlk
      rwa [ite_eq_left hl'] at this
    linarith [hW' y]

private theorem expected_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hdisp : g.Disperses P x δ) (t : ℝ) :
    (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t)
        + (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  -- Sum of pointwise inclusion terms equals expected score.
  have hexp : (∑ p ∈ P, w p * g.inclusion W R (3 * δ) (x p + t)) =
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t) := by
    simp only [inclusion, score, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun p _ ↦ ?_
    split <;> ring
  -- Each period charged a boundary loss at most M.
  have hbdry : (∑ p ∈ P, w p * g.boundaryCharge R (3 * δ) (x p + t)) ≤ 2 * R / B * M := by
    simp only [boundaryCharge, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_periods hB hR) hM)
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k _
    refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
    rintro p hp ⟨i, hi⟩ q hq ⟨j, hj⟩
    exact hdisp t k p hp q hq i j hi hj
  calc
    _ ≤ ∑ p ∈ P, w p * (g.inclusion W R (3 * δ) (x p + t) +
        (g.boundaryCharge R (3 * δ) (x p + t) + 2 * (B / N))) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        (g.inclusion_bound hR hW hW' hlip _ _) (hw p hp).1
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, hexp]
      refine add_le_add le_rfl (add_le_add hbdry ?_)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp ↦
        mul_le_mul_of_nonneg_right (hw p hp).2 (by positivity)

/- ## Rounding and transfer from a net -/

private theorem bounded_score (g : Mesh B N)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (k : ℤ) (t : ℝ) :
    g.score P x w r i k t ∈ Set.Icc 0 M := by
  constructor
  · exact sum_nonneg fun p hp ↦ by split <;> [exact (hw p hp).1; exact le_rfl]
  refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
  rintro p hp ⟨hp₁, hp₂⟩ q hq ⟨hq₁, hq₂⟩
  by_contra h
  apply (hspace p hp q hq h).not_ge
  rw [abs_le]
  constructor <;> linarith [(g.length i k).2]

private theorem score_mono (g : Mesh B N) (hw : ∀ p ∈ P, 0 ≤ w p) (i : Fin N) (k : ℤ)
    {r r' t t' : ℝ} (h : |t - t'| ≤ r - r') :
    g.score P x w r i k t ≤ g.score P x w r' i k t' := by
  obtain ⟨ht, ht'⟩ := abs_le.mp h
  apply sum_le_sum
  intro p hp
  split
  · rename_i hh
    rw [ite_eq_left (by constructor <;> linarith [hh.1, hh.2])]
  · split <;> [exact hw p hp; exact le_rfl]

private theorem exists_net (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset ℝ, T.card ≤ 2 * R / δ + 1 ∧
      ∀ t : ℝ, |t| ≤ R → ∃ y ∈ T, |t - y| ≤ δ := by
  refine ⟨(range (⌊2 * R / δ⌋₊ + 1)).image (fun i : ℕ ↦ i * δ - R), ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro t ht
    obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
    refine ⟨⌊(t + R) / δ⌋₊ * δ - R, ?_, ?_⟩
    · apply mem_image_of_mem
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have h₀ := Nat.floor_le (div_nonneg (show 0 ≤ t + R by linarith) hδ.le)
      have h₁ := Nat.lt_floor_add_one ((t + R) / δ)
      rw [le_div_iff₀ hδ] at h₀
      rw [div_lt_iff₀ hδ] at h₁
      rw [abs_le]
      constructor <;> linarith

/- Main finite sampling assertion. The selected lifts of cells, even trimmed by `δ`,
capture, simultaneously at every shift `|t| ≤ R`, the mass suggested by `W` on
an inner window (or more), up to three errors.
The sources of error are displayed on the right: Hoeffding (`ε`), boundary loss
(`2 * R / B * M`) and Lipschitz variation within a cell. The lifts lie in the larger
window `[-R, R]`. -/
theorem sample (g : Mesh B N) (hdisp : g.Disperses P x δ)
    (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z + k * B) ≤ 1)
    (hR : 4 * B ≤ R) (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {θ ε : ℝ} (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : 2 * R / δ + 1 ≤ exp (θ * ε - N * (θ * M) ^ 2)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, |t| ≤ R →
        (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
          ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hw' : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ (hw p hp).1
  have hW' : ∀ z, W z ≤ 1 := fun z ↦ by simpa using hprob z {0}
  obtain ⟨T, hcard, hnet⟩ := exists_net (show 0 ≤ R by linarith) hδ
  -- Lift cells with reference subprobabilities, using the scores on the net at trim `2δ`.
  obtain ⟨a, ha, hround⟩ := choose_options (ε := ε) T ⟨0, zero_mem_periods hB hR⟩
    (g.score P x w (2 * δ)) (fun i k ↦ W (g.left i k))
    (fun _ _ _ ↦ hW _) (fun _ ↦ hprob _ _) hM
    (fun _ _ _ _ _ ↦ g.bounded_score hspace hM hw (by positivity) _ _ _)
    hθ hsmall (by simpa using hcard.trans hunion)
  refine ⟨a, ?_, ?_⟩
  · intro i
    have ⟨h₀, h₁⟩ := (mem_periods hB _).mp (ha i)
    have ⟨h₀', h₁'⟩ := g.bounds i (a i)
    exact ⟨h₀.trans h₀', h₁'.trans h₁⟩
  · intro t ht
    obtain ⟨y, hy, hty⟩ := hnet t ht
    apply (g.expected_bound hR hW hW' hlip hM hw hdisp t).trans
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ ((hround y hy).trans ?_)
    · -- trim 3δ at t → trim 2δ at y
      refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (g.score_mono hw' i k (by linarith)) (hW _)
    · -- trim 2δ at y → trim δ at t
      refine add_le_add ?_ le_rfl
      apply sum_le_sum
      intro i _
      exact g.score_mono hw' i (a i) (by rw [abs_sub_comm]; linarith)

end Mesh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Select/Statement.lean -/
section

/- # Weighted excess: selection statement -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped ComplexConjugate

/- The weighted excess lemma (a:weighted in the manuscript), with parameters specialized for
rounding on regular bands, for any family with the finite Gaussian explicit formula.

* `w g` is the prime weight including the log factor.
* `r g` is the family of residues.
* The hypotheses include that at a real pole strictly between 1/2 and 1 the residues
  sum to zero (as in a:realclass), and that there is some off-line pole (real or complex)
  in this family.
* As in the paper the conclusions concern a Lipschitz weight (we only need a
  *sub*probability, using a cutoff in the sum). We require the excess on a whole band
  of dilations at each sufficiently large scale, with one choice of `g` working for all
  these scales. -/
def Selects : Prop :=
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → ∑ g, r g x = 0) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Width.lean -/
section

/- # Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')

lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le

lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp

lemma map {S : Type*} [Semiring S] (hx : WidthLE x h) (f : R →+* S) :
    WidthLE (f x) h :=
  fun σ => hx (σ.comp f)

lemma natCast {n : ℕ} (hn : n ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_natCast, Complex.norm_natCast]

lemma mul (hx : WidthLE x h) (hy : WidthLE y k) : WidthLE (x * y) (h + k) := by
  intro σ
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (Real.exp_pos _).le

lemma pow (hx : WidthLE x h) (n : ℕ) : WidthLE (x ^ n) (n * h) := by
  intro σ
  rw [map_pow, norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) _

lemma add_of_le (hx : WidthLE x h) (hy : WidthLE y k) {u : ℝ}
    (hu : Real.exp h + Real.exp k ≤ Real.exp u) : WidthLE (x + y) u := by
  intro σ
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx σ) (hy σ)).trans hu)

lemma add_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x + y) (h + Real.log 2) := by
  apply hx.add_of_le hy
  rw [Real.exp_add, Real.exp_log (by norm_num), mul_two]

lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))

variable {ι : Type*} {s : Finset ι} {f : ι → R}

lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs

lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

lemma sum (hf : ∀ i ∈ s, WidthLE (f i) h) :
    WidthLE (∑ i ∈ s, f i) (h + Real.log s.card) := by
  apply sum_of_card hf
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with he | hp
  · exact he ▸ (Real.exp_pos _).le
  exact (Real.exp_log hp).ge

end Semiring

lemma prod {R : Type*} [CommSemiring R] {ι : Type*} {s : Finset ι} {f : ι → R}
    {h : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (h i)) :
    WidthLE (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  intro σ
  rw [map_prod, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => hf i hi σ)

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]

lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ

lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sub_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x - y) (h + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add_same hy.neg

end Ring

end WidthLE

open NumberField

variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}

/- A map from the ring of integers into `ℂ` extends to the number field. -/
lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩

omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))

omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _

lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'

lemma WidthLE.of_place (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp h) : WidthLE x h :=
  .of_embedding fun σ => hx (.mk σ)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Coord.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

variable (K : Type*) [Field K] [NumberField K]

private def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv

/- A fixed cost for switching between integral coordinates and embeddings. -/
def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1

lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost
  positivity

variable {K}

private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _

private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le

variable {h : ℝ}

private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx

lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i

variable {x : 𝓞 K}

/- The cost from widths to integral coordinates. -/
lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i

/- The cost from integral coordinates to widths. -/
lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean -/
section

/- # Counting by width; injectivity of reduction on width boxes

If a norm is large enough that a difference cannot fit in the ideal,
the box injects into the quotient. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K} {h : ℝ}

lemma absNorm_span_eq_prod (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ v : InfinitePlace K, v x ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Ideal.absNorm_span_singleton,
    Nat.cast_natAbs]
  norm_cast

lemma WidthLE.absNorm_span_le (hx : WidthLE x h) :
    Ideal.absNorm (Ideal.span {x}) ≤ Real.exp (finrank ℚ K * h) := by
  rw [absNorm_span_eq_prod, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg v _) _)
    (fun v _ => pow_le_pow_left₀ (apply_nonneg v _) (hx.place v) _)

/- Reduction modulo an ideal with sufficiently large norm is injective on a width box. -/
lemma WidthLE.eq_of_sub_mem (hx : WidthLE x h) (hy : WidthLE y h) {I : Ideal (𝓞 K)}
    (hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I) (he : x - y ∈ I) :
    x = y := by
  by_contra hne
  have hp : 0 < Ideal.absNorm (Ideal.span {x - y}) := by
    rwa [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot, sub_eq_zero]
  have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr he))
  exact not_le_of_gt hi ((Nat.cast_le.mpr hle).trans (hx.sub_same hy).absNorm_span_le)

/- A ring map to `ZMod m` separates integers in a small enough width box. -/
lemma WidthLE.eq_of_map_eq (hx : WidthLE x h) (hy : WidthLE y h)
    {m : ℕ} (hm : 0 < m) (hl : finrank ℚ K * (h + Real.log 2) < Real.log m)
    (f : 𝓞 K →+* ZMod m) (he : f x = f y) : x = y := by
  apply hx.eq_of_sub_mem hy (I := RingHom.ker f) _ (by rw [RingHom.mem_ker, map_sub, he, sub_self])
  have e : Ideal.absNorm (RingHom.ker f) = m := by
    rw [Ideal.absNorm_apply]
    exact (Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)).toEquiv).trans
      (Nat.card_zmod _)
  rw [e]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mp hl

abbrev WidthBox (K : Type*) [Field K] [NumberField K] (h : ℝ) :=
  {x : 𝓞 K // WidthLE x h}

private lemma box_bound (K : Type*) [Field K] [NumberField K] (h : ℝ) :
    Finite (WidthBox K h) ∧
    Nat.card (WidthBox K h) ≤ (2 * Real.exp h + 1) ^ finrank ℚ K := by
  let m := ⌊2 * Real.exp h⌋₊ + 1
  have hm : 2 * Real.exp h < m := by
    simpa [m] using Nat.lt_floor_add_one (2 * Real.exp h)
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have e : Ideal.absNorm I = m ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I := by
    rw [e, Nat.cast_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    exact pow_lt_pow_left₀ hm (by positivity) Module.finrank_pos.ne'
  have hpos : 0 < Ideal.absNorm I := Nat.cast_pos.mp ((Real.exp_pos _).trans hi)
  rw [Ideal.absNorm_apply] at hpos
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp hpos).2
  let f : WidthBox K h → 𝓞 K ⧸ I := fun x => Ideal.Quotient.mk I x.val
  have hinj : Function.Injective f := fun x y he =>
    Subtype.ext (x.prop.eq_of_sub_mem y.prop hi (Ideal.Quotient.eq.mp he))
  refine ⟨Finite.of_injective f hinj, ?_⟩
  have hc : Nat.card (WidthBox K h) ≤ Ideal.absNorm I := by
    rw [Ideal.absNorm_apply]
    exact (show Nat.card (WidthBox K h) ≤ Nat.card (𝓞 K ⧸ I) from Nat.card_le_card_of_injective f hinj)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [e, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa [m] using Nat.floor_le (by positivity : 0 ≤ 2 * Real.exp h)) _

instance : Finite (WidthBox K h) := (box_bound K h).1

instance : Nonempty (WidthBox K h) := ⟨0, WidthLE.zero⟩

/- A field-independent bound per degree. -/
lemma log_card_widthBox_le (K : Type*) [Field K] [NumberField K] {h : ℝ} (hh : 0 ≤ h) :
    Real.log (Nat.card (WidthBox K h)) ≤ finrank ℚ K * (h + Real.log 3) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos), Real.exp_nat_mul, Real.exp_add,
    Real.exp_log (by norm_num)]
  exact (box_bound K h).2.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Balance.lean -/
section

/- # Balanced generators

Mathlib's fundamental cone realizes the log-domain balancing argument via
Dirichlet's theorem. We bound log coordinates on its unit norm slice
using containment in a compact set. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField NumberField.mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

private lemma cone_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ fundamentalCone K, mixedEmbedding.norm x = 1 →
      ∀ v, |Real.log (normAtPlace v x)| ≤ C := by
  classical
  obtain ⟨t, hsub, ht⟩ : ∃ t, fundamentalCone.normLeOne K ⊆ t ∧ IsCompact t := by
    obtain ⟨r, hr⟩ := (fundamentalCone.isBounded_normLeOne K).subset_closedBall (0 : mixedSpace K)
    exact ⟨_, hr, isCompact_closedBall _ _⟩
  let s := t ∩ {x | mixedEmbedding.norm x = 1}
  have hs : IsCompact s :=
    ht.inter_right (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  let f (x : mixedSpace K) (v) := Real.log (normAtPlace v x)
  have hf : ContinuousOn f s := by
    refine continuousOn_pi.mpr fun v => (continuous_normAtPlace v).continuousOn.log ?_
    intro x hx
    exact mixedEmbedding.norm_ne_zero_iff.mp
      (by rw [show mixedEmbedding.norm x = 1 from hx.2]; exact one_ne_zero) v
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  refine ⟨max C 1, by positivity, ?_⟩
  intro x hx hnorm v
  have hxs : x ∈ s :=
    ⟨hsub (fundamentalCone.mem_normLeOne.mpr ⟨hx, hnorm.le⟩), hnorm⟩
  exact (norm_le_pi_norm (f x) v).trans ((hC x hxs).trans (le_max_left _ _))

/- Uniform balance of generators, given norm in exponential form. -/
theorem exists_balanced_generator :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (𝓞 K)) (h : ℝ), I.IsPrincipal →
      I.absNorm = Real.exp (Module.finrank ℚ K * h) →
        ∃ y, Ideal.span {y} = I ∧ ∀ σ : 𝓞 K →+* ℂ,
          Real.exp (h - C) ≤ ‖σ y‖ ∧ ‖σ y‖ ≤ Real.exp (h + C) := by
  obtain ⟨C, hpos, hC⟩ := cone_bound K
  refine ⟨C, hpos, ?_⟩
  rintro I h ⟨x, hx⟩ hnorm
  change I = Ideal.span {x} at hx
  rw [hx, absNorm_span_eq_prod] at hnorm
  have hnx : mixedEmbedding.norm (mixedEmbedding K x) = Real.exp (Module.finrank ℚ K * h) := by
    simpa only [mixedEmbedding.norm_apply, normAtPlace_apply] using hnorm
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
    (show mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 by rw [hnx]; positivity)
  let y : 𝓞 K := u * x
  refine ⟨y, (Ideal.span_singleton_mul_left_unit u.isUnit x).trans hx.symm, ?_⟩
  have e : u • mixedEmbedding K x = mixedEmbedding K y :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  rw [e] at hu
  let z := Real.exp (-h) • mixedEmbedding K y
  have hz : z ∈ fundamentalCone K :=
    fundamentalCone.smul_mem_of_mem hu (Real.exp_pos _).ne'
  have hnz : mixedEmbedding.norm z = 1 := by
    rw [mixedEmbedding.norm_smul, ← e, norm_unit_smul, hnx, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' y]
  let v := InfinitePlace.mk σ'
  change _ ≤ v y ∧ v y ≤ _
  have hy := fundamentalCone.normAtPlace_pos_of_mem hu v
  rw [normAtPlace_apply] at hy
  have hlog := hC _ hz hnz v
  rw [normAtPlace_smul, abs_of_pos (Real.exp_pos _), normAtPlace_apply,
    Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, abs_le] at hlog
  rw [← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
  constructor <;> linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean -/
section

/- # Generator and representative estimates for the digit prime

If `i*t ≤ j`, `P.quotPow j i t` is the integral quotient
`β_j / β_i ^ t`. This covers, for example, quotients by powers of `α`.
We give its log-width bound with error term `(t+1)*P.C`.
For the case `t = 1`, see `P.quot j i`.

We also include `P.div j x` (exact division by `β_j` for divisible inputs). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma q_pos : 0 < P.q := P.prime_q.pos

lemma q_one_lt : 1 < P.q := P.prime_q.one_lt

lemma c_pos : 0 < P.c :=
  div_pos (Real.log_pos (by exact_mod_cast P.q_one_lt))
    (by exact_mod_cast Module.finrank_pos)

lemma width_rep (j) (x) : WidthLE (P.rep j x) (j * P.c + P.C) :=
  P.width_rep' j x

lemma width_repOne (x) : WidthLE (P.repOne x) (P.c + P.C) := by
  unfold repOne
  exact (P.width_rep 1 _).mono (by simp)

lemma width_β (j) : WidthLE (P.β j) (j * P.c + P.C) :=
  P.width_β' j

lemma width_α : WidthLE P.α (P.c + P.C) :=
  (P.width_β 1).mono (by simp)

lemma β_lower (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp (j * P.c - P.C) ≤ ‖σ (P.β j)‖ :=
  P.β_lower' j σ

lemma span_α : Ideal.span {P.α} = P.p.asIdeal := by
  rw [α, P.span_β, pow_one]

lemma β_ne_zero (j) : P.β j ≠ 0 := by
  rw [Ne, ← Ideal.span_singleton_eq_bot, P.span_β]
  exact pow_ne_zero _ P.p.ne_bot

lemma α_ne_zero : P.α ≠ 0 := P.β_ne_zero _

lemma β_dvd_β {i j : ℕ} (h : i ≤ j) : P.β i ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, P.span_β, P.span_β]
  exact Ideal.pow_le_pow_right h

lemma α_dvd_β {j : ℕ} (h : 0 < j) : P.α ∣ P.β j := P.β_dvd_β h

lemma β_pow_dvd_β {i j t : ℕ} (h : i * t ≤ j) : P.β i ^ t ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_pow,
    P.span_β, P.span_β, ← pow_mul]
  exact Ideal.pow_le_pow_right h

lemma α_pow_dvd_β {j t : ℕ} (h : t ≤ j) : P.α ^ t ∣ P.β j :=
  P.β_pow_dvd_β (by simpa using h)

/- ### Exact division by generator powers -/

open Classical in
/- Division by `β_i ^ t`, exact for divisible inputs (zero otherwise). -/
def divPow (i t : ℕ) (x : 𝓞 K) : 𝓞 K :=
  if h : P.β i ^ t ∣ x then Classical.choose h else 0

lemma mul_divPow {i t} {x} (h : P.β i ^ t ∣ x) :
    P.β i ^ t * P.divPow i t x = x := by
  rw [divPow, dite_eq_left h]
  exact (Classical.choose_spec h).symm

/- A width bound after division by a generator power.
If division wasn't exact, the result holds trivially since the function returned zero. -/
lemma width_divPow (i t) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.divPow i t x) (h - t * (i * P.c - P.C)) := by
  by_cases hd : P.β i ^ t ∣ x
  · intro σ
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (P.β_lower i σ) _) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, P.mul_divPow hd]
    exact hx σ
  · rw [divPow, dite_eq_right hd]
    exact WidthLE.zero

/- Division by `β_j`, exact for divisible inputs (zero otherwise). -/
def div (j : ℕ) (x : 𝓞 K) : 𝓞 K :=
  P.divPow j 1 x

lemma mul_div {j} {x} (h : P.β j ∣ x) :
    P.β j * P.div j x = x := by
  simpa [div] using P.mul_divPow (i := j) (t := 1) (x := x) (by simpa)

lemma div_mul {j} {x} (h : P.β j ∣ x) :
    P.div j x * P.β j = x := by rw [mul_comm, P.mul_div h]

lemma width_div (j) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.div j x) (h - j * P.c + P.C) := by
  exact (P.width_divPow j 1 hx).mono (by push_cast; exact le_of_eq (by ring))

/- Integral quotient `β_j / β_i ^ t` (for `i*t ≤ j`). -/
def quotPow (j i t : ℕ) : 𝓞 K :=
  P.divPow i t (P.β j)

lemma mul_quotPow {i j t} (h : i * t ≤ j) :
    P.β i ^ t * P.quotPow j i t = P.β j :=
  P.mul_divPow (P.β_pow_dvd_β h)

lemma quotPow_mul {i j t} (h : i * t ≤ j) :
    P.quotPow j i t * P.β i ^ t = P.β j := by rw [mul_comm, P.mul_quotPow h]

lemma width_quotPow (j i t) :
    WidthLE (P.quotPow j i t) (j * P.c - t * (i * P.c) + (t + 1) * P.C) :=
  (P.width_divPow i t (P.width_β j)).mono (le_of_eq (by ring))

/- Integral quotient `β_j / β_i` (for `i ≤ j`). -/
def quot (j i : ℕ) : 𝓞 K :=
  P.div i (P.β j)

lemma mul_quot {i j} (h : i ≤ j) :
    P.β i * P.quot j i = P.β j :=
  P.mul_div (P.β_dvd_β h)

lemma quot_mul {i j} (h : i ≤ j) :
    P.quot j i * P.β i = P.β j := by rw [mul_comm, P.mul_quot h]

lemma width_quot (j i) : WidthLE (P.quot j i) (j * P.c - i * P.c + 2 * P.C) :=
  (P.width_div i (P.width_β j)).mono (le_of_eq (by ring))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean -/
section

/- # Digit reductions

* The residue field is `ZMod P.q`.
* Reduction at one precision can be truncated to any earlier precision.
* Each new layer is an additive copy of the residue field by multiplication
  by the corresponding `β`. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma surjective_red (j) : Function.Surjective (P.red j) :=
  fun x => ⟨_, P.red_rep j x⟩

lemma red_eq_zero {j} {x} : P.red j x = 0 ↔ P.β j ∣ x := by
  rw [← RingHom.mem_ker, P.ker_red, ← P.span_β, Ideal.mem_span_singleton]

@[simp] lemma red_β (j) : P.red j (P.β j) = 0 := P.red_eq_zero.mpr (dvd_refl _)

/- ### The residue field -/

@[simp] lemma res_repOne (x) : P.res (P.repOne x) = x := by
  simp [res, repOne]

lemma surjective_res : Function.Surjective P.res :=
  fun x => ⟨_, P.res_repOne x⟩

lemma res_eq_zero {x} : P.res x = 0 ↔ P.α ∣ x := by
  simp [res, α, P.red_eq_zero]

@[simp] lemma res_α : P.res P.α = 0 := P.res_eq_zero.mpr (dvd_refl _)

lemma ker_res : RingHom.ker P.res = P.p.asIdeal := by
  rw [← P.span_α]
  ext
  rw [RingHom.mem_ker, P.res_eq_zero, Ideal.mem_span_singleton]

/- Residue-field isomorphism, matching `res`. -/
def equiv : 𝓞 K ⧸ P.p.asIdeal ≃+* ZMod P.q :=
  (Ideal.quotEquivOfEq P.ker_res.symm).trans
    (RingHom.quotientKerEquivOfSurjective P.surjective_res)

@[simp] lemma equiv_mk (x) : P.equiv (Ideal.Quotient.mk _ x) = P.res x := rfl

/- ### Truncation -/

/- Truncation ring hom to any lower precision. -/
def trunc {j n : ℕ} (hj : j ≤ n) : ZMod (P.q ^ n) →+* ZMod (P.q ^ j) :=
  ZMod.castHom (pow_dvd_pow P.q hj) _

lemma trunc_surjective {j n} (hj : j ≤ n) : Function.Surjective (P.trunc hj) :=
  ZMod.ringHom_surjective _

@[simp] lemma trunc_red {j n} (hj : j ≤ n) (x) :
    P.trunc hj (P.red n x) = P.red j x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (P.red n x)
  have d : P.β n ∣ k - x := P.red_eq_zero.mp (by rw [map_sub, map_intCast, hk, sub_self])
  have := P.red_eq_zero.mpr ((P.β_dvd_β hj).trans d)
  rw [map_sub, map_intCast] at this
  rw [← hk, map_intCast]
  exact sub_eq_zero.mp this

@[simp] lemma trunc_trunc {i j n} (hi : i ≤ j) (hj : j ≤ n) (x) :
    P.trunc hi (P.trunc hj x) = P.trunc (hi.trans hj) x := by
  obtain ⟨x, rfl⟩ := P.surjective_red n x
  simp

/- ### Layers -/

lemma red_β_mul_eq_zero {j} {x} : P.red (j + 1) (P.β j * x) = 0 ↔ P.res x = 0 := by
  rw [P.red_eq_zero, P.res_eq_zero,
    ← mul_dvd_mul_iff_left (c := x) (P.β_ne_zero j)]
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton, P.span_β, P.span_β, P.span_α, pow_succ]

lemma red_β_mul_eq {j} {x y} :
    P.red (j + 1) (P.β j * x) = P.red (j + 1) (P.β j * y) ↔ P.res x = P.res y := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, P.red_β_mul_eq_zero, map_sub, sub_eq_zero]

/- Embed a fresh digit as the `j`th place using `β j`. -/
def layer (j : ℕ) : ZMod P.q →+ ZMod (P.q ^ (j + 1)) where
  toFun x := P.red (j + 1) (P.β j * P.repOne x)
  map_zero' := by rw [P.red_β_mul_eq_zero, P.res_repOne]
  map_add' x y := by rw [← map_add, ← mul_add, P.red_β_mul_eq, map_add]; simp

lemma layer_res (j x) : P.layer j (P.res x) = P.red (j + 1) (P.β j * x) :=
  P.red_β_mul_eq.mpr (P.res_repOne _)

lemma layer_injective (j) : Function.Injective (P.layer j) := by
  intro x y h
  have := P.red_β_mul_eq.mp h
  rwa [P.res_repOne, P.res_repOne] at this

lemma layer_exact (j) : Function.Exact (P.layer j) (P.trunc (Nat.le_succ j)) := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := P.surjective_red _ y
    rw [P.trunc_red, P.red_eq_zero]
    rintro ⟨x, rfl⟩
    exact ⟨P.res x, P.layer_res j x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := P.surjective_res x
    rw [P.layer_res, P.trunc_red, map_mul, P.red_β, zero_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/BandOps.lean -/
section

/- # Operations on bands

Single-interval bands and positive rescaling by division. These are used in
choosing the frequency bands for low signals. -/

section
noncomputable section

open Set Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

section Single
variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

/- Band consisting of a single interval `[a, b]`. -/
def single (ha : 0 < a) (hab : a < b) : Band where
  intervals := {(a, b)}
  pos := by simpa using ha
  lt := by simpa using hab
  separated := by simp

@[simp] lemma card_single : (single ha hab).card = 1 := by simp [card, single]

@[simp] lemma carrier_single : (single ha hab).carrier = Icc a b := by simp [carrier, single]

@[simp] lemma logLength_single : (single ha hab).logLength = log b - log a := by
  simp [logLength, single]

lemma fundamental_single {r : ℝ} (hr : 1 < r) (hb : b = r * a) :
    (single ha hab).Fundamental r := by
  subst b
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ⟨?_, by simp [log_mul hr0.ne' ha.ne']⟩
  intro x hx
  obtain ⟨n, ⟨hl, hu⟩, _⟩ := existsUnique_add_zsmul_mem_Ico (log_pos hr) (log x) (log a)
  refine ⟨n, ?_⟩
  rw [carrier_single, mul_comm r]
  have hp : 0 < x * r ^ n := by positivity
  rw [mem_Icc, ← log_le_log_iff ha hp, ← log_le_log_iff hp (mul_pos ha hr0),
    log_mul hx.ne' (by positivity), log_zpow, log_mul ha.ne' hr0.ne']
  simpa using And.intro hl hu.le

end Single

section Div

variable (B : Band) {k : ℝ} (hk : 0 < k)

/- Band rescaled by division by `k`; set `{x | k * x ∈ B.carrier}`. -/
def div (hk : 0 < k) : Band where
  intervals := B.intervals.image fun i => (i.1 / k, i.2 / k)
  pos i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact div_pos (B.pos i hi) hk
  lt i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact (div_lt_div_iff_of_pos_right hk).mpr (B.lt i hi)
  separated i hi' j hj' h := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    simpa [div_le_div_iff_of_pos_right hk] using B.separated i hi j hj (by rintro rfl; exact h rfl)

include hk in
private lemma div_inj :
    Function.Injective (fun i : ℝ × ℝ => (i.1 / k, i.2 / k)) := by
  simp [Function.Injective, div_left_inj' hk.ne']

@[simp] lemma card_div : (B.div hk).card = B.card :=
  Finset.card_image_of_injective _ (div_inj hk)

@[simp] lemma logLength_div : (B.div hk).logLength = B.logLength := by
  simp only [logLength, div, Finset.sum_image (div_inj hk).injOn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [log_div ((B.pos i hi).trans (B.lt i hi)).ne' hk.ne', log_div (B.pos i hi).ne' hk.ne']
  exact sub_sub_sub_cancel_right _ _ _

lemma mem_carrier_div {x} : x ∈ (B.div hk).carrier ↔ k * x ∈ B.carrier := by
  simp [mem_carrier, div, mem_Icc, div_le_iff₀' hk, le_div_iff₀' hk]

lemma mem_interior_div {x} : x ∈ interior (B.div hk).carrier ↔ k * x ∈ interior B.carrier := by
  let f := Homeomorph.mulLeft₀ k hk.ne'
  rw [show (B.div hk).carrier = f ⁻¹' B.carrier from ext (fun _ => B.mem_carrier_div hk),
    ← Homeomorph.preimage_interior]
  rfl

lemma Fundamental.div {B : Band} {r k : ℝ} (h : B.Fundamental r) (hk : 0 < k) :
    (B.div hk).Fundamental r := by
  refine ⟨?_, by rw [logLength_div, h.length]⟩
  intro x hx
  obtain ⟨n, hn⟩ := h.covers (k*x) (mul_pos hk hx)
  exact ⟨n, by rwa [mem_carrier_div, ← mul_assoc]⟩

end Div

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

end
end

end
