import Mathlib

/-
Bundled number-field lattice, character, and Hecke L-function helpers
from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary in
https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
Modules included: Basic, CycloPrimes, HeckeDefs, QCharBasic, SWDefs, Arithmetic, CycloCounts, IdealConvolution.
-/

section
-- Bundled module Basic
/- Common definitions for integral lattices and ideals. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

abbrev Idx (K : Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

abbrev deg (K : Type) [Field K] [NumberField K] := Fintype.card (Idx K)

abbrev Fr (K : Type) [Field K] [NumberField K] := (𝓞 K) →+ AddCircle (1 : ℝ)

abbrev Arch (K : Type) [Field K] [NumberField K] := InfinitePlace K → ℂ

variable {K : Type} [Field K] [NumberField K]

theorem deg_eq (K : Type) [Field K] [NumberField K] : deg K = Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis (RingOfIntegers.basis K)]

theorem deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  rw [deg_eq]
  exact Module.finrank_pos

def coord (x : 𝓞 K) (i : Idx K) : ℤ := (RingOfIntegers.basis K).repr x i

def ht (x : 𝓞 K) : ℝ := ‖fun i => (coord x i : ℝ)‖

def nrm (x : 𝓞 K) : ℕ := (Algebra.norm ℤ x).natAbs

def spanI (x : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {x}

def emb (x : 𝓞 K) : Arch K := fun v => v.embedding (x : K)

def wave (t : Fr K) (x : 𝓞 K) : ℂ := (AddCircle.toCircle (t x) : ℂ)

def width (t : Fr K) : ℝ := ‖fun i => t (RingOfIntegers.basis K i)‖

def idealLayer (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_eq n).toFinset).filter (· ≠ 0)

def idealBall (K : Type) [Field K] [NumberField K] (X : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le X).toFinset).filter (· ≠ 0)

def vm (I : Ideal (𝓞 K)) : ℝ :=
  if h : IsPrimePow I then Real.log (Ideal.absNorm (Classical.choose h) : ℝ) else 0

def wt (x : 𝓞 K) : ℝ := vm (spanI x)

theorem mem_idealLayer {I : Ideal (𝓞 K)} {n : ℕ} :
    I ∈ idealLayer K n ↔ I ≠ 0 ∧ Ideal.absNorm I = n := by simp [idealLayer, and_comm]

theorem mem_idealBall {I : Ideal (𝓞 K)} {X : ℕ} :
    I ∈ idealBall K X ↔ I ≠ 0 ∧ Ideal.absNorm I ≤ X := by simp [idealBall, and_comm]

theorem absNorm_spanI (x : 𝓞 K) : Ideal.absNorm (spanI x) = nrm x :=
  Ideal.absNorm_span_singleton x

omit [NumberField K] in
theorem spanI_mul (x y : 𝓞 K) : spanI (x * y) = spanI x * spanI y :=
  (Ideal.span_singleton_mul_span_singleton x y).symm

omit [NumberField K] in
theorem spanI_eq_zero {x : 𝓞 K} : spanI x = 0 ↔ x = 0 :=
  Ideal.span_singleton_eq_bot

theorem nrm_eq_zero {x : 𝓞 K} : nrm x = 0 ↔ x = 0 := by
  rw [← absNorm_spanI, Ideal.absNorm_eq_zero_iff]
  exact spanI_eq_zero

omit [NumberField K] in
theorem nrm_mul (x y : 𝓞 K) : nrm (x * y) = nrm x * nrm y := by
  simp [nrm, map_mul, Int.natAbs_mul]

theorem nrm_natCast (K : Type) [Field K] [NumberField K] (n : ℕ) :
    nrm (n : 𝓞 K) = n ^ deg K := by
  rw [nrm, Algebra.norm_natCast, RingOfIntegers.rank, deg_eq, Int.natAbs_pow]
  simp

end CMGold
end
end

section
-- Bundled module CycloPrimes
/-! Prime ideals over a rational prime in a cyclotomic field of prime conductor. -/

open NumberField Ideal IsCyclotomicExtension.Rat
open scoped Classical
noncomputable section
namespace CMGold

def idealOver (K : Type) [Field K] [NumberField K] (q : ℕ) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K)

def cycloInertia (p q : ℕ) : ℕ :=
  if q = p then 1 else orderOf (q : ZMod p)

section
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : Ideal (𝓞 K)}

private lemma span_prime_ne_bot (hq : Nat.Prime q) : span {(q : ℤ)} ≠ ⊥ :=
  mt span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)

lemma mem_idealOver (hq : Nat.Prime q) :
    P ∈ idealOver K q ↔ P ∈ (span {(q : ℤ)}).primesOver (𝓞 K) := by
  have : Fact q.Prime := ⟨hq⟩
  exact IsDedekindDomain.mem_primesOverFinset_iff (span_prime_ne_bot hq) (𝓞 K)

lemma idealOver_card (K : Type) [Field K] [NumberField K] (hq : Nat.Prime q) :
    (idealOver K q).card = ((span {(q : ℤ)}).primesOver (𝓞 K)).ncard := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← Set.ncard_coe_finset, idealOver, IsDedekindDomain.coe_primesOverFinset
    (span_prime_ne_bot hq)]

lemma prime_of_mem_idealOver (hq : Nat.Prime q) (hP : P ∈ idealOver K q) : Prime P :=
  Ideal.prime_of_mem_primesOver (span_prime_ne_bot hq) ((mem_idealOver hq).mp hP)

lemma mem_idealOver_of_mem (hq : Nat.Prime q) (hP : Prime P) (hm : (q : 𝓞 K) ∈ P) :
    P ∈ idealOver K q := by
  have : Fact q.Prime := ⟨hq⟩
  have : P.IsPrime := Ideal.isPrime_of_prime hP
  have hmax : (span {(q : ℤ)}).IsMaximal := inferInstance
  refine (mem_idealOver hq).mpr ⟨inferInstance, ⟨hmax.eq_of_le ?_ ?_⟩⟩
  · exact (inferInstance : (under ℤ P).IsPrime).ne_top
  · rw [span_singleton_le_iff_mem, mem_under, map_natCast]
    exact hm

lemma exists_mem_idealOver (hP : Prime P) : ∃ q : ℕ, q.Prime ∧ P ∈ idealOver K q := by
  have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨q, _, _, hm, hq, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  exact ⟨q, hq, mem_idealOver_of_mem hq hP hm⟩

lemma mem_idealOver_of_prime_pow (hq : Nat.Prime q) (hP : Prime P) {k : ℕ}
    (hk : 0 < k) {I : Ideal (𝓞 K)} (hd : P ∣ I) (hn : absNorm I = q ^ k) :
    P ∈ idealOver K q := by
  refine mem_idealOver_of_mem hq hP (((Ideal.isPrime_of_prime hP).pow_mem_iff_mem k hk).mp ?_)
  rw [← Nat.cast_pow, ← hn]
  exact (Ideal.dvd_iff_le.mp hd) (absNorm_mem I)

end

section
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
  [hK : IsCyclotomicExtension {p} ℚ K] {q : ℕ} {P : Ideal (𝓞 K)}

lemma cycloInertia_eq (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    cycloInertia p q = P.inertiaDeg ℤ := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  by_cases hqp : q = p
  · subst q
    rw [cycloInertia, ite_eq_left rfl, inertiaDeg_eq_of_prime p K P]
  · have hd := mt (Nat.prime_dvd_prime_iff_eq hq hp.out).mp hqp
    rw [cycloInertia, ite_eq_right hqp, inertiaDeg_eq_of_not_dvd q K P hd]

lemma cycloInertia_pos_of_mem (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    0 < cycloInertia p q := by
  have := ((mem_idealOver hq).mp hP).1
  rw [cycloInertia_eq p hq hP]
  exact Ideal.inertiaDeg_pos P ℤ

lemma absNorm_of_mem_idealOver (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    absNorm P = q ^ cycloInertia p q := by
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  rw [cycloInertia_eq p hq hP]
  exact (Ideal.pow_inertiaDeg q P).symm

lemma cyclo_absNorm_prime (hP : Prime P) :
    absNorm P = p ∨ ∃ k : ℕ, 0 < k ∧ absNorm P = p * k + 1 := by
  obtain ⟨q, hq, hm⟩ := exists_mem_idealOver hP
  have hpos : 1 < absNorm P := by
    rw [absNorm_of_mem_idealOver p hq hm]
    exact one_lt_pow₀ hq.one_lt (cycloInertia_pos_of_mem p hq hm).ne'
  by_cases he : q = p
  · subst q
    left
    rw [absNorm_of_mem_idealOver p hq hm, cycloInertia, ite_eq_left rfl, pow_one]
  · have hcast : (absNorm P : ZMod p) = 1 := by
      rw [absNorm_of_mem_idealOver p hq hm, cycloInertia, ite_eq_right he, Nat.cast_pow,
        pow_orderOf_eq_one]
    have hmod : absNorm P % p = 1 := by
      rw [← ZMod.val_natCast, hcast, ZMod.val_one]
    have hd := Nat.div_add_mod (absNorm P) p
    rw [hmod] at hd
    right
    refine ⟨absNorm P / p, ?_, hd.symm⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hd
    omega

lemma cyclo_prime_eq_of_absNorm {Q : Ideal (𝓞 K)} (hP : Prime P) (hQ : Prime Q)
    (h1 : absNorm P = p) (h2 : absNorm Q = p) : P = Q := by
  have hcard : (idealOver K p).card ≤ 1 := by
    rw [idealOver_card K hp.out, ncard_primesOver_of_prime p K]
  exact Finset.card_le_one.mp hcard P (mem_idealOver_of_mem hp.out hP (h1 ▸ absNorm_mem P))
    Q (mem_idealOver_of_mem hp.out hQ (h2 ▸ absNorm_mem Q))

end

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
  [hK : IsCyclotomicExtension {p} ℚ K]

lemma card_idealOver_mul_inertia {q : ℕ} (hq : Nat.Prime q) :
    (idealOver K q).card * cycloInertia p q = if q = p then 1 else p - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [idealOver_card K hq, cycloInertia]
  by_cases he : q = p
  · subst q
    rw [ncard_primesOver_of_prime p K, ite_eq_left rfl, ite_eq_left rfl, one_mul]
  · have hd := mt (Nat.prime_dvd_prime_iff_eq hq hp.out).mp he
    have := IsCyclotomicExtension.isGalois {p} ℚ K
    have hm := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (span {(q : ℤ)}) (𝓞 K) Gal(K/ℚ)
    rw [ramificationIdxIn_eq_of_not_dvd q K hd, inertiaDegIn_eq_of_not_dvd q K hd, one_mul,
      IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank p K,
      Nat.totient_prime hp.out] at hm
    rw [ite_eq_right he, ite_eq_right he]
    exact hm

lemma cyclo_card_prime_le (n : ℕ) :
    ((idealLayer K n).filter Prime).card ≤ p - 1 := by
  by_cases hn : ((idealLayer K n).filter Prime).Nonempty
  · obtain ⟨P, hP⟩ := hn
    obtain ⟨hm, hpP⟩ := Finset.mem_filter.mp hP
    obtain ⟨q, hq, hPq⟩ := exists_mem_idealOver hpP
    have he := (mem_idealLayer.mp hm).2.symm.trans (absNorm_of_mem_idealOver p hq hPq)
    have hpos := cycloInertia_pos_of_mem p hq hPq
    refine le_trans (Finset.card_le_card (t := idealOver K q) ?_) ?_
    · intro Q hQ
      obtain ⟨hmQ, hpQ⟩ := Finset.mem_filter.mp hQ
      exact mem_idealOver_of_prime_pow hq hpQ hpos (dvd_refl Q)
        ((mem_idealLayer.mp hmQ).2.trans he)
    · refine (Nat.le_mul_of_pos_right _ hpos).trans ?_
      rw [card_idealOver_mul_inertia K p hq]
      have := hp.out.two_le
      split <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

end CMGold
end
end

section
-- Bundled module HeckeDefs
/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The coefficient sums now run over ideals of an arbitrary number field. -/
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def idealOne (K : Type) [Field K] [NumberField K] : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' I J := by
    by_cases hI : I = 0
    · simp [hI]
    by_cases hJ : J = 0
    · simp [hJ]
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, one_mul]

lemma idealOne_apply {I : Ideal (𝓞 K)} (hI : I ≠ 0) : idealOne K I = 1 :=
  ite_eq_right hI

lemma norm_idealOne_le_one (I : Ideal (𝓞 K)) : ‖idealOne K I‖ ≤ 1 := by
  by_cases hI : I = 0
  · rw [hI, map_zero, norm_zero]; exact zero_le_one
  · rw [idealOne_apply hI, norm_one]

def qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ idealLayer K n, ξ I

def qPrimeCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ idealLayer K n, (vm I : ℂ) * ξ I

def qLogCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else qPrimeCoeff ξ n / (Real.log (n : ℝ) : ℂ)

def qDirSum (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ :=
  ∑ I ∈ idealBall K N, ξ I

def qTail (ξ : Ideal (𝓞 K) →*₀ ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

def qLFunction (ξ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : ℂ :=
  s * qTail ξ 1 s

def DirBound (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ‖∑ I ∈ idealBall K N, ξ I‖ ≤ D * (N : ℝ) ^ (1-δ)

end CMGold
end
end

section
-- Bundled module QCharBasic
/- Adapted from zc635, QGold5Characters (Apache-2.0). Generalized to rings of integers. -/
open NumberField
open scoped BigOperators Classical
open Complex Real Finset
noncomputable section
namespace CMGold

variable {K : Type} [Field K]

/-- The quotient ring `𝓞 K / (d)`. -/
abbrev QMod (d : 𝓞 K) := (𝓞 K) ⧸ spanI d

/-- Canonical ring homomorphism `𝓞 K →+* QMod d`. -/
def qModMk (d : 𝓞 K) : 𝓞 K →+* QMod d :=
  Ideal.Quotient.mk (spanI d)

lemma qModMk_surjective (d : 𝓞 K) : Function.Surjective (qModMk d) :=
  Ideal.Quotient.mk_surjective

lemma qModMk_eq_iff {d x y : 𝓞 K} : qModMk d x = qModMk d y ↔ d ∣ x - y := by
  rw [qModMk, Ideal.Quotient.eq, spanI, Ideal.mem_span_singleton]

lemma qModMk_eq_zero_iff {d x : 𝓞 K} : qModMk d x = 0 ↔ d ∣ x := by
  have h := qModMk_eq_iff (d := d) (x := x) (y := 0)
  simpa using h

lemma isUnit_qModMk_iff {d a : 𝓞 K} : IsUnit (qModMk d a) ↔ IsCoprime a d := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := qModMk_surjective d (u⁻¹ : (QMod d)ˣ).val
    have hmul : qModMk d (a * b) = qModMk d 1 := by
      rw [map_mul, map_one, hb, ← hu]
      exact u.mul_inv
    rw [qModMk_eq_iff] at hmul
    rcases hmul with ⟨k, hk⟩
    refine ⟨b, -k, ?_⟩
    calc b * a + -k * d = a * b - d * k := by ring
      _ = 1 := by rw [← hk]; ring
  · rintro ⟨b, c, hbc⟩
    refine isUnit_iff_exists_inv.mpr ⟨qModMk d b, ?_⟩
    rw [← map_mul, ← map_one (qModMk d), qModMk_eq_iff]
    refine ⟨-c, ?_⟩
    calc a * b - 1 = -(c * d) := by linear_combination hbc
      _ = d * (-c) := by ring

lemma qMod_subsingleton_of_isUnit {d : 𝓞 K} (hd : IsUnit d) : Subsingleton (QMod d) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := qModMk_surjective d x
  obtain ⟨b, rfl⟩ := qModMk_surjective d y
  rw [qModMk_eq_iff]
  exact hd.dvd

section
variable [NumberField K]

/-- The index of a principal ideal equals the absolute norm of its generator. -/
lemma natCard_qMod (d : 𝓞 K) : Nat.card (QMod d) = nrm d := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, absNorm_spanI]

lemma finite_qMod {d : 𝓞 K} (hd : d ≠ 0) : Finite (QMod d) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_qMod]; exact mt nrm_eq_zero.mp hd)

/-- Fintype instance on `QMod d` for nonzero `d`. -/
abbrev fintypeQMod {d : 𝓞 K} (hd : d ≠ 0) : Fintype (QMod d) :=
  @Fintype.ofFinite _ (finite_qMod hd)

/-- Cardinality of the residue ring. -/
lemma card_qMod {d : 𝓞 K} (_hd : d ≠ 0) [Fintype (QMod d)] :
    Fintype.card (QMod d) = nrm d :=
  Nat.card_eq_fintype_card.symm.trans (natCard_qMod d)

/-- Euler totient in `𝓞 K`: cardinality of `(QMod d)ˣ` for nonzero `d`, and `0` for `d = 0`. -/
def qTotient (d : 𝓞 K) : ℕ :=
  if hd : d = 0 then 0 else @Fintype.card (QMod d)ˣ (@Fintype.ofFinite _ (by
    have : Finite (QMod d) := finite_qMod hd
    exact Finite.of_injective Units.val Units.val_injective))

lemma card_qMod_units_eq_qTotient {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QMod d)ˣ] :
    Fintype.card (QMod d)ˣ = qTotient d := by
  simp only [qTotient, dite_eq_right hd]
  convert Fintype.card_congr (Equiv.refl (QMod d)ˣ)

lemma qTotient_pos {d : 𝓞 K} (hd : d ≠ 0) : 0 < qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd]
  exact Fintype.card_pos_iff.mpr ⟨1⟩

lemma qTotient_le_nrm {d : 𝓞 K} (hd : d ≠ 0) : qTotient d ≤ nrm d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd, ← card_qMod hd]
  exact Fintype.card_le_of_injective Units.val Units.val_injective

end

/- Reduction maps -/

/-- Canonical ring map `QMod d2 →+* QMod d1` whenever `d1 ∣ d2`. -/
def qModMap {d1 d2 : 𝓞 K} (h : d1 ∣ d2) : QMod d2 →+* QMod d1 :=
  Ideal.Quotient.lift (spanI d2) (qModMk d1) (by
    intro x hx
    rw [spanI, Ideal.mem_span_singleton] at hx
    exact qModMk_eq_zero_iff.mpr (dvd_trans h hx))

lemma qModMap_mk {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (a : 𝓞 K) :
    qModMap h (qModMk d2 a) = qModMk d1 a := rfl

lemma qModMap_surjective {d1 d2 : 𝓞 K} (h : d1 ∣ d2) :
    Function.Surjective (qModMap h) := by
  intro y
  obtain ⟨a, rfl⟩ := qModMk_surjective d1 y
  exact ⟨qModMk d2 a, rfl⟩

/- Multiplicative characters and orthogonality -/

/-- Multiplicative characters on `𝓞 K / (d)`. -/
abbrev QChar (d : 𝓞 K) := MulChar (QMod d) ℂ

/-- Evaluation of a character on `𝓞 K`. -/
def qCharEval {d : 𝓞 K} (χ : QChar d) (z : 𝓞 K) : ℂ :=
  χ (qModMk d z)

lemma qCharEval_mul {d : 𝓞 K} (χ : QChar d) (x y : 𝓞 K) :
    qCharEval χ (x * y) = qCharEval χ x * qCharEval χ y := by
  simp [qCharEval, map_mul]

lemma qCharEval_one {d : 𝓞 K} (χ : QChar d) : qCharEval χ 1 = 1 := by
  simp [qCharEval]

lemma qCharEval_eq_zero_of_not_isCoprime {d : 𝓞 K} (χ : QChar d) {z : 𝓞 K}
    (h : ¬ IsCoprime z d) : qCharEval χ z = 0 :=
  MulChar.map_nonunit χ (fun hu => h (isUnit_qModMk_iff.mp hu))

lemma qCharEval_ne_zero_iff {d : 𝓞 K} (χ : QChar d) (z : 𝓞 K) :
    qCharEval χ z ≠ 0 ↔ IsCoprime z d := by
  rw [qCharEval, MulChar.apply_ne_zero_iff, isUnit_qModMk_iff]

lemma qCharEval_one_apply {d : 𝓞 K} (z : 𝓞 K) :
    qCharEval (1 : QChar d) z = if IsCoprime z d then 1 else 0 := by
  by_cases hc : IsCoprime z d
  · rw [ite_eq_left hc]; exact MulChar.one_apply (isUnit_qModMk_iff.mpr hc)
  · rw [ite_eq_right hc]; exact qCharEval_eq_zero_of_not_isCoprime 1 hc

section
variable [NumberField K]

lemma norm_qChar_apply {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ = if IsUnit x then 1 else 0 := by
  have : Finite (QMod d) := finite_qMod hd
  by_cases hu : IsUnit x
  · simp only [hu, ↓reduceIte]
    rcases hu with ⟨u, rfl⟩
    have hpow : χ (u : QMod d) ^ orderOf u = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : QMod d)‖ ^ orderOf u = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hne0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖χ (u : QMod d)‖ ^ orderOf u < 1 ^ orderOf u :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hne0
      simp at hlt1; linarith
    · have hgt1 : 1 ^ orderOf u < ‖χ (u : QMod d)‖ ^ orderOf u :=
        pow_lt_pow_left₀ hgt (by norm_num) hne0
      simp at hgt1; linarith
  · simp [hu, MulChar.map_nonunit χ hu]

lemma norm_qChar_le_one {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ ≤ 1 := by
  rw [norm_qChar_apply hd χ x]; split_ifs <;> norm_num

lemma norm_qCharEval_le_one {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (z : 𝓞 K) :
    ‖qCharEval χ z‖ ≤ 1 :=
  norm_qChar_le_one hd χ (qModMk d z)

lemma norm_qCharEval_eq_one_of_isCoprime {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d)
    {z : 𝓞 K} (hc : IsCoprime z d) : ‖qCharEval χ z‖ = 1 := by
  rw [qCharEval, norm_qChar_apply hd, ite_eq_left (isUnit_qModMk_iff.mpr hc)]

omit [NumberField K] in
lemma qIsCoprime_unit (d : 𝓞 K) (u : (𝓞 K)ˣ) : IsCoprime (u : 𝓞 K) d :=
  isUnit_qModMk_iff.mp (u.isUnit.map (qModMk d : 𝓞 K →* QMod d))

lemma norm_qCharEval_unit {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (u : (𝓞 K)ˣ) :
    ‖qCharEval χ (u : 𝓞 K)‖ = 1 :=
  norm_qCharEval_eq_one_of_isCoprime hd χ (qIsCoprime_unit d u)

lemma star_qChar_apply {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hu : IsUnit x
  · have hn : ‖χ x‖ = 1 := by rw [norm_qChar_apply hd χ x]; simp [hu]
    have hmul : starRingEnd ℂ (χ x) * χ x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    have hinv : χ⁻¹ x * χ x = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hne : χ x ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit χ⁻¹ hu, map_zero]

/-- Fintype instance on `QChar d` for nonzero `d`. -/
abbrev fintypeQChar {d : 𝓞 K} (hd : d ≠ 0) : Fintype (QChar d) := by
  haveI : Finite (QMod d) := finite_qMod hd
  exact Fintype.ofFinite _

lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

lemma card_qChar_eq_qTotient {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)] :
    Fintype.card (QChar d) = qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := hasEnoughRootsOfUnity_complex _
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, card_qMod_units_eq_qTotient hd]

omit [NumberField K] in
lemma sum_qChar_apply_eq_zero_of_ne_one {d : 𝓞 K} [Fintype (QMod d)]
    {χ : QChar d} (hχ : χ ≠ 1) : ∑ x : QMod d, χ x = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_qChar_apply {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)] (a : QMod d) :
    ∑ χ : QChar d, χ a = if a = 1 then (qTotient d : ℂ) else 0 := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := hasEnoughRootsOfUnity_complex _
  by_cases ha : a = 1
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte,
      card_qChar_eq_qTotient hd]
  · simp only [ha, ↓reduceIte]
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (QMod d) ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

/-- Second orthogonality relation for characters mod `d`. -/
lemma sum_qChar_eval_orthog {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)]
    {b : 𝓞 K} (hb : IsCoprime b d) (x : 𝓞 K) :
    ∑ χ : QChar d, starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      if qModMk d x = qModMk d b then (qTotient d : ℂ) else 0 := by
  have hbu : IsUnit (qModMk d b) := isUnit_qModMk_iff.mpr hb
  rcases hbu with ⟨u, hu⟩
  have hrew : ∀ χ : QChar d,
      starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      χ (((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x) := by
    intro χ
    unfold qCharEval
    rw [star_qChar_apply hd χ _, map_mul, ← hu]
    congr 1
    have hmul : χ (u : QMod d) * χ ((u⁻¹ : (QMod d)ˣ) : QMod d) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hinv : χ (u : QMod d) * χ⁻¹ (u : QMod d) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (hinv.trans hmul.symm)
  simp_rw [hrew, sum_qChar_apply hd]
  have hiff : ((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x = 1 ↔ qModMk d x = qModMk d b := by
    rw [← hu]
    constructor
    · intro h
      have := congrArg (fun t => (u : QMod d) * t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at this
      exact this
    · intro h; rw [h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [hiff]

/-- Orthogonality against a unit, including at a nonunit argument. -/
lemma sum_qChar_unit_orthog {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)]
    (u : (QMod d)ˣ) (a : QMod d) :
    ∑ χ : QChar d, starRingEnd ℂ (χ (u : QMod d)) * χ a =
      if a = (u : QMod d) then (qTotient d : ℂ) else 0 := by
  obtain ⟨b, hb⟩ := qModMk_surjective d (u : QMod d)
  obtain ⟨x, rfl⟩ := qModMk_surjective d a
  have hc : IsCoprime b d := isUnit_qModMk_iff.mp (hb.symm ▸ u.isUnit)
  simpa only [qCharEval, hb] using sum_qChar_eval_orthog hd hc x

end

/- Level change -/

/-- Lift a character mod `d1` to a character mod `d2` when `d1 ∣ d2`. -/
def qChangeLevel {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ : QChar d1) : QChar d2 :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (qModMap h : QMod d2 →* QMod d1)))

lemma qChangeLevel_apply_of_isUnit {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ : QChar d1)
    {x : QMod d2} (hx : IsUnit x) :
    qChangeLevel h χ x = χ (qModMap h x) := by
  rcases hx with ⟨u, rfl⟩
  unfold qChangeLevel
  rw [MulChar.ofUnitHom_coe]
  simp

lemma qChangeLevel_eval_of_isCoprime {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ : QChar d1)
    {a : 𝓞 K} (ha : IsCoprime a d2) :
    qCharEval (qChangeLevel h χ) a = qCharEval χ a := by
  unfold qCharEval
  rw [qChangeLevel_apply_of_isUnit h χ (isUnit_qModMk_iff.mpr ha), qModMap_mk]

lemma qChangeLevel_one {d1 d2 : 𝓞 K} (h : d1 ∣ d2) :
    qChangeLevel h (1 : QChar d1) = (1 : QChar d2) := by
  ext u
  have hx1 : IsUnit (qModMap h (u : QMod d2)) := u.isUnit.map (qModMap h : QMod d2 →* QMod d1)
  rw [qChangeLevel_apply_of_isUnit h 1 u.isUnit, MulChar.one_apply hx1, MulChar.one_apply u.isUnit]

lemma qChangeLevel_mul {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ1 χ2 : QChar d1) :
    qChangeLevel h (χ1 * χ2) = qChangeLevel h χ1 * qChangeLevel h χ2 := by
  ext u
  rw [MulChar.mul_apply, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    qChangeLevel_apply_of_isUnit h _ u.isUnit, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    MulChar.mul_apply]

lemma qChangeLevel_self {d : 𝓞 K} (χ : QChar d) :
    qChangeLevel (dvd_refl d) χ = χ := by
  ext u
  rw [qChangeLevel_apply_of_isUnit (dvd_refl d) χ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d (u : QMod d)
  rw [← ha, qModMap_mk]

lemma qChangeLevel_trans {d1 d2 d3 : 𝓞 K} (h12 : d1 ∣ d2) (h23 : d2 ∣ d3) (χ : QChar d1) :
    qChangeLevel h23 (qChangeLevel h12 χ) = qChangeLevel (dvd_trans h12 h23) χ := by
  ext u
  have hx2 : IsUnit (qModMap h23 (u : QMod d3)) := u.isUnit.map (qModMap h23 : QMod d3 →* QMod d2)
  rw [qChangeLevel_apply_of_isUnit h23 _ u.isUnit,
    qChangeLevel_apply_of_isUnit h12 _ hx2,
    qChangeLevel_apply_of_isUnit (dvd_trans h12 h23) _ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d3 (u : QMod d3)
  rw [← ha, qModMap_mk, qModMap_mk, qModMap_mk]


end CMGold
end
end

section
-- Bundled module SWDefs
/- Uniform bounds for the finite real characters and the remaining infinite modes. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

def RayBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (M : ℕ) : Prop :=
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d, χ ≠ 1 → χ ^ 2 = 1 →
    ∀ ξ : Ideal (𝓞 K) →*₀ ℂ,
      (∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z) →
      DirBound ξ δ (C * (nrm d : ℝ) ^ M)

def ModeSquare {K : Type} [Field K] [NumberField K]
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  (∃ ξ₂ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ₂ I‖ ≤ 1) ∧
    (∀ I, ξ₂ I = ξ I ^ 2) ∧ DirBound ξ₂ δ D) ∨
  (∃ d : 𝓞 K, d ≠ 0 ∧ (nrm d : ℝ) ≤ D ∧
    ∃ χ : QChar d, χ ≠ 1 ∧ χ ^ 2 = 1 ∧
      ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)

def SWEstimate (K : Type) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ D : ℝ, 1 ≤ D → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ,
        (∀ I, ‖ξ I‖ ≤ 1) → DirBound ξ δ D → ModeSquare ξ δ D →
          ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * D * X / (Real.log X) ^ B

def SWPrincipalEstimate (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ d : 𝓞 K, d ≠ 0 → ∀ ξ : Ideal (𝓞 K) → ℂ,
        (∀ I, I ≠ 0 → ξ I = if IsCoprime I (spanI d) then 1 else 0) →
          ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - (X : ℂ)‖ ≤
            C * nrm d * X / (Real.log X) ^ B

end CMGold
end
end

section
-- Bundled module Arithmetic
open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {I J D P : Ideal (𝓞 K)}

theorem absNorm_pos (hI : I ≠ 0) : 0 < Ideal.absNorm I :=
  Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

theorem absNorm_le_of_dvd (hI : I ≠ 0) (hd : D ∣ I) :
    Ideal.absNorm D ≤ Ideal.absNorm I :=
  Nat.le_of_dvd (absNorm_pos hI) (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd))

theorem two_le_absNorm_of_prime (hp : Prime P) : 2 ≤ Ideal.absNorm P := by
  have hn := absNorm_pos hp.ne_zero
  have hne : Ideal.absNorm P ≠ 1 :=
    fun h => hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  omega

theorem sum_idealBall_eq_sum_norm {M : Type*} [AddCommMonoid M] (X : ℕ)
    (f : Ideal (𝓞 K) → M) :
    (∑ I ∈ idealBall K X, f I) = ∑ n ∈ Finset.Icc 1 X, ∑ I ∈ idealLayer K n, f I := by
  have hmap : Set.MapsTo (fun I : Ideal (𝓞 K) => Ideal.absNorm I) ↑(idealBall K X) ↑(Finset.Icc 1 X) := by
    intro I hI
    obtain ⟨hn,hl⟩ := mem_idealBall.mp hI
    exact Finset.mem_Icc.mpr ⟨absNorm_pos hn,hl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]
  refine sum_congr rfl fun n hn => ?_
  congr 1
  ext I
  simp only [mem_filter, mem_idealBall, mem_idealLayer]
  exact ⟨fun ⟨⟨h,_⟩,he⟩ => ⟨h,he⟩,
    fun ⟨h,he⟩ => ⟨⟨h,he ▸ (Finset.mem_Icc.mp hn).2⟩,he⟩⟩

def idealDivisors (I : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (idealBall K (Ideal.absNorm I)).filter (· ∣ I)

theorem mem_idealDivisors (hI : I ≠ 0) : D ∈ idealDivisors I ↔ D ∣ I := by
  rw [idealDivisors,mem_filter,mem_idealBall]
  exact ⟨And.right, fun h => ⟨⟨ne_zero_of_dvd_ne_zero hI h,absNorm_le_of_dvd hI h⟩,h⟩⟩

theorem idealDivisors_zero : idealDivisors (0 : Ideal (𝓞 K)) = ∅ := by
  ext D
  simp only [idealDivisors, mem_filter, mem_idealBall, notMem_empty, iff_false]
  rintro ⟨⟨hne,hle⟩,_⟩
  have h0 : Ideal.absNorm (0 : Ideal (𝓞 K)) = 0 := Ideal.absNorm_eq_zero_iff.mpr rfl
  rw [h0] at hle
  exact (absNorm_pos hne).not_ge hle

theorem idealDivisors_one : idealDivisors (1 : Ideal (𝓞 K)) = {1} := by
  ext D
  rw [mem_idealDivisors one_ne_zero,mem_singleton]
  exact ⟨fun h => (isUnit_of_dvd_one h).eq_one, fun h => h ▸ dvd_refl _⟩

def idealDiv (I D : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  if h : D ∣ I then Classical.choose h else 0

omit [NumberField K] in
theorem mul_idealDiv (h : D ∣ I) : D * idealDiv I D = I := by
  rw [idealDiv,dite_eq_left h]
  exact (Classical.choose_spec h).symm

theorem idealDiv_mul_right (h : D ≠ 0) : idealDiv (D * J) D = J :=
  mul_left_cancel₀ h (mul_idealDiv (dvd_mul_right _ _))

theorem idealDiv_mul_left (h : D ≠ 0) : idealDiv (J * D) D = J := by
  rw [mul_comm J D,idealDiv_mul_right h]

omit [NumberField K] in
theorem idealDiv_ne_zero (hI : I ≠ 0) (h : D ∣ I) : idealDiv I D ≠ 0 :=
  fun h0 => hI (by rw [← mul_idealDiv h,h0,mul_zero])

omit [NumberField K] in
theorem idealDiv_dvd (h : D ∣ I) : idealDiv I D ∣ I :=
  ⟨D, by rw [mul_comm, mul_idealDiv h]⟩

theorem idealDiv_idealDiv (hI : I ≠ 0) (h : D ∣ I) : idealDiv I (idealDiv I D) = D :=
  mul_left_cancel₀ (idealDiv_ne_zero hI h) (by
    rw [mul_idealDiv (idealDiv_dvd h), mul_comm, mul_idealDiv h])

theorem vm_zero : vm (0 : Ideal (𝓞 K)) = 0 := by
  rw [vm,dite_eq_right not_isPrimePow_zero]

theorem vm_one : vm (1 : Ideal (𝓞 K)) = 0 := by
  rw [vm,dite_eq_right not_isPrimePow_one]

theorem vm_nonneg (I : Ideal (𝓞 K)) : 0 ≤ vm I := by
  unfold vm
  split
  · rename_i h
    obtain ⟨k,hp,_,_⟩ := Classical.choose_spec h
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm (Classical.choose h) from
      absNorm_pos hp.ne_zero))
  · exact le_rfl

theorem vm_prime_pow (hp : Prime P) {k : ℕ} (hk : 0 < k) :
    vm (P ^ k) = Real.log (Ideal.absNorm P : ℝ) := by
  have h : IsPrimePow (P^k) := ⟨P,k,hp,hk,rfl⟩
  rw [vm,dite_eq_left h]
  obtain ⟨j,hq,hj,he⟩ := Classical.choose_spec h
  have hd : Classical.choose h ∣ P := hq.dvd_of_dvd_pow
    (he ▸ dvd_pow_self _ hj.ne')
  have ha := (hq.dvd_prime_iff_associated hp).mp hd
  rw [dvd_antisymm ha.dvd ha.symm.dvd]

theorem vm_prime (hp : Prime P) : vm P = Real.log (Ideal.absNorm P : ℝ) := by
  simpa only [pow_one] using vm_prime_pow hp Nat.one_pos

theorem vm_le_log_absNorm (I : Ideal (𝓞 K)) : vm I ≤ Real.log (Ideal.absNorm I : ℝ) := by
  by_cases hi : I = 0
  · subst I
    rw [vm_zero, show Ideal.absNorm (0 : Ideal (𝓞 K)) = 0 by exact Ideal.absNorm_eq_zero_iff.mpr rfl]
    simp
  by_cases h : IsPrimePow I
  · obtain ⟨P,k,hp,hk,rfl⟩ := h
    rw [vm_prime_pow hp hk]
    exact Real.log_le_log (by exact_mod_cast absNorm_pos hp.ne_zero)
      (by exact_mod_cast absNorm_le_of_dvd hi (dvd_pow_self P hk.ne'))
  · rw [vm,dite_eq_right h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm I from absNorm_pos hi))

def idealMu (I : Ideal (𝓞 K)) : ℤ :=
  if I = 0 then 0 else if Squarefree I then
    (-1:ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors I).card else 0

theorem idealMu_zero : idealMu (0 : Ideal (𝓞 K)) = 0 := by simp [idealMu]

theorem idealMu_one : idealMu (1 : Ideal (𝓞 K)) = 1 := by
  rw [idealMu,ite_eq_right one_ne_zero,ite_eq_left squarefree_one,
    UniqueFactorizationMonoid.normalizedFactors_one,Multiset.card_zero,pow_zero]

theorem idealMu_abs_le_one (I : Ideal (𝓞 K)) : |idealMu I| ≤ 1 := by
  unfold idealMu
  split_ifs <;> simp [abs_pow]

theorem idealMu_prime (hp : Prime P) : idealMu P = -1 := by
  rw [idealMu,ite_eq_right hp.ne_zero,ite_eq_left hp.squarefree,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible,
    Multiset.card_singleton,pow_one]

theorem sum_idealDivisors_prime_pow {M : Type*} [AddCommMonoid M] (hp : Prime P)
    (k : ℕ) (f : Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors (P ^ k), f D) = ∑ i ∈ range (k+1), f (P ^ i) := by
  symm
  refine sum_bij (fun i _ => P^i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact (mem_idealDivisors (pow_ne_zero k hp.ne_zero)).mpr
      (pow_dvd_pow P (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  · intro i _ j _ hij
    have he := congrArg Ideal.absNorm hij
    rw [map_pow,map_pow] at he
    exact Nat.pow_right_injective (two_le_absNorm_of_prime hp) he
  · intro D hd
    obtain ⟨i,hi,ha⟩ := (dvd_prime_pow hp k).mp
      ((mem_idealDivisors (pow_ne_zero k hp.ne_zero)).mp hd)
    exact ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr hi),dvd_antisymm ha.symm.dvd ha.dvd⟩

theorem sum_idealDivisors_mul {M : Type*} [AddCommMonoid M] (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : IsRelPrime I J) (f : Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors (I * J), f D) =
      ∑ A ∈ idealDivisors I, ∑ B ∈ idealDivisors J, f (A * B) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun t _ => t.1 * t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact (mem_idealDivisors (mul_ne_zero hI hJ)).mpr
      (mul_dvd_mul ((mem_idealDivisors hI).mp ha) ((mem_idealDivisors hJ).mp hb))
  · rintro ⟨A,B⟩ ht ⟨C,D⟩ hu he
    simp only [mem_product, mem_idealDivisors hI, mem_idealDivisors hJ] at ht hu
    change A * B = C * D at he
    have hac : A = C := by
      apply dvd_antisymm
      · exact ((h.of_dvd_left ht.1).of_dvd_right hu.2).dvd_of_dvd_mul_right
          (show A ∣ C * D by rw [← he]; exact dvd_mul_right _ _)
      · exact ((h.of_dvd_left hu.1).of_dvd_right ht.2).dvd_of_dvd_mul_right
          (show C ∣ A * B by rw [he]; exact dvd_mul_right _ _)
    subst C
    exact Prod.ext rfl (mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hI ht.1) he)
  · intro D hd
    obtain ⟨A,B,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul
      ((mem_idealDivisors (mul_ne_zero hI hJ)).mp hd)
    exact ⟨(A,B),mem_product.mpr ⟨(mem_idealDivisors hI).mpr ha,
      (mem_idealDivisors hJ).mpr hb⟩,he.symm⟩

theorem idealMu_mul (hI : I ≠ 0) (hJ : J ≠ 0) (h : IsRelPrime I J) :
    idealMu (I * J) = idealMu I * idealMu J := by
  simp only [idealMu,ite_eq_right hI,ite_eq_right hJ,ite_eq_right (mul_ne_zero hI hJ),
    squarefree_mul_iff, h, true_and, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.card_add,pow_add]
  by_cases hi : Squarefree I <;> by_cases hj : Squarefree J <;> simp [hi,hj]

theorem idealMu_prime_pow (hp : Prime P) (k : ℕ) : idealMu (P^(k+2)) = 0 := by
  have h : ¬ Squarefree (P^(k+2)) := by
    intro hs
    exact hp.not_isUnit (hs P (by rw [← sq]; exact pow_dvd_pow _ (by omega)))
  rw [idealMu,ite_eq_right (pow_ne_zero _ hp.ne_zero),ite_eq_right h]

theorem sum_idealDivisors_idealMu (hI : I ≠ 0) :
    (∑ D ∈ idealDivisors I, idealMu D) = if I = 1 then 1 else 0 := by
  revert hI
  induction I using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact fun h => False.elim (h rfl)
  | h1 hu =>
    rw [hu.eq_one,idealDivisors_one,sum_singleton,idealMu_one,ite_eq_left rfl]
    exact fun _ => rfl
  | @hpr P k hp =>
    intro _
    cases k with
    | zero => rw [pow_zero,idealDivisors_one,sum_singleton,idealMu_one,ite_eq_left rfl]
    | succ k =>
      have hne : P^(k+1) ≠ 1 := fun he => hp.not_dvd_one
        (he ▸ dvd_pow_self P (Nat.succ_ne_zero k))
      rw [ite_eq_right hne,sum_idealDivisors_prime_pow hp, sum_range_succ',sum_range_succ']
      simp only [idealMu_prime_pow hp, sum_const_zero,pow_zero,idealMu_one]
      norm_num [idealMu_prime hp]
  | @hcp A B h ha hb =>
    intro hn
    obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hn
    rw [sum_idealDivisors_mul hA hB h]
    calc
      _ = (∑ D ∈ idealDivisors A, idealMu D) * ∑ E ∈ idealDivisors B, idealMu E := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun D hD => sum_congr rfl fun E hE => ?_
        rw [mem_idealDivisors hA] at hD
        rw [mem_idealDivisors hB] at hE
        exact idealMu_mul (ne_zero_of_dvd_ne_zero hA hD) (ne_zero_of_dvd_ne_zero hB hE)
          ((h.of_dvd_left hD).of_dvd_right hE)
      _ = _ := by
        rw [ha hA,hb hB]
        have he : A * B = 1 ↔ A = 1 ∧ B = 1 := by
          exact ⟨fun e => ⟨(IsUnit.of_mul_eq_one _ e).eq_one,
            (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans e)).eq_one⟩,
            fun ⟨e,f⟩ => by rw [e,f,one_mul]⟩
        simp only [he]
        by_cases e : A = 1 <;> by_cases f : B = 1 <;> simp [-Ideal.one_eq_top, e,f]

theorem sum_idealDivisors_vm (hI : I ≠ 0) :
    (∑ D ∈ idealDivisors I, vm D) = Real.log (Ideal.absNorm I : ℝ) := by
  revert hI
  induction I using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact fun h => False.elim (h rfl)
  | h1 hu =>
    intro _
    rw [hu.eq_one,idealDivisors_one,sum_singleton,vm_one,map_one,Nat.cast_one,Real.log_one]
  | @hpr P k hp =>
    intro _
    rw [sum_idealDivisors_prime_pow hp, sum_range_succ', pow_zero, vm_one, add_zero,
      map_pow, Nat.cast_pow, Real.log_pow]
    simp_rw [vm_prime_pow hp (Nat.succ_pos _)]
    rw [sum_const,card_range,nsmul_eq_mul]
  | @hcp A B h ha hb =>
    intro hn
    obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hn
    have hsub : idealDivisors A ∪ idealDivisors B ⊆ idealDivisors (A*B) := by
      intro D hd
      rw [mem_idealDivisors hn]
      rw [mem_union,mem_idealDivisors hA,mem_idealDivisors hB] at hd
      exact hd.elim (fun ha => ha.trans (dvd_mul_right _ _)) (fun hb => hb.trans (dvd_mul_left _ _))
    have hsum := sum_subset (f:=vm) hsub (by
      intro D hd hnD
      rw [mem_idealDivisors hn] at hd
      rw [mem_union,mem_idealDivisors hA,mem_idealDivisors hB] at hnD
      by_cases hpp : IsPrimePow D
      · obtain ⟨P,k,hp,hk,rfl⟩ := hpp
        by_cases hdA : P ∣ A
        · exact False.elim (hnD (.inl (hp.pow_dvd_of_dvd_mul_right k
            (fun hB => hp.not_isUnit (h hdA hB)) hd)))
        · exact False.elim (hnD (.inr (hp.pow_dvd_of_dvd_mul_left k hdA hd)))
      · rw [vm, dite_eq_right hpp])
    have hi : ∑ D ∈ idealDivisors A ∩ idealDivisors B, vm D = 0 := by
      refine sum_eq_zero fun D hD => ?_
      rw [mem_inter,mem_idealDivisors hA,mem_idealDivisors hB] at hD
      rw [(h hD.1 hD.2).eq_one,vm_one]
    have hboth := sum_union_inter (s₁:=idealDivisors A) (s₂:=idealDivisors B) (f:=vm)
    rw [hi, add_zero, ha hA,hb hB] at hboth
    rw [← hsum,hboth,map_mul,Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (absNorm_pos hA).ne') (by exact_mod_cast (absNorm_pos hB).ne')]

end CMGold
end
end

section
-- Bundled module CycloCounts
/-! Absolute convergence of the series counting nonzero ideals by norm. -/
open NumberField Filter Topology Finset
open scoped Classical
noncomputable section
namespace CMGold

variable (K : Type) [Field K] [NumberField K]

def qRepCount (n : ℕ) : ℕ := (idealLayer K n).card

lemma idealLayer_zero : idealLayer K 0 = ∅ := by
  ext I
  simp only [mem_idealLayer, notMem_empty, iff_false]
  exact fun h => h.1 (Ideal.absNorm_eq_zero_iff.mp h.2)

lemma idealLayer_one : idealLayer K 1 = {1} := by
  ext I
  rw [mem_idealLayer, Ideal.absNorm_eq_one_iff, ← Ideal.one_eq_top, mem_singleton]
  exact ⟨And.right, fun h => ⟨h ▸ one_ne_zero, h⟩⟩

lemma qRepCount_one : qRepCount K 1 = 1 := by simp [qRepCount, idealLayer_one]

lemma qRepCount_eq_natCard {n : ℕ} (hn : n ≠ 0) :
    qRepCount K n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  change (idealLayer K n).card = Nat.card ↥{I : Ideal (𝓞 K) | Ideal.absNorm I = n}
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext I
  rw [Finset.mem_coe, mem_idealLayer, Set.mem_ofPred_eq]
  exact ⟨And.right, fun h => ⟨fun h0 => hn (h.symm.trans
    (Ideal.absNorm_eq_zero_iff.mpr h0)), h⟩⟩

lemma LSeries_qRepCount_eq_dedekindZeta (s : ℂ) :
    LSeries (fun n => (qRepCount K n : ℂ)) s = dedekindZeta K s :=
  LSeries_congr (fun {_} hn => congrArg Nat.cast (qRepCount_eq_natCard K hn)) s

lemma card_idealBall_eq_sum_qRepCount (n : ℕ) :
    (idealBall K n).card = ∑ k ∈ Icc 1 n, qRepCount K k := by
  simpa [qRepCount] using sum_idealBall_eq_sum_norm n (fun _ : Ideal (𝓞 K) => (1 : ℕ))

lemma tendsto_card_idealBall_div :
    Tendsto (fun n : ℕ => ((idealBall K n).card : ℝ) / n) atTop (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le]
  congr 2
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one]
  change Nat.card ↥{I : Ideal (𝓞 K) | Ideal.absNorm I ≤ n} = (idealBall K n).card + 1
  have hz : (0 : Ideal (𝓞 K)) ∉ idealBall K n := by simp [mem_idealBall]
  rw [Nat.card_coe_set_eq, ← Finset.card_insert_of_notMem hz, ← Set.ncard_coe_finset]
  congr 1
  ext I
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, mem_idealBall]
  by_cases h : I = 0
  · subst I
    simp
  · exact ⟨fun hl => .inr ⟨h,hl⟩, fun hh => (hh.resolve_left h).2⟩

lemma LSeriesSummable_qRepCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (qRepCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO ?_ zero_le_one hs
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (a := dedekindZeta_residue K) ?_
  simpa [card_idealBall_eq_sum_qRepCount, Complex.norm_natCast] using tendsto_card_idealBall_div K

end CMGold
end
end

section
-- Bundled module IdealConvolution
open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {I D E : Ideal (𝓞 K)} {M : Type*} [AddCommMonoid M]

theorem sum_idealLayer_divisors (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) (n : ℕ) :
    (∑ q ∈ n.divisorsAntidiagonal, ∑ e ∈ idealLayer K q.1 ×ˢ idealLayer K q.2, F e.1 e.2) =
    ∑ I ∈ idealLayer K n, ∑ D ∈ idealDivisors I, F D (idealDiv I D) := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2.1 * p.2.2,p.2.1⟩)
    (fun p _ => ⟨(Ideal.absNorm p.2, Ideal.absNorm (idealDiv p.1 p.2)), p.2, idealDiv p.1 p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨u,v⟩,D,E⟩ h
    simp only [mem_sigma,Nat.mem_divisorsAntidiagonal,mem_product,mem_idealLayer] at h
    obtain ⟨⟨huv,_⟩,⟨hd,hdm⟩,he,hem⟩ := h
    have hn := mul_ne_zero hd he
    exact mem_sigma.mpr ⟨mem_idealLayer.mpr ⟨hn,by rw [map_mul,hdm,hem,huv]⟩,
      (mem_idealDivisors hn).mpr (dvd_mul_right _ _)⟩
  · rintro ⟨I,D⟩ h
    obtain ⟨⟨hi,rfl⟩,hd⟩ := (show (I ≠ 0 ∧ Ideal.absNorm I = n) ∧ D ∈ idealDivisors I by
      simpa only [mem_sigma,mem_idealLayer] using h)
    rw [mem_idealDivisors hi] at hd
    exact mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨by rw [← map_mul,mul_idealDiv hd],(absNorm_pos hi).ne'⟩,
      mem_product.mpr ⟨mem_idealLayer.mpr ⟨ne_zero_of_dvd_ne_zero hi hd,rfl⟩,
        mem_idealLayer.mpr ⟨idealDiv_ne_zero hi hd,rfl⟩⟩⟩
  · rintro ⟨⟨u,v⟩,D,E⟩ h
    simp only [mem_sigma,mem_product,mem_idealLayer] at h
    obtain ⟨_,⟨hd,rfl⟩,_,rfl⟩ := h
    simp only [idealDiv_mul_right hd]
  · rintro ⟨I,D⟩ h
    simp only [mem_sigma,mem_idealLayer] at h
    simp only [mul_idealDiv ((mem_idealDivisors h.1.1).mp h.2)]
  · rintro ⟨q,D,E⟩ h
    simp only [mem_sigma,mem_product,mem_idealLayer] at h
    simp only [idealDiv_mul_right h.2.1.1]

theorem idealLayer_conv (f g : Ideal (𝓞 K) → ℂ) (n : ℕ) :
    LSeries.convolution (fun m => ∑ I ∈ idealLayer K m, f I)
      (fun m => ∑ I ∈ idealLayer K m, g I) n =
    ∑ I ∈ idealLayer K n, ∑ D ∈ idealDivisors I, f D * g (idealDiv I D) := by
  rw [LSeries.convolution_def,← sum_idealLayer_divisors (fun D E => f D * g E)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul_sum,sum_product' _ _ (fun D E => f D * g E)]

theorem sum_idealDivisors_swap (hI : I ≠ 0) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors I, F D (idealDiv I D)) =
    ∑ E ∈ idealDivisors I, F (idealDiv I E) E := by
  have hm : ∀ D ∈ idealDivisors I, idealDiv I D ∈ idealDivisors I := by
    simp only [mem_idealDivisors hI]
    exact fun _ => idealDiv_dvd
  have hi : ∀ D ∈ idealDivisors I, idealDiv I (idealDiv I D) = D := by
    simp only [mem_idealDivisors hI]
    exact fun _ => idealDiv_idealDiv hI
  exact sum_bij' (fun D _ => idealDiv I D) (fun D _ => idealDiv I D) hm hm hi hi
    (fun D hD => by rw [hi D hD])

theorem dvd_idealDiv_iff (hI : I ≠ 0) (hd : D ∣ I) :
    E ∣ idealDiv I D ↔ D * E ∣ I := by
  rw [← mul_dvd_mul_iff_left (ne_zero_of_dvd_ne_zero hI hd),mul_idealDiv hd]

theorem sum_idealDivisors_pair (hI : I ≠ 0) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D), F D E) =
    ∑ J ∈ idealDivisors I, ∑ D ∈ idealDivisors J, F D (idealDiv J D) := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 * p.2,p.1⟩)
    (fun p _ => ⟨p.2,idealDiv p.1 p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    obtain ⟨hd,he⟩ := h
    rw [mem_idealDivisors (idealDiv_ne_zero hI hd),dvd_idealDiv_iff hI hd] at he
    exact mem_sigma.mpr ⟨(mem_idealDivisors hI).mpr he,
      (mem_idealDivisors (ne_zero_of_dvd_ne_zero hI he)).mpr (dvd_mul_right _ _)⟩
  · rintro ⟨J,D⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    obtain ⟨hj,hd⟩ := h
    rw [mem_idealDivisors (ne_zero_of_dvd_ne_zero hI hj)] at hd
    have hd' := hd.trans hj
    exact mem_sigma.mpr ⟨(mem_idealDivisors hI).mpr hd',
      (mem_idealDivisors (idealDiv_ne_zero hI hd')).mpr ((dvd_idealDiv_iff hI hd').mpr
        (by rw [mul_idealDiv hd]; exact hj))⟩
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    simp only [idealDiv_mul_right (ne_zero_of_dvd_ne_zero hI h.1)]
  · rintro ⟨J,D⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    simp only [mul_idealDiv ((mem_idealDivisors (ne_zero_of_dvd_ne_zero hI h.1)).mp h.2)]
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    simp only [idealDiv_mul_right (ne_zero_of_dvd_ne_zero hI h.1)]

theorem sum_idealDivisors_pair_swap (hI : I ≠ 0) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D), F D E) =
    ∑ E ∈ idealDivisors I, ∑ D ∈ idealDivisors (idealDiv I E), F D E := by
  rw [sum_idealDivisors_pair hI F,sum_idealDivisors_pair hI (fun E D => F D E)]
  refine sum_congr rfl fun J hJ => ?_
  exact sum_idealDivisors_swap (ne_zero_of_dvd_ne_zero hI ((mem_idealDivisors hI).mp hJ)) F

theorem sum_idealBall_divisors (X : ℕ) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ I ∈ idealBall K X, ∑ D ∈ idealDivisors I, F D (idealDiv I D)) =
    ∑ D ∈ idealBall K X, ∑ E ∈ idealBall K (X / Ideal.absNorm D), F D E := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,idealDiv p.1 p.2⟩)
    (fun p _ => ⟨p.1 * p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I,D⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    obtain ⟨⟨hi,hl⟩,hd⟩ := h
    rw [mem_idealDivisors hi] at hd
    have hn := ne_zero_of_dvd_ne_zero hi hd
    exact mem_sigma.mpr ⟨mem_idealBall.mpr ⟨hn,(absNorm_le_of_dvd hi hd).trans hl⟩,
      mem_idealBall.mpr ⟨idealDiv_ne_zero hi hd, (Nat.le_div_iff_mul_le (absNorm_pos hn)).mpr
        (by rw [mul_comm, ← map_mul,mul_idealDiv hd]; exact hl)⟩⟩
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    obtain ⟨⟨hd,_⟩,he,hl⟩ := h
    have hn := mul_ne_zero hd he
    exact mem_sigma.mpr ⟨mem_idealBall.mpr ⟨hn,by
      rw [map_mul,mul_comm]
      exact (Nat.le_div_iff_mul_le (absNorm_pos hd)).mp hl⟩,
      (mem_idealDivisors hn).mpr (dvd_mul_right _ _)⟩
  · rintro ⟨I,D⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    simp only [mul_idealDiv ((mem_idealDivisors h.1.1).mp h.2)]
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    simp only [idealDiv_mul_right h.1.1]
  · exact fun _ _ => rfl

end CMGold
end
end
