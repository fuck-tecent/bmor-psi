import Mathlib

/- UniformComponentsDefs -/
section

/-! Polynomial reduction statements used for counting components. -/
namespace MixPow.Uniform
open Polynomial

def Pseudo : Prop :=
  ∀ {R : Type} [CommRing R] (f g : R[X]), f ≠ 0 →
    ∃ (k : ℕ) (q r : R[X]), C f.leadingCoeff ^ k * g = f*q + r ∧
      (r = 0 ∨ r.natDegree < f.natDegree)

def Horizontal : Prop :=
  ∀ {R : Type} [CommRing R] [IsDomain R] {f : R[X]} {P : Ideal R[X]},
    P ∈ (Ideal.span ({f} : Set R[X])).minimalPrimes → C f.leadingCoeff ∉ P →
    ∀ r : R, r ≠ 0 → C r ∉ P

def FieldBound : Prop :=
  ∀ {K : Type} [Field K] (f : K[X]), f ≠ 0 →
    (Ideal.span ({f} : Set K[X])).minimalPrimes.ncard ≤ f.natDegree

def DomainBound : Prop :=
  ∀ {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] (f : R[X]), f ≠ 0 →
    {P : Ideal R[X] | P ∈ (Ideal.span ({f} : Set R[X])).minimalPrimes ∧
      C f.leadingCoeff ∉ P}.ncard ≤ f.natDegree

def PrimeBound : Prop :=
  ∀ {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R), P.IsPrime →
    ∀ f : R[X], {Q : Ideal R[X] |
      Q ∈ (P.map C ⊔ Ideal.span ({f} : Set R[X])).minimalPrimes ∧
      (f = 0 ∨ C f.leadingCoeff ∉ Q)}.ncard ≤ f.natDegree + 1

def Leading : Prop :=
  ∀ {R : Type} [CommRing R] (I : Ideal R[X]), I ≠ ⊤ →
    ∃ f ∈ I, ∃ y : R, C y ∉ I ∧
      ∀ Q : Ideal R[X], Q.IsPrime → I.comap C ≤ Q.comap C → f ∈ Q → C y ∉ Q →
        I ≤ Q ∧ (f = 0 ∨ C f.leadingCoeff ∉ Q)

end MixPow.Uniform

end

/- UniformComponentsPseudo -/
section

namespace MixPow.Uniform
open Polynomial

/- Inspired by `Polynomial.div_wf_lemma` (Chris Hughes, Johannes Hölzl, Kim Morrison,
   Jens Wagemaker) in `Mathlib/Algebra/Polynomial/Div.lean` and leading-term cancellation in
   `Mathlib/Algebra/Polynomial/CancelLeads.lean` (Aaron Anderson), generalized to pseudo-division
   over arbitrary commutative rings with possible zero divisors. -/
private lemma pseudo_step_deg {R : Type} [CommRing R] {f g : R[X]} (hf : f ≠ 0)
    (hfg : f.natDegree ≤ g.natDegree) :
    (C f.leadingCoeff * g - C g.leadingCoeff * (f * X ^ (g.natDegree - f.natDegree))) = 0 ∨
      (C f.leadingCoeff * g -
        C g.leadingCoeff * (f * X ^ (g.natDegree - f.natDegree))).natDegree < g.natDegree := by
  set r₁ : R[X] :=
    C f.leadingCoeff * g - C g.leadingCoeff * (f * X ^ (g.natDegree - f.natDegree))
  by_cases hr₁ : r₁ = 0
  · exact Or.inl hr₁
  · refine Or.inr (lt_of_le_of_ne ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      have : Nontrivial R := Nontrivial.of_polynomial_ne hf
      rw [natDegree_mul_X_pow _ hf]
      omega
    · intro heq
      apply hr₁
      rw [← leadingCoeff_eq_zero, ← coeff_natDegree, heq]
      simp only [r₁, coeff_sub, coeff_C_mul, coeff_mul_X_pow',
        ite_eq_left (Nat.sub_le g.natDegree f.natDegree)]
      have hsub : g.natDegree - (g.natDegree - f.natDegree) = f.natDegree := by omega
      rw [hsub, coeff_natDegree, coeff_natDegree, mul_comm, sub_self]

private lemma pseudo_aux {R : Type} [CommRing R] {f : R[X]} (hf : f ≠ 0) :
    ∀ (n : ℕ) (g : R[X]), g.natDegree < n →
      ∃ (k : ℕ) (q r : R[X]), C f.leadingCoeff ^ k * g = f * q + r ∧
        (r = 0 ∨ r.natDegree < f.natDegree)
  | 0, _, hg => absurd hg (Nat.not_lt_zero _)
  | n + 1, g, hg => by
    by_cases hlt : g.natDegree < f.natDegree
    · refine ⟨0, 0, g, ?_, Or.inr hlt⟩
      simp
    · have hfg : f.natDegree ≤ g.natDegree := Nat.le_of_not_lt hlt
      set d : ℕ := g.natDegree - f.natDegree
      set q₁ : R[X] := C g.leadingCoeff * X ^ d
      set r₁ : R[X] := C f.leadingCoeff * g - C g.leadingCoeff * (f * X ^ d)
      have hstep : C f.leadingCoeff * g = f * q₁ + r₁ := by
        simp only [q₁, r₁]
        ring
      have hdeg : r₁ = 0 ∨ r₁.natDegree < g.natDegree := pseudo_step_deg hf hfg
      rcases hdeg with hr₁0 | hr₁lt
      · refine ⟨1, q₁, 0, ?_, Or.inl rfl⟩
        rw [pow_one, hstep, hr₁0, add_zero]
      · have hr₁n : r₁.natDegree < n := Nat.lt_of_lt_of_le hr₁lt (Nat.lt_succ_iff.mp hg)
        obtain ⟨k, q, r, hdiv, hr⟩ := pseudo_aux hf n r₁ hr₁n
        refine ⟨k + 1, C f.leadingCoeff ^ k * q₁ + q, r, ?_, hr⟩
        calc
          C f.leadingCoeff ^ (k + 1) * g
              = C f.leadingCoeff ^ k * (C f.leadingCoeff * g) := by ring
          _ = C f.leadingCoeff ^ k * (f * q₁ + r₁) := by rw [hstep]
          _ = f * (C f.leadingCoeff ^ k * q₁) + C f.leadingCoeff ^ k * r₁ := by ring
          _ = f * (C f.leadingCoeff ^ k * q₁) + (f * q + r) := by rw [hdiv]
          _ = f * (C f.leadingCoeff ^ k * q₁ + q) + r := by ring

theorem pseudo : Pseudo := by
  intro R _ f g hf
  exact pseudo_aux hf (g.natDegree + 1) g (Nat.lt_succ_self _)

end MixPow.Uniform

end

/- UniformComponentsHorizontal -/
section

namespace MixPow.Uniform
open Polynomial

/- Adapted from Andrew Yang's proof of `Ideal.iUnion_minimalPrimes` in
   `Mathlib/RingTheory/Ideal/MinimalPrime/Localization.lean`:
   localizing at a minimal prime `P` over `I` identifies `P` with the radical of `I`,
   so any `x ∈ P` satisfies `x ^ n * y ∈ I` for some `y ∉ P` and `n : ℕ`. -/
private lemma exists_pow_mul_mem_of_mem_minimalPrimes {A : Type*} [CommRing A]
    {I P : Ideal A} (hP : P ∈ I.minimalPrimes) {x : A} (hx : x ∈ P) :
    ∃ y ∉ P, ∃ n : ℕ, x ^ n * y ∈ I := by
  have : P.IsPrime := hP.isPrime
  have hrad :
      (I.map (algebraMap A (Localization.AtPrime P))).radical =
        P.map (algebraMap A (Localization.AtPrime P)) :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
      (Localization.AtPrime P) P I hP
  have hxrad :
      algebraMap A (Localization.AtPrime P) x ∈
        (I.map (algebraMap A (Localization.AtPrime P))).radical := by
    rw [hrad]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨n, hn⟩ := hxrad
  rw [← map_pow, IsLocalization.mem_map_algebraMap_iff (M := P.primeCompl)] at hn
  obtain ⟨⟨a, b⟩, hab⟩ := hn
  rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at hab
  obtain ⟨c, hc⟩ := hab
  refine ⟨c.1 * b.1, (c * b).2, n, ?_⟩
  have hmul : x ^ n * (c.1 * b.1) = c.1 * a.1 := by
    have hc' : c.1 * (b.1 * x ^ n) = c.1 * a.1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hc
    calc
      x ^ n * (c.1 * b.1) = c.1 * (b.1 * x ^ n) := by ring
      _ = c.1 * a.1 := hc'
  rw [hmul]
  exact I.mul_mem_left c.1 a.2

theorem horizontal (hd : Pseudo) : Horizontal := by
  intro R _ _ f P hP hlead r hr hCr
  have hf : f ≠ 0 := by
    intro hf0
    apply hlead
    simp [hf0]
  obtain ⟨y, hyP, n, hmem⟩ := exists_pow_mul_mem_of_mem_minimalPrimes hP hCr
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨k, q, t, hdiv, ht⟩ := hd f y hf
  have hmul : C (r ^ n) * t = f * (C f.leadingCoeff ^ k * u - C (r ^ n) * q) := by
    have hpow : C r ^ n = C (r ^ n) := (map_pow C r n).symm
    have h1 : C (r ^ n) * (C f.leadingCoeff ^ k * y) = C (r ^ n) * (f * q + t) :=
      congrArg (C (r ^ n) * ·) hdiv
    have h2 : C (r ^ n) * y = f * u := by
      rwa [hpow] at hu
    calc
      C (r ^ n) * t
          = C (r ^ n) * (f * q + t) - C (r ^ n) * (f * q) := by ring
      _ = C (r ^ n) * (C f.leadingCoeff ^ k * y) - C (r ^ n) * (f * q) := by rw [← h1]
      _ = C f.leadingCoeff ^ k * (C (r ^ n) * y) - C (r ^ n) * (f * q) := by ring
      _ = C f.leadingCoeff ^ k * (f * u) - C (r ^ n) * (f * q) := by rw [h2]
      _ = f * (C f.leadingCoeff ^ k * u - C (r ^ n) * q) := by ring
  have ht0 : t = 0 := by
    rcases ht with rfl | hdeg
    · rfl
    · by_contra htnz
      have hrn : C (r ^ n) ≠ 0 := C_ne_zero.mpr (pow_ne_zero n hr)
      have hlhs_nz : C (r ^ n) * t ≠ 0 := mul_ne_zero hrn htnz
      set w : R[X] := C f.leadingCoeff ^ k * u - C (r ^ n) * q
      have hw : w ≠ 0 := by
        intro hw0
        apply hlhs_nz
        rw [hmul, hw0, mul_zero]
      have hdeg_eq : t.natDegree = f.natDegree + w.natDegree := by
        calc
          t.natDegree = (C (r ^ n)).natDegree + t.natDegree := by simp
          _ = (C (r ^ n) * t).natDegree := (natDegree_mul hrn htnz).symm
          _ = (f * w).natDegree := congrArg natDegree hmul
          _ = f.natDegree + w.natDegree := natDegree_mul hf hw
      omega
  rw [ht0, add_zero] at hdiv
  have hfP : f ∈ P := hP.le (Ideal.subset_span rfl)
  have hprodP : C f.leadingCoeff ^ k * y ∈ P := by
    rw [hdiv]
    exact P.mul_mem_right q hfP
  rcases hP.isPrime.mem_or_mem hprodP with hpowP | hy'
  · exact hlead (hP.isPrime.mem_of_pow_mem k hpowP)
  · exact hyP hy'

end MixPow.Uniform

end

/- UniformComponentsField -/
section

/-!
Minimal prime count bound for principal ideals of nonzero polynomials over a field.
The degree positivity check adapts `Irreducible.natDegree_pos` (Chris Hughes,
Johannes Hölzl, Kim Morrison, Jens Wagemaker) from
`Mathlib.Algebra.Polynomial.FieldDivision`, and the minimal-prime union inclusion on
a product adapts `Ideal.finite_minimalPrimes_of_isNoetherianRing` (Thomas Browning)
from `Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian`.
-/

namespace MixPow.Uniform
open Polynomial

private lemma natDegree_pos_of_not_isUnit {K : Type} [Field K] {f : K[X]}
    (hf : f ≠ 0) (hu : ¬ IsUnit f) : 0 < f.natDegree :=
  Nat.pos_of_ne_zero fun hdeg ↦ by
    obtain ⟨x, hfx⟩ := natDegree_eq_zero.mp hdeg
    have hx : x ≠ 0 := by
      rintro rfl
      exact hf (by simpa using hfx.symm)
    exact hu (hfx ▸ isUnit_C.mpr (Ne.isUnit hx))

private lemma minimalPrimes_span_mul_subset {K : Type} [Field K] {g h : K[X]} :
    (Ideal.span ({g * h} : Set K[X])).minimalPrimes ⊆
      (Ideal.span ({g} : Set K[X])).minimalPrimes ∪
        (Ideal.span ({h} : Set K[X])).minimalPrimes := by
  intro p hp
  have hgh : g * h ∈ p := hp.le (Ideal.subset_span rfl)
  have hle_g : Ideal.span ({g * h} : Set K[X]) ≤ Ideal.span ({g} : Set K[X]) :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨h, rfl⟩
  have hle_h : Ideal.span ({g * h} : Set K[X]) ≤ Ideal.span ({h} : Set K[X]) :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨g, mul_comm g h⟩
  rcases hp.isPrime.mem_or_mem hgh with hgp | hhp
  · exact Or.inl ⟨⟨hp.isPrime, (Ideal.span_singleton_le_iff_mem p).mpr hgp⟩,
      fun q hq hqp ↦ hp.2 ⟨hq.1, hle_g.trans hq.2⟩ hqp⟩
  · exact Or.inr ⟨⟨hp.isPrime, (Ideal.span_singleton_le_iff_mem p).mpr hhp⟩,
      fun q hq hqp ↦ hp.2 ⟨hq.1, hle_h.trans hq.2⟩ hqp⟩

private lemma field_bound_aux {K : Type} [Field K] :
    ∀ (d : ℕ) (f : K[X]), f ≠ 0 → f.natDegree = d →
      (Ideal.span ({f} : Set K[X])).minimalPrimes.ncard ≤ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hf hd
    by_cases hu : IsUnit f
    · have htop : Ideal.span ({f} : Set K[X]) = ⊤ :=
        Ideal.span_singleton_eq_top.mpr hu
      rw [htop, Ideal.minimalPrimes_top, Set.ncard_empty]
      exact Nat.zero_le d
    · by_cases hirr : Irreducible f
      · have hprime : (Ideal.span ({f} : Set K[X])).IsPrime :=
          (Ideal.span_singleton_prime hf).mpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
        rw [@Ideal.minimalPrimes_eq_subsingleton_self _ _ _ hprime, Set.ncard_singleton, ← hd]
        exact hirr.natDegree_pos
      · rw [irreducible_iff, not_and, not_forall] at hirr
        obtain ⟨g, hg'⟩ := hirr hu
        rw [not_forall] at hg'
        obtain ⟨h, hgh'⟩ := hg'
        rw [not_imp, not_or] at hgh'
        obtain ⟨rfl, hgu, hhu⟩ := hgh'
        have hg0 : g ≠ 0 := left_ne_zero_of_mul hf
        have hh0 : h ≠ 0 := right_ne_zero_of_mul hf
        have hgd_pos : 0 < g.natDegree := natDegree_pos_of_not_isUnit hg0 hgu
        have hhd_pos : 0 < h.natDegree := natDegree_pos_of_not_isUnit hh0 hhu
        have hdeg_mul : (g * h).natDegree = g.natDegree + h.natDegree :=
          Polynomial.natDegree_mul hg0 hh0
        have hgd_lt : g.natDegree < d := by omega
        have hhd_lt : h.natDegree < d := by omega
        have hfin_g : (Ideal.span ({g} : Set K[X])).minimalPrimes.Finite :=
          Ideal.finite_minimalPrimes_of_isNoetherianRing K[X] _
        have hfin_h : (Ideal.span ({h} : Set K[X])).minimalPrimes.Finite :=
          Ideal.finite_minimalPrimes_of_isNoetherianRing K[X] _
        have hle1 :
            (Ideal.span ({g * h} : Set K[X])).minimalPrimes.ncard ≤
              ((Ideal.span ({g} : Set K[X])).minimalPrimes ∪
                (Ideal.span ({h} : Set K[X])).minimalPrimes).ncard :=
          Set.ncard_le_ncard minimalPrimes_span_mul_subset (hfin_g.union hfin_h)
        have hle2 :
            ((Ideal.span ({g} : Set K[X])).minimalPrimes ∪
              (Ideal.span ({h} : Set K[X])).minimalPrimes).ncard ≤
              (Ideal.span ({g} : Set K[X])).minimalPrimes.ncard +
                (Ideal.span ({h} : Set K[X])).minimalPrimes.ncard :=
          Set.ncard_union_le _ _
        have ih_g := ih g.natDegree hgd_lt g hg0 rfl
        have ih_h := ih h.natDegree hhd_lt h hh0 rfl
        omega

theorem field_bound : FieldBound := by
  intro K _ f hf
  exact field_bound_aux f.natDegree f hf rfl

end MixPow.Uniform

end

/- UniformComponentsDomain -/
section

namespace MixPow.Uniform
open Polynomial

theorem domain_bound (hh : Horizontal) (hf : FieldBound) : DomainBound := by
  intro R _ _ _ f hf0
  let K := FractionRing R
  let _ : Algebra R[X] K[X] := Polynomial.algebra R K
  have _ : IsLocalization ((nonZeroDivisors R).map C) K[X] :=
    Polynomial.isLocalization (nonZeroDivisors R) K
  let fK : K[X] := f.map (algebraMap R K)
  have hfK_eq : algebraMap R[X] K[X] f = fK := rfl
  have hfK0 : fK ≠ 0 := by
    intro h
    apply hf0
    exact Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
      (by simpa [fK] using h)
  have hspan :
      (Ideal.span ({f} : Set R[X])).map (algebraMap R[X] K[X]) =
        Ideal.span ({fK} : Set K[X]) := by
    rw [Ideal.map_span, Set.image_singleton, hfK_eq]
  have hunder : ∀ P : Ideal R[X],
      P ∈ (Ideal.span ({f} : Set R[X])).minimalPrimes →
      C f.leadingCoeff ∉ P →
      (P.map (algebraMap R[X] K[X])).under R[X] = P := by
    intro P hPmin hPlc
    have hdisj :
        Disjoint (((nonZeroDivisors R).map C : Submonoid R[X]) : Set R[X]) (P : Set R[X]) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨r, hr, rfl⟩ hmem
      exact hh hPmin hPlc r (mem_nonZeroDivisors_iff_ne_zero.mp hr) hmem
    exact IsLocalization.under_map_of_isPrime_disjoint
      ((nonZeroDivisors R).map C) K[X] hPmin.1.1 hdisj
  have hcard :
      {P : Ideal R[X] | P ∈ (Ideal.span ({f} : Set R[X])).minimalPrimes ∧
        C f.leadingCoeff ∉ P}.ncard ≤
        (Ideal.span ({fK} : Set K[X])).minimalPrimes.ncard := by
    refine Set.ncard_le_ncard_of_injOn (Ideal.map (algebraMap R[X] K[X])) ?_ ?_
      (Ideal.finite_minimalPrimes_of_isNoetherianRing K[X] _)
    · intro P hP
      rw [← hspan, IsLocalization.minimalPrimes_map ((nonZeroDivisors R).map C) K[X],
        Set.mem_preimage, hunder P hP.1 hP.2]
      exact hP.1
    · intro P₁ hP₁ P₂ hP₂ heq
      rw [← hunder P₁ hP₁.1 hP₁.2, ← hunder P₂ hP₂.1 hP₂.2, heq]
  exact hcard.trans ((hf fK hfK0).trans Polynomial.natDegree_map_le)

end MixPow.Uniform

end
