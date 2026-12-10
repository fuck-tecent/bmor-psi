import Mathlib

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFdGen at 47fa4090b. -/

open nonZeroDivisors

namespace PsiFibrePluriRank

noncomputable section

section VS

variable {K : Type} [Field K]

lemma vs_unit_of_not_nonunits {R : ValuationSubring K} {x : K} (_hx0 : x ≠ 0)
    (hx : x ∉ R.nonunits) : x⁻¹ ∈ R := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx.2

lemma vs_inv_mem_nonunits {R : ValuationSubring K} {x : K} (hx : x ∉ R) : x⁻¹ ∈ R.nonunits := by
  rw [ValuationSubring.inv_mem_nonunits_iff]; exact Or.inr hx

lemma vs_one_not_mem_nonunits (R : ValuationSubring K) : (1 : K) ∉ R.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff]; simp

lemma vs_mul_mem_nonunits {R : ValuationSubring K} {a b : K} (ha : a ∈ R) (hb : b ∈ R.nonunits) :
    a * b ∈ R.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  have := (R.valuation_le_one_iff a).2 ha
  calc R.valuation a * R.valuation b ≤ 1 * R.valuation b := by gcongr
    _ = R.valuation b := one_mul _
    _ < 1 := hb

lemma vs_nonunits_mem {R : ValuationSubring K} {a : K} (ha : a ∈ R.nonunits) : a ∈ R :=
  R.nonunits_subset ha

end VS

section Bridge

variable {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra A K]
  {S : Type} [CommRing S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]

/-- places of K lying over A -/
def PlA (A : Type) [CommRing A] [Algebra A K] (R : ValuationSubring K) : Prop :=
  R ≠ ⊤ ∧ ∀ a : A, algebraMap A K a ∈ R

lemma mem_of_isIntegral_of_le {R : ValuationSubring K} (hR : ∀ a : A, algebraMap A K a ∈ R)
    (x : K) (hx : IsIntegral A x) : x ∈ R := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* R := (algebraMap A K).codRestrict R hR
  have hφ : (algebraMap R K).comp φ = algebraMap A K := by ext; rfl
  have hint : IsIntegral R x := ⟨p.map φ, hp.map φ, by rw [Polynomial.eval₂_map, hφ]; exact hpx⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

variable [IsIntegralClosure S A K]

lemma S_mem_of_PlA {R : ValuationSubring K} (hR : PlA A R) (s : S) : algebraMap S K s ∈ R :=
  mem_of_isIntegral_of_le hR.2 _ (IsIntegralClosure.isIntegral A K s).algebraMap

variable (S) in
/-- the prime of S under R -/
def primeOf (R : ValuationSubring K) (hR : PlA A R) : Ideal S where
  carrier := {s | algebraMap S K s ∈ R.nonunits}
  zero_mem' := (by simp); add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact R.nonunits.add_mem ha hb
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    exact vs_mul_mem_nonunits (S_mem_of_PlA hR c) ha

lemma mem_primeOf {R : ValuationSubring K} (hR : PlA A R) (s : S) :
    s ∈ primeOf S R hR ↔ algebraMap S K s ∈ R.nonunits := Iff.rfl

lemma primeOf_isPrime {R : ValuationSubring K} (hR : PlA A R) : (primeOf S R hR).IsPrime := by
  constructor
  · rw [Ne, Ideal.eq_top_iff_one, mem_primeOf, map_one]
    exact vs_one_not_mem_nonunits R
  · intro a b hab
    rw [mem_primeOf, mem_primeOf, ValuationSubring.mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff]
    rw [mem_primeOf, map_mul, ValuationSubring.mem_nonunits_iff, map_mul] at hab
    have ha := (R.valuation_le_one_iff _).2 (S_mem_of_PlA hR a)
    have hb := (R.valuation_le_one_iff _).2 (S_mem_of_PlA hR b)
    by_contra h
    push Not at h
    have h1 : R.valuation (algebraMap S K a) = 1 := le_antisymm ha h.1
    have h2 : R.valuation (algebraMap S K b) = 1 := le_antisymm hb h.2
    rw [h1, h2, one_mul] at hab
    exact lt_irrefl _ hab

variable [IsFractionRing S K]

lemma primeOf_ne_bot [IsDomain S] {R : ValuationSubring K} (hR : PlA A R) : primeOf S R hR ≠ ⊥ := by
  intro hbot
  apply hR.1
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbn : b ∉ primeOf S R hR := by rw [hbot]; simpa using hb0
  rw [mem_primeOf] at hbn
  have hbK : algebraMap S K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hb0
  have := vs_unit_of_not_nonunits hbK hbn
  rw [div_eq_mul_inv]
  exact R.mul_mem _ _ (S_mem_of_PlA hR a) this

lemma primeOf_isMaximal [IsDedekindDomain S] {R : ValuationSubring K} (hR : PlA A R) :
    (primeOf S R hR).IsMaximal :=
  (primeOf_isPrime hR).isMaximal (primeOf_ne_bot hR)

/-- localization of S at a nonzero prime, as subalgebra of K -/
abbrev locAt [IsDomain S] (P : Ideal S) [P.IsPrime] : Subalgebra S K :=
  Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors

lemma mem_locAt [IsDomain S] (P : Ideal S) [P.IsPrime] (x : K) :
    x ∈ locAt (K := K) P ↔ ∃ (a u : S), u ∉ P ∧ x = algebraMap S K a * (algebraMap S K u)⁻¹ := by
  show (∃ (a s : S) (_ : s ∈ P.primeCompl), _) ↔ _
  simp only [exists_prop]
  rfl

lemma locAt_mem_or_inv_mem [IsDedekindDomain S] (P : Ideal S) [P.IsPrime] (hP : P ≠ ⊥) (x : K) :
    x ∈ locAt (K := K) P ∨ x⁻¹ ∈ locAt (K := K) P := by
  have : IsDiscreteValuationRing (locAt (K := K) P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP _
  have := (ValuationRing.iff_isInteger_or_isInteger (locAt (K := K) P) K).1 inferInstance x
  rcases this with ⟨y, hy⟩ | ⟨y, hy⟩
  · left; rw [← hy]; exact y.2
  · right; rw [← hy]; exact y.2

lemma mem_iff_exists_frac [IsDedekindDomain S] {R : ValuationSubring K} (hR : PlA A R) (x : K) :
    x ∈ R ↔ ∃ (a u : S), u ∉ primeOf S R hR ∧
      x = algebraMap S K a * (algebraMap S K u)⁻¹ := by
  have := primeOf_isPrime (S := S) hR
  constructor
  · intro hx
    rcases locAt_mem_or_inv_mem (K := K) (primeOf S R hR) (primeOf_ne_bot hR) x with h | h
    · exact (mem_locAt _ x).1 h
    · obtain ⟨a, u, hu, he⟩ := (mem_locAt _ _).1 h
      have huK : algebraMap S K u ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective S K)).2
          (fun h0 => hu (h0 ▸ Ideal.zero_mem _))
      by_cases hx0 : x = 0
      · exact ⟨0, 1, fun h1 => (primeOf_isPrime (S := S) hR).ne_top
          ((Ideal.eq_top_iff_one _).2 h1), by simp [hx0]⟩
      by_cases ha : a ∈ primeOf S R hR
      · exfalso
        have hu' := vs_unit_of_not_nonunits huK hu
        have hxinv : x⁻¹ ∈ R.nonunits := by
          rw [he, mul_comm]; exact vs_mul_mem_nonunits hu' ha
        have := vs_mul_mem_nonunits hx hxinv
        rw [mul_inv_cancel₀ hx0] at this
        exact vs_one_not_mem_nonunits R this
      · refine ⟨u, a, ha, ?_⟩
        rw [← inv_inv x, he, mul_inv, inv_inv, mul_comm]
  · rintro ⟨a, u, hu, rfl⟩
    have hu0 : algebraMap S K u ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 (fun h0 => hu (h0 ▸ Ideal.zero_mem _))
    exact R.mul_mem _ _ (S_mem_of_PlA hR a) (vs_unit_of_not_nonunits hu0 hu)

omit [IsIntegralClosure S A K] in
lemma mem_S_of_forall_PlA [IsDedekindDomain S] (x : K) (hx : ∀ R : ValuationSubring K, PlA A R → x ∈ R) :
    ∃ s : S, algebraMap S K s = x := by
  have key : ∀ v : IsDedekindDomain.HeightOneSpectrum S, x ∈ locAt (K := K) v.asIdeal := by
    intro v
    let R : ValuationSubring K := ValuationSubring.ofSubring (locAt (K := K) v.asIdeal).toSubring
      (locAt_mem_or_inv_mem _ v.ne_bot)
    have hRA : PlA A R := by
      refine ⟨?_, ?_⟩
      · intro htop
        obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
        have hpK : algebraMap S K p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hp0
        have hmem : (algebraMap S K p)⁻¹ ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        obtain ⟨a, u, hu, he⟩ := (mem_locAt _ _).1 hmem
        have huK : algebraMap S K u ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective S K)).2
            (fun h0 => hu (h0 ▸ Ideal.zero_mem _))
        apply hu
        have : algebraMap S K u = algebraMap S K (a * p) := by
          rw [map_mul]
          field_simp at he
          rw [he, mul_comm]
        rw [IsFractionRing.injective S K this]
        exact Ideal.mul_mem_left _ _ hp
      · intro a
        show algebraMap A K a ∈ locAt (K := K) v.asIdeal
        rw [IsScalarTower.algebraMap_apply A S K]
        exact Subalgebra.algebraMap_mem _ _
    exact hx R hRA
  have hbot := IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot S (K := K)
  have : x ∈ (⊥ : Subalgebra S K) := by
    rw [← hbot, Algebra.mem_iInf]
    exact key
  exact Algebra.mem_bot.1 this

end Bridge

end

end PsiFibrePluriRank
