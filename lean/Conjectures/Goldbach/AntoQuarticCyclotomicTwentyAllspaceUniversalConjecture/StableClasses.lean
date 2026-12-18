import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.StableSieve
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Cone

/- Adapted from @zhengjieji, Parts 12, 13, 17 and 28 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   A direct sieve for individual residues avoids a finite-index
   hypothesis on the two distinguished units of conductor 20. -/

open NumberField CMGold Finset Filter
open scoped Classical BigOperators Topology
open Seven (oneDegreePrimes mem_oneDegreePrimes oneDegreeBand mem_oneDegreeBand prime_of_prime_norm)

noncomputable section
namespace Twenty
namespace RayBound

variable {J : Finset (Ideal O)} {R₀ R : ℝ} {d : O}

def level (J : Finset (Ideal O)) := ∏ P ∈ J, P

lemma level_ne (hp : ∀ P ∈ J, Prime P) : level J ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => (hp _ h).ne_zero

lemma level_coprime (hp : ∀ P ∈ J, Prime P) :
    (J : Set (Ideal O)).Pairwise IsCoprime := by
  intro P hP Q hQ hne
  let _ := (Ideal.isPrime_of_prime (hp P hP)).isMaximal (hp P hP).ne_zero
  let _ := (Ideal.isPrime_of_prime (hp Q hQ)).isMaximal (hp Q hQ).ne_zero
  exact Ideal.isCoprime_of_isMaximal hne

lemma level_iInf (hp : ∀ P ∈ J, Prime P) :
    level J = ⨅ P : J, (P : Ideal O) := by
  rw [level, Ideal.prod_eq_iInf_of_pairwise_isCoprime (level_coprime hp), iInf_subtype]

lemma level_mem (hp : ∀ P ∈ J, Prime P) {x : O} :
    x ∈ level J ↔ ∀ P ∈ J, x ∈ P := by
  rw [level_iInf hp, Submodule.mem_iInf]
  exact ⟨fun h P hP => h ⟨P, hP⟩, fun h P => h P P.property⟩

lemma level_units_card (hp : ∀ P ∈ J, Prime P) :
    Nat.card (O ⧸ level J)ˣ = ∏ P ∈ J, (P.absNorm - 1) := by
  let e : (O ⧸ level J) ≃+* (∀ P : J, O ⧸ (P : Ideal O)) :=
    (Ideal.quotEquivOfEq (level_iInf hp)).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun P : J => (P : Ideal O))
        (fun P Q hne => level_coprime hp P.property Q.property
          (fun he => hne (Subtype.ext he))))
  rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,
    Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]
  simp_rw [fun P : J => residue_units_card (hp P P.property)]
  exact prod_attach J (fun P : Ideal O => P.absNorm - 1)

lemma units_le_of_surj {X Y : Type} [CommRing X] [CommRing Y] [Finite X] [Finite Y]
    (f : X →+* Y) (hf : Function.Surjective f) :
    Nat.card Xˣ * Nat.card Y ≤ Nat.card X * Nat.card Yˣ := by
  choose s hs using hf
  rw [← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective
    (fun x : Xˣ × Y => ((x.1 : X) + s x.2, Units.map f.toMonoidHom x.1))
  rintro ⟨u,y⟩ ⟨v,z⟩ h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  change (u : X) + s y = (v : X) + s z at ha
  have he : f (u : X) = f (v : X) := congrArg Units.val hb
  have he' := congrArg f ha
  rw [map_add, map_add, hs, hs, he] at he'
  have hyz := add_left_cancel he'
  subst z
  exact Prod.ext (Units.ext (add_right_cancel ha)) rfl

lemma level_units_real (hp : ∀ P ∈ J, Prime P) :
    (Nat.card (O ⧸ level J)ˣ : ℝ) = (level J).absNorm * primeDensity J := by
  rw [level_units_card hp, level, map_prod, Nat.cast_prod, Nat.cast_prod, primeDensity,
    ← prod_mul_distrib]
  refine prod_congr rfl fun P hP => ?_
  have hn := absNorm_pos (hp P hP).ne_zero
  rw [Nat.cast_sub hn, Nat.cast_one, mul_sub, mul_one,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')]

lemma totient_le (hd : d ≠ 0) (hp : ∀ P ∈ J, Prime P)
    (hj : ∀ P ∈ J, spanI d ≤ P) :
    (qTotient d : ℝ) ≤ nrm d * primeDensity J := by
  have hl : spanI d ≤ level J := by
    rw [level_iInf hp]
    exact le_iInf fun P => hj P P.property
  let _ := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  let _ : Finite (O ⧸ level J) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (level_ne hp)).ne'
  let f : QMod d →+* O ⧸ level J := Ideal.Quotient.factor hl
  have h := units_le_of_surj f (Ideal.Quotient.factor_surjective hl)
  rw [Nat.card_eq_fintype_card (α := (QMod d)ˣ), card_qMod_units_eq_qTotient hd,
    natCard_qMod, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, level_units_real hp, mul_comm ((level J).absNorm : ℝ),
    ← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (Nat.cast_pos.mpr (absNorm_pos (level_ne hp)))

def band (R₀ R : ℝ) (d : O) :=
  (oneDegreeBand K R₀ R).filter (fun P => ¬ spanI d ≤ P)

lemma band_prime {P : Ideal O} (h : P ∈ band R₀ R d) : Prime P :=
  prime_of_prime_norm K ((mem_oneDegreeBand K).mp (mem_filter.mp h).1).1

lemma band_coprime (hJ : J ⊆ band R₀ R d) : IsCoprime (spanI d) (level J) := by
  apply IsCoprime.prod_right
  intro P hP
  have hp := band_prime (hJ hP)
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra h
  have hmax := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have he := hmax.eq_of_le h (le_sup_right : P ≤ spanI d ⊔ P)
  exact (mem_filter.mp (hJ hP)).2 (le_sup_left.trans_eq he.symm)

lemma density (R₀ : ℝ) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop,
    ∀ d : O, d ≠ 0 → qTotient d * primeDensity (band R₀ R d) * R ≤ D * nrm d := by
  obtain ⟨C,hC,h⟩ := Fourth.oneDegree_density
  have hp : 0 < primeDensity (oneDegreePrimes K R₀) := primeDensity_pos fun P hP =>
    prime_of_prime_norm K ((mem_oneDegreePrimes K).mp hP).1
  refine ⟨C / primeDensity (oneDegreePrimes K R₀), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop R₀, eventually_gt_atTop 0] with R hR hr hpos
  intro d hd
  let A := band R₀ R d
  let B := oneDegreeBand K R₀ R \ A
  have hpB : ∀ P ∈ B, Prime P := fun P hP =>
    prime_of_prime_norm K ((mem_oneDegreeBand K).mp (mem_sdiff.mp hP).1).1
  have htot := totient_le hd hpB (by
    intro P hP
    by_contra h'
    exact (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨(mem_sdiff.mp hP).1,h'⟩))
  have hpA : 0 < primeDensity A := primeDensity_pos fun P hP => band_prime hP
  have hsub : oneDegreePrimes K R₀ ⊆ oneDegreePrimes K R := by
    intro P hP
    obtain ⟨h1,h2⟩ := (mem_oneDegreePrimes K).mp hP
    exact (mem_oneDegreePrimes K).mpr ⟨h1,h2.trans (Real.exp_le_exp.mpr hr)⟩
  have he : primeDensity B * primeDensity A * primeDensity (oneDegreePrimes K R₀) =
      primeDensity (oneDegreePrimes K R) := by
    have he' : primeDensity B * primeDensity A = primeDensity (oneDegreeBand K R₀ R) :=
      prod_sdiff (filter_subset _ _)
    rw [he']
    exact prod_sdiff hsub
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ nrm d * primeDensity B * primeDensity A * R * primeDensity (oneDegreePrimes K R₀) := by
      change (qTotient d : ℝ) * primeDensity A * R * _ ≤ _
      gcongr
    _ = primeDensity (oneDegreePrimes K R) * R * nrm d := by rw [← he]; ring
    _ ≤ C * nrm d := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by field_simp

end RayBound
end Twenty
end
