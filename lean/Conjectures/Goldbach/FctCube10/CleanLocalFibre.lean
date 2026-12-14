import Conjectures.Goldbach.FctCube10.CleanLocalMonic
import Conjectures.Goldbach.FctCube10.CleanLocalSelmer
noncomputable section
namespace Cube10Local
open Polynomial IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {R S E K : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDedekindDomain S]
  [Algebra R S] [Algebra.IsIntegral R S] [Field E] [Algebra S E] [IsFractionRing S E]
  [Field K] [Algebra K E]

lemma upper_unit (E : Type*) [Field E] [Algebra S E] [IsFractionRing S E]
    (w : HeightOneSpectrum S) {a : R} (ha : a ∉ (w.under R).asIdeal) :
    w.valuation E (algebraMap S E (algebraMap R S a)) = 1 :=
  w.valuation_eq_one_iff_notMem.mpr ha

theorem adjoin_even_outside (R S : Type*) [CommRing R] [CommRing S] [IsDomain R]
    [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [Algebra S E] [IsFractionRing S E]
    {k : K} {f : K[X]} (e : AdjoinRoot f ≃ₐ[K] E) (hf : f = X^5-C k)
    (a : R) (ha : algebraMap S E (algebraMap R S a) = algebraMap K E k)
    (T : Set (HeightOneSpectrum R))
    (hT : ∀ p : HeightOneSpectrum R, p ∉ T → (5 : R) ∉ p.asIdeal ∧ a ∉ p.asIdeal)
    (U V : K[X]) (u : Eˣ) (hm : U.Monic) (hd : U.natDegree ≤ 2) (h : U ∣ V ^ 2 - f)
    (hu : (u : E) = (-1:E)^U.natDegree * e (AdjoinRoot.mk f U)) :
    (u : Units.ModPow E 2) ∈ selmerGroupAbove R S E T 2 := by
  apply mem_selmerGroupAbove_of_squareValue
  intro w hw
  obtain ⟨h5,hk⟩ := hT _ hw
  have hv := upper_unit E w h5
  rw [map_ofNat, map_ofNat] at hv
  rw [hu]
  exact adjoin_pure_of_unit (w.valuation E) e hf hv (ha ▸ upper_unit E w hk) hm hd h

lemma units_35 (E : Type*) [Field E] [Algebra S E] [IsFractionRing S E]
    (w : HeightOneSpectrum S)
    (hw : ¬ ((3:R) ∈ (w.under R).asIdeal ∨ (5:R) ∈ (w.under R).asIdeal)) :
    w.valuation E (5:E) = 1 ∧ w.valuation E (2187:E) = 1 := by
  have h5 := upper_unit E w (not_or.mp hw).2
  have h3 := upper_unit E w (not_or.mp hw).1
  rw [map_ofNat,map_ofNat] at h5 h3
  refine ⟨h5, ?_⟩
  rw [show (2187:E) = 3^7 by norm_num, map_pow, h3, one_pow]

theorem fifth_units_35 (w : HeightOneSpectrum S)
    (hw : ¬ ((3:R) ∈ (w.under R).asIdeal ∨ (5:R) ∈ (w.under R).asIdeal))
    {t : E} (ht : t^5 = (2187:E) ∨ t^5 = -(2187:E)) :
    w.valuation E (5:E) = 1 ∧ w.valuation E t = 1 := by
  obtain ⟨h5,h3⟩ := units_35 E w hw
  refine ⟨h5, ?_⟩
  rw [← pow_eq_one_iff_of_nonneg zero_le (by decide : 5 ≠ 0),← map_pow]
  rcases ht with ht|ht
  · rw [ht,h3]
  · rw [ht, Valuation.map_neg, h3]
end Cube10Local
