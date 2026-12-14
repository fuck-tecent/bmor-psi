import Conjectures.Goldbach.Anon16Fermat5p7.Part046
import Conjectures.Goldbach.Anon16Fermat5p7.Part047
import Conjectures.Goldbach.Anon16Fermat5p7.Part048

namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent IsDedekindDomain
open scoped NumberField
local instance dprimeAffine : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

theorem span_of_good {x : D7Field} (hn : IsSquare (Algebra.norm ℚ x))
    (hv : ∀ v : HeightOneSpectrum (𝓞 D7Field), (70:𝓞 D7Field) ∉ v.asIdeal →
      ∃ z : D7Field, v.valuation D7Field x = v.valuation D7Field z ^ 2) :
    ∃ s : Bits, ∃ y : D7Field, x = ((rep s:𝓞 D7Field):D7Field) * y^2 := by
  apply global_span hn
  intro v
  by_cases h : (70:𝓞 D7Field) ∈ v.asIdeal
  · exact Bad.d7_bad v h x hn
  · exact hv v h


theorem affine_span {x y : ℚ} (hp : y^2 = 4*x^7 + 5^9) :
    ∃ s : Bits, ∃ z : D7Field, (x:D7Field) - u = ((rep s:𝓞 D7Field):D7Field) * z^2 := by
  apply span_of_good
  · have h := d7_norm hp
    let φ : ℚ →+* D7Field := AdjoinRoot.of (septic (5 ^ 9))
    rw [show AdjoinRoot.of (septic (5 ^ 9)) x = (x:D7Field) from by
      simpa only [Rat.cast_id] using (map_ratCast φ x)] at h
    exact ⟨(y/2),h.trans (pow_two _)⟩
  intro v hv
  have hu (a : 𝓞 D7Field) (ha : a ∣ 70) :
      v.valuation D7Field (algebraMap (𝓞 D7Field) D7Field a) = 1 :=
    (v.valuation_eq_one_iff_notMem).mpr (fun hh => hv (v.asIdeal.mem_of_dvd ha hh))
  apply d7_parity (v.valuation D7Field) (y:=(y:D7Field))
  · simpa only [map_ofNat] using hu 2 ⟨35, by ring⟩
  · simpa only [map_ofNat] using hu 5 ⟨14, by ring⟩
  · simpa only [map_ofNat] using hu 7 ⟨10, by ring⟩
  · rw [u_eq]; ring
  · exact_mod_cast hp


theorem mumford_span {A B : ℚ[X]} (hA : A.Monic) (hdiv : A ∣ septic (5^9) - B^2)
    (hv : ∀ v : HeightOneSpectrum (𝓞 D7Field), (70:𝓞 D7Field) ∉ v.asIdeal →
      ∃ z : D7Field, v.valuation D7Field ((-1:D7Field)^A.natDegree *
        AdjoinRoot.mk (septic (5^9)) A) = v.valuation D7Field z ^ 2) :
    ∃ s : Bits, ∃ z : D7Field, (-1:D7Field)^A.natDegree * AdjoinRoot.mk (septic (5^9)) A =
      ((rep s:𝓞 D7Field):D7Field) * z^2 := by
  apply span_of_good _ hv
  have hf : (septic (5^9)).Monic := monic_X_pow_sub_C _ (by decide)
  exact ⟨A.resultant B, (signed_norm_of_mumford hf hA (dvd_sub_comm.mp hdiv)).trans (pow_two _)⟩

end Fermat57.DSeptic
