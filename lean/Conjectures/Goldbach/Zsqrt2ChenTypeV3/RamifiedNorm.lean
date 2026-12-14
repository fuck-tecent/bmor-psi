import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part006
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Ramified

/-! The unique prime of norm two is excluded on the sieve support
when the target is a multiple of the square root of two. -/

namespace RootTwoDot

open HinzVaughan HinzDivisorMoment UniqueFactorizationMonoid

private noncomputable instance : IsDomain GI :=
  QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square

private noncomputable instance : IsPrincipalIdealRing GI := HinzBridge.golden_principal_ideals

private noncomputable instance : Infinite GI := Module.Free.infinite ℤ GI

theorem normI_P₂ : normI P₂ = 2 := by
  rw [normI, card_P₂, Nat.cast_ofNat]

theorem normI_eq_two_iff {p : Ideal GI} : normI p = 2 ↔ p = P₂ := by
  rw [normI, ← card_eq_two_iff]
  exact_mod_cast Iff.rfl

theorem three_le_norm_of_ne_P₂ {p : Ideal GI} (hp : Prime p) (hne : p ≠ P₂) :
    3 ≤ normI p := by
  have h0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr
    (fun h => hp.not_isUnit (Ideal.isUnit_iff.mpr h))
  have h2 : Ideal.absNorm p ≠ 2 := by
    rw [Ideal.absNorm_eq_natCard]
    exact card_eq_two_iff.not.mpr hne
  rw [normI, ← Ideal.absNorm_eq_natCard]
  exact_mod_cast (show 3 ≤ Ideal.absNorm p by omega)

def Safe (z : GI) : Prop := ∀ p : Ideal GI, Prime p → normI p = 2 → p ∣ prin z

theorem safe_iff_P₂_dvd {z : GI} : Safe z ↔ P₂ ∣ prin z := by
  refine ⟨fun h => h P₂ prime_P₂ normI_P₂, ?_⟩
  intro h p _ hp
  exact (normI_eq_two_iff.mp hp).symm ▸ h

theorem safe_iff_dvd {z : GI} : Safe z ↔ (⟨-1,1⟩ : GI) ∣ z := by
  rw [safe_iff_P₂_dvd, Ideal.dvd_iff_le, prin, Ideal.span_singleton_le_iff_mem,
    P₂, Ideal.mem_span_singleton]

theorem safe_of_dvd {z : GI} (hz : (⟨-1,1⟩ : GI) ∣ z) : Safe z := safe_iff_dvd.mpr hz

theorem Safe.congr {z w : GI} (h : Safe z) (he : prin w = prin z) : Safe w := by
  rw [safe_iff_P₂_dvd, he]
  exact safe_iff_P₂_dvd.mp h

theorem Safe.three_le_norm {z : GI} (h : Safe z) {p : Ideal GI} (hp : Prime p)
    (hnd : ¬ p ∣ prin z) : 3 ≤ normI p :=
  three_le_norm_of_ne_P₂ hp (fun he => hnd (h p hp (normI_eq_two_iff.mpr he)))

theorem Safe.three_le_norm_of_dvd {z : GI} (h : Safe z) {a p : Ideal GI}
    (hc : IsCoprime a (prin z)) (hp : Prime p) (hd : p ∣ a) : 3 ≤ normI p := by
  apply h.three_le_norm hp
  intro hz
  have ht := sup_le (Ideal.dvd_iff_le.mp hd) (Ideal.dvd_iff_le.mp hz)
  rw [Ideal.isCoprime_iff_sup_eq.mp hc] at ht
  exact (Ideal.isPrime_of_prime hp).ne_top (top_le_iff.mp ht)

theorem Safe.three_le_norm_of_factor {z : GI} (h : Safe z) {a p : Ideal GI}
    (hc : IsCoprime a (prin z)) (hp : p ∈ normalizedFactors a) : 3 ≤ normI p :=
  h.three_le_norm_of_dvd hc (prime_of_normalized_factor _ hp) (dvd_of_mem_normalizedFactors hp)

end RootTwoDot
