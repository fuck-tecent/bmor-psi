import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenCorollariesFI

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset GaussianChen ArithmeticFunction
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
open scoped Classical
noncomputable section

lemma coprime_scalar {u : ℕ} {z : GaussianInt} (hc : IsCoprime z (u : GaussianInt)) :
    (gnorm z).Coprime u := by
  have hs : IsCoprime (star z) (u : GaussianInt) := by
    simpa only [map_natCast, starRingEnd_apply] using hc.map (starRingEnd GaussianInt)
  have hn := hc.mul_left hs
  rw [mul_star_eq_gnorm] at hn
  have hd : IsUnit ((Nat.gcd (gnorm z) u : ℕ) : GaussianInt) :=
    hn.isRelPrime (Nat.cast_dvd_cast (Nat.gcd_dvd_left _ _)) (Nat.cast_dvd_cast (Nat.gcd_dvd_right _ _))
  have hh := gnorm_unit hd
  rw [gnorm_natCast] at hh
  apply Nat.eq_one_of_dvd_one
  rw [← hh]; exact dvd_pow_self _ (by decide : 2 ≠ 0)

lemma split_norm_coprime {u : ℕ} {δ z : GaussianInt} (hd : δ ∣ (u : GaussianInt))
    (hz : IsCoprime z (u : GaussianInt)) : (gnorm δ).Coprime (gnorm z) := by
  have hn := gnorm_dvd_of_dvd hd
  rw [gnorm_natCast] at hn
  exact ((coprime_scalar hz).pow_right 2).symm.of_dvd_left hn

theorem split_gaussian {u : ℕ} (hu : u ≠ 0) {z : GaussianInt} (hz : Squarefree (gnorm z)) :
    ∃ δ ∈ gDivisors (u : GaussianInt), ∃ r : GaussianInt, IsCoprime r (u : GaussianInt) ∧ z = δ * r := by
  let g := EuclideanDomain.gcd z (u : GaussianInt)
  let δ := primary g
  have ha : Associated δ g := primary_associated g
  have hu' : (u : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hu
  have hd : δ ∣ (u : GaussianInt) := ha.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hδ : δ ≠ 0 := ne_zero_of_dvd_ne_zero hu' hd
  obtain ⟨r, hr⟩ := ha.dvd.trans (EuclideanDomain.gcd_dvd_left z (u : GaussianInt))
  obtain ⟨s, hs⟩ := hd
  have hcop : IsCoprime r s := by
    apply EuclideanDomain.gcd_isUnit_iff.mp
    apply isUnit_of_dvd_one
    have hg : δ * EuclideanDomain.gcd r s ∣ g := by
      apply EuclideanDomain.dvd_gcd
      · rw [hr]; exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_left _ _)
      · rw [hs]; exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_right _ _)
    exact (mul_dvd_mul_iff_left hδ).mp (by rw [mul_one]; exact hg.trans ha.symm.dvd)
  have hcr : IsCoprime δ r := by
    apply isCoprime_of_coprime_gnorm
    rw [hr, gnorm_mul] at hz
    exact Nat.coprime_of_squarefree_mul hz
  have hgd : g ≠ 0 := ne_zero_of_dvd_ne_zero hu' (EuclideanDomain.gcd_dvd_right _ _)
  exact ⟨δ, mem_gDivisors.mpr ⟨hu', isPrimary_primary hgd, ⟨s, hs⟩⟩,
    r, hs.symm ▸ hcr.symm.mul_right hcop, hr⟩

def muAngle (m : ℤ) (z : GaussianInt) := (moebius (gnorm z) : ℂ) * gAngCharM m z

lemma muAngle_mul {u : ℕ} {δ z : GaussianInt} (hd : δ ∣ (u : GaussianInt))
    (hz : IsCoprime z (u : GaussianInt)) (m : ℤ) :
    muAngle m (δ * z) = muAngle m δ * muAngle m z := by
  rw [muAngle, gnorm_mul, isMultiplicative_moebius.map_mul_of_coprime (split_norm_coprime hd hz),
    Int.cast_mul, gAngCharM_mul, mul_mul_mul_comm]
  rfl

lemma norm_muAngle_le (m : ℤ) (z : GaussianInt) : ‖muAngle m z‖ ≤ 1 := by
  rw [muAngle, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_gAngCharM_le_one m z)).trans ?_
  rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one

def cofactorBall (Y u : ℕ) (δ : GaussianInt) :=
  (gBallPos (Y / gnorm δ)).filter fun r => IsCoprime r (u : GaussianInt)

def parts (Y u : ℕ) := (gDivisors (u : GaussianInt)).sigma (cofactorBall Y u)

def joinParts (t : Σ _ : GaussianInt, GaussianInt) : GaussianInt := t.1 * t.2

lemma mem_parts {Y u : ℕ} {t : Σ _ : GaussianInt, GaussianInt} : t ∈ parts Y u ↔
    t.1 ∈ gDivisors (u : GaussianInt) ∧ IsCoprime t.2 (u : GaussianInt) ∧ joinParts t ∈ gBallPos Y := by
  simp only [parts, mem_sigma, cofactorBall, mem_filter, mem_gBallPos, joinParts, gnorm_mul]
  refine and_congr_right fun ht => ?_
  have hd := isPrimary_ne_zero (mem_gDivisors.mp ht).2.1
  rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff _).mpr hd), mul_comm (gnorm t.2),
    mul_ne_zero_iff, and_iff_right hd, and_comm]

lemma joinParts_inj (Y u : ℕ) : Set.InjOn joinParts (parts Y u) := by
  rintro ⟨δ, r⟩ ht ⟨γ, s⟩ ht' he
  obtain ⟨hd, hr, _⟩ := mem_parts.mp ht
  obtain ⟨hg, hs, _⟩ := mem_parts.mp ht'
  obtain ⟨_, hδ, hd⟩ := mem_gDivisors.mp hd
  obtain ⟨_, hγ, hg⟩ := mem_gDivisors.mp hg
  change δ * r = γ * s at he
  have hdg : δ ∣ γ := (hs.of_isCoprime_of_dvd_right hd).symm.dvd_of_dvd_mul_right
    (he ▸ (dvd_mul_right δ r))
  have hgd : γ ∣ δ := (hr.of_isCoprime_of_dvd_right hg).symm.dvd_of_dvd_mul_right
    (he.symm ▸ (dvd_mul_right γ s))
  have hδγ : δ = γ := primary_unique hδ hγ (associated_of_dvd_dvd hdg hgd)
  subst γ
  exact congrArg (Sigma.mk δ) (mul_left_cancel₀ (isPrimary_ne_zero hδ) he)

theorem muAngle_decompose {u : ℕ} (hu : u ≠ 0) (Y : ℕ) (m : ℤ) (f : GaussianInt → ℂ) :
    ∑ z ∈ gBallPos Y, muAngle m z * f z = ∑ δ ∈ gDivisors (u : GaussianInt),
      muAngle m δ * ∑ r ∈ cofactorBall Y u δ, muAngle m r * f (δ * r) := by
  let S := (parts Y u).image joinParts
  have hs : S ⊆ gBallPos Y := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    exact (mem_parts.mp ht).2.2
  calc
    _ = ∑ z ∈ S, muAngle m z * f z := by
      symm
      refine sum_subset hs fun z hz hn => ?_
      have hsf : ¬ Squarefree (gnorm z) := by
        intro hsf
        obtain ⟨δ, hd, r, hr, he⟩ := split_gaussian hu hsf
        rw [he] at hz
        exact hn (mem_image.mpr ⟨⟨δ, r⟩, mem_parts.mpr ⟨hd, hr, hz⟩, he.symm⟩)
      simp [muAngle, moebius_eq_zero_of_not_squarefree hsf]
    _ = _ := by
      rw [show S = (parts Y u).image joinParts from rfl, sum_image (joinParts_inj Y u), parts, sum_sigma]
      refine sum_congr rfl fun δ hd => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [joinParts, muAngle_mul (mem_gDivisors.mp hd).2.2 (mem_filter.mp hr).2, mul_assoc]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
