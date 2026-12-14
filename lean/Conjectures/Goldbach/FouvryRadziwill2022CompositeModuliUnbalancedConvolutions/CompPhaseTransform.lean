import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs

open Finset BigOperators

namespace FouvryRadziwillComp

private lemma gcdInfty_isSmoothOver {k m : ℕ} (hm : 1 ≤ m) :
    FouvryRadziwill.IsSmoothOver k (BettinChandee.gcdInfty k m) := by
  intro p hp hpd
  have hm0 : m ≠ 0 := by omega
  unfold BettinChandee.gcdInfty at hpd
  rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)] at hpd
  obtain ⟨q, hqmem, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd
  have hqf := Finset.mem_filter.mp hqmem
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  rw [hpeq]
  exact hqf.2

private lemma coprime_of_isSmoothOver {a b m : ℕ}
    (hsm : FouvryRadziwill.IsSmoothOver b m) (hcop : Nat.Coprime a b) :
    Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpdvd.trans (Nat.gcd_dvd_left a m)
  have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_right a m)
  have hpb : p ∣ b := hsm p hp hpm
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

private lemma gcdInfty_eq_self_of_isSmoothOver {d m : ℕ} (hm : 1 ≤ m)
    (hsm : FouvryRadziwill.IsSmoothOver d m) :
    BettinChandee.gcdInfty d m = m := by
  have hm0 : m ≠ 0 := by omega
  unfold BettinChandee.gcdInfty
  rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)]
  have hfilt : m.primeFactors.filter (fun p => p ∣ d) = m.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    exact hsm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  rw [hfilt]
  simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm0

private lemma div_qGcd_left_pos {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) :
    1 ≤ q₁ / qGcd q₁ q₂ := by
  have hδ : 1 ≤ qGcd q₁ q₂ := Nat.gcd_pos_of_pos_left q₂ (by omega)
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q₁ q₂)) hδ

private lemma div_qGcd_right_pos {q₁ q₂ : ℕ} (hq₂ : 1 ≤ q₂) :
    1 ≤ q₂ / qGcd q₁ q₂ := by
  have hδ : 1 ≤ qGcd q₁ q₂ := Nat.gcd_pos_of_pos_right q₁ (by omega)
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right q₁ q₂)) hδ

theorem q1_eq_decomp {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    q₁ = qGcd q₁ q₂ * qSmooth1 q₁ q₂ * qPrime1 q₁ q₂ := by
  have _ := hq₁
  have _ := hq₂
  unfold qPrime1 qSmooth1 qGcd
  rw [mul_assoc, BettinChandee.gcdInfty_mul_div, Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)]

theorem q2_eq_decomp {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    q₂ = qGcd q₁ q₂ * qSmooth2 q₁ q₂ * qPrime2 q₁ q₂ := by
  have _ := hq₁
  have _ := hq₂
  unfold qPrime2 qSmooth2 qGcd
  rw [mul_assoc, BettinChandee.gcdInfty_mul_div, Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)]

theorem q_decomp_pos {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    1 ≤ qGcd q₁ q₂ ∧ 1 ≤ qSmooth1 q₁ q₂ ∧ 1 ≤ qSmooth2 q₁ q₂ ∧
    1 ≤ qPrime1 q₁ q₂ ∧ 1 ≤ qPrime2 q₁ q₂ ∧ 1 ≤ qGamma q₁ q₂ := by
  have hδ : 1 ≤ qGcd q₁ q₂ := Nat.gcd_pos_of_pos_left q₂ (by omega)
  have hq1div : 1 ≤ q₁ / qGcd q₁ q₂ := div_qGcd_left_pos hq₁
  have hq2div : 1 ≤ q₂ / qGcd q₁ q₂ := div_qGcd_right_pos hq₂
  have hδ₁ : 1 ≤ qSmooth1 q₁ q₂ := BettinChandee.gcdInfty_pos hq1div
  have hδ₂ : 1 ≤ qSmooth2 q₁ q₂ := BettinChandee.gcdInfty_pos hq2div
  have hk₁ : 1 ≤ qPrime1 q₁ q₂ :=
    Nat.div_pos (Nat.le_of_dvd hq1div (BettinChandee.gcdInfty_dvd _ _)) hδ₁
  have hk₂ : 1 ≤ qPrime2 q₁ q₂ :=
    Nat.div_pos (Nat.le_of_dvd hq2div (BettinChandee.gcdInfty_dvd _ _)) hδ₂
  have hγ : 1 ≤ qGamma q₁ q₂ := Nat.mul_pos (Nat.mul_pos hδ hδ₁) hδ₂
  exact ⟨hδ, hδ₁, hδ₂, hk₁, hk₂, hγ⟩

theorem qSmooth_isSmooth {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    FouvryRadziwill.IsSmoothOver (qGcd q₁ q₂) (qSmooth1 q₁ q₂) ∧
    FouvryRadziwill.IsSmoothOver (qGcd q₁ q₂) (qSmooth2 q₁ q₂) :=
  ⟨gcdInfty_isSmoothOver (div_qGcd_left_pos hq₁),
   gcdInfty_isSmoothOver (div_qGcd_right_pos hq₂)⟩

theorem q_decomp_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    Nat.Coprime (qSmooth1 q₁ q₂) (qSmooth2 q₁ q₂) ∧
    Nat.Coprime (qPrime1 q₁ q₂) (qPrime2 q₁ q₂) ∧
    Nat.Coprime (qPrime1 q₁ q₂) (qGamma q₁ q₂) ∧
    Nat.Coprime (qPrime2 q₁ q₂) (qGamma q₁ q₂) ∧
    Nat.Coprime (qPrime1 q₁ q₂ * qPrime2 q₁ q₂) (qGamma q₁ q₂) := by
  have hδ : 1 ≤ qGcd q₁ q₂ := (q_decomp_pos hq₁ hq₂).1
  have hq1div : 1 ≤ q₁ / qGcd q₁ q₂ := div_qGcd_left_pos hq₁
  have hq2div : 1 ≤ q₂ / qGcd q₁ q₂ := div_qGcd_right_pos hq₂
  have hsm := qSmooth_isSmooth hq₁ hq₂
  have hcop_div : Nat.Coprime (q₁ / qGcd q₁ q₂) (q₂ / qGcd q₁ q₂) :=
    Nat.coprime_div_gcd_div_gcd hδ
  have hsm12 : Nat.Coprime (qSmooth1 q₁ q₂) (qSmooth2 q₁ q₂) :=
    (hcop_div.coprime_dvd_left (BettinChandee.gcdInfty_dvd _ _)).coprime_dvd_right
      (BettinChandee.gcdInfty_dvd _ _)
  have hpr12 : Nat.Coprime (qPrime1 q₁ q₂) (qPrime2 q₁ q₂) :=
    (hcop_div.coprime_dvd_left (Nat.div_dvd_of_dvd (BettinChandee.gcdInfty_dvd _ _))).coprime_dvd_right
      (Nat.div_dvd_of_dvd (BettinChandee.gcdInfty_dvd _ _))
  have hk1_d : Nat.Coprime (qPrime1 q₁ q₂) (qGcd q₁ q₂) :=
    (BettinChandee.coprime_div_gcdInfty hδ hq1div).symm
  have hk1_s1 : Nat.Coprime (qPrime1 q₁ q₂) (qSmooth1 q₁ q₂) :=
    coprime_of_isSmoothOver hsm.1 hk1_d
  have hk1_s2 : Nat.Coprime (qPrime1 q₁ q₂) (qSmooth2 q₁ q₂) :=
    coprime_of_isSmoothOver hsm.2 hk1_d
  have hk1_g : Nat.Coprime (qPrime1 q₁ q₂) (qGamma q₁ q₂) :=
    (hk1_d.mul_right hk1_s1).mul_right hk1_s2
  have hk2_d : Nat.Coprime (qPrime2 q₁ q₂) (qGcd q₁ q₂) :=
    (BettinChandee.coprime_div_gcdInfty hδ hq2div).symm
  have hk2_s1 : Nat.Coprime (qPrime2 q₁ q₂) (qSmooth1 q₁ q₂) :=
    coprime_of_isSmoothOver hsm.1 hk2_d
  have hk2_s2 : Nat.Coprime (qPrime2 q₁ q₂) (qSmooth2 q₁ q₂) :=
    coprime_of_isSmoothOver hsm.2 hk2_d
  have hk2_g : Nat.Coprime (qPrime2 q₁ q₂) (qGamma q₁ q₂) :=
    (hk2_d.mul_right hk2_s1).mul_right hk2_s2
  exact ⟨hsm12, hpr12, hk1_g, hk2_g, hk1_g.mul_left hk2_g⟩

theorem lcm_q1_q2_eq {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    Nat.lcm q₁ q₂ = qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ := by
  have hδ : 0 < qGcd q₁ q₂ := (q_decomp_pos hq₁ hq₂).1
  apply Nat.eq_of_mul_eq_mul_left hδ
  have h1 := q1_eq_decomp hq₁ hq₂
  have h2 := q2_eq_decomp hq₁ hq₂
  calc
    qGcd q₁ q₂ * Nat.lcm q₁ q₂ = q₁ * q₂ := Nat.gcd_mul_lcm q₁ q₂
    _ = (qGcd q₁ q₂ * qSmooth1 q₁ q₂ * qPrime1 q₁ q₂) *
        (qGcd q₁ q₂ * qSmooth2 q₁ q₂ * qPrime2 q₁ q₂) := congrArg₂ (· * ·) h1 h2
    _ = qGcd q₁ q₂ * (qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂) := by
        unfold qGamma; ring

theorem q_decomp_unique {δ δ₁ δ₂ k'₁ k'₂ : ℕ}
    (hδ : 1 ≤ δ) (hδ₁ : 1 ≤ δ₁) (hδ₂ : 1 ≤ δ₂) (hk₁ : 1 ≤ k'₁) (hk₂ : 1 ≤ k'₂)
    (hs1 : FouvryRadziwill.IsSmoothOver δ δ₁) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hc12 : Nat.Coprime (δ₁ * k'₁) (δ₂ * k'₂))
    (hc1g : Nat.Coprime k'₁ δ) (hc2g : Nat.Coprime k'₂ δ) :
    qGcd (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ ∧
    qSmooth1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ₁ ∧
    qSmooth2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ₂ ∧
    qPrime1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = k'₁ ∧
    qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = k'₂ := by
  have hgcd : qGcd (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ := by
    unfold qGcd
    rw [mul_assoc, mul_assoc, Nat.gcd_mul_left, hc12.gcd_eq_one, mul_one]
  have hdiv1 : (δ * δ₁ * k'₁) / qGcd (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ₁ * k'₁ := by
    rw [hgcd, mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < δ)]
  have hdiv2 : (δ * δ₂ * k'₂) / qGcd (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ₂ * k'₂ := by
    rw [hgcd, mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < δ)]
  have hsm1 : qSmooth1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ₁ := by
    unfold qSmooth1
    rw [hdiv1, hgcd, BettinChandee.gcdInfty_mul hδ₁ hk₁,
      gcdInfty_eq_self_of_isSmoothOver hδ₁ hs1,
      BettinChandee.gcdInfty_eq_one_of_coprime hk₁ hc1g.symm, mul_one]
  have hsm2 : qSmooth2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ₂ := by
    unfold qSmooth2
    rw [hdiv2, hgcd, BettinChandee.gcdInfty_mul hδ₂ hk₂,
      gcdInfty_eq_self_of_isSmoothOver hδ₂ hs2,
      BettinChandee.gcdInfty_eq_one_of_coprime hk₂ hc2g.symm, mul_one]
  have hpr1 : qPrime1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = k'₁ := by
    unfold qPrime1
    rw [hdiv1, hsm1, Nat.mul_div_cancel_left _ (by omega : 0 < δ₁)]
  have hpr2 : qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = k'₂ := by
    unfold qPrime2
    rw [hdiv2, hsm2, Nat.mul_div_cancel_left _ (by omega : 0 < δ₂)]
  exact ⟨hgcd, hsm1, hsm2, hpr1, hpr2⟩

private lemma int_modEq_invVal_mul {m n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    ((m : ℤ) * (BettinChandee.invVal m n : ℤ)) ≡ 1 [ZMOD (n : ℤ)] := by
  have h := BettinChandee.invVal_mul_modEq hn hcop
  exact_mod_cast h

private lemma int_modEq_mul_iff_and {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (x y : ℤ) :
    (x ≡ y [ZMOD (q₁ : ℤ)] ∧ x ≡ y [ZMOD (q₂ : ℤ)]) ↔
      x ≡ y [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Nat.cast_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact hcop.isCoprime.mul_dvd h1 h2
  · intro h
    exact ⟨(dvd_mul_right (q₁ : ℤ) (q₂ : ℤ)).trans h, (dvd_mul_left (q₂ : ℤ) (q₁ : ℤ)).trans h⟩

private lemma int_modEq_gamma_iff {δ δ₁ δ₂ : ℕ} (hδ : 1 ≤ δ) (hc12 : Nat.Coprime δ₁ δ₂)
    (x y : ℤ) :
    (x ≡ y [ZMOD ((δ * δ₁ : ℕ) : ℤ)] ∧ x ≡ y [ZMOD ((δ * δ₂ : ℕ) : ℤ)]) ↔
      x ≡ y [ZMOD ((δ * δ₁ * δ₂ : ℕ) : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Nat.cast_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hδ0 : (δ : ℤ) ≠ 0 := by omega
    obtain ⟨t, ht⟩ := (dvd_mul_right (δ : ℤ) (δ₁ : ℤ)).trans h1
    rw [ht] at h1 h2
    have hd1 : (δ₁ : ℤ) ∣ t := (mul_dvd_mul_iff_left hδ0).mp h1
    have hd2 : (δ₂ : ℤ) ∣ t := (mul_dvd_mul_iff_left hδ0).mp h2
    have hd12 : (δ₁ : ℤ) * (δ₂ : ℤ) ∣ t := hc12.isCoprime.mul_dvd hd1 hd2
    rw [ht, mul_assoc]
    exact mul_dvd_mul_left (δ : ℤ) hd12
  · intro h
    refine ⟨(dvd_mul_right ((δ : ℤ) * (δ₁ : ℤ)) (δ₂ : ℤ)).trans h, ?_⟩
    have hdvd : (δ : ℤ) * (δ₂ : ℤ) ∣ (δ : ℤ) * (δ₁ : ℤ) * (δ₂ : ℤ) :=
      ⟨(δ₁ : ℤ), by ring⟩
    exact hdvd.trans h

theorem crtGammaSol_congr {δ δ₁ δ₂ n₁ n₂ n₁' n₂' : ℕ}
    (h1 : n₁ % (δ * δ₁) = n₁' % (δ * δ₁))
    (h2 : n₂ % (δ * δ₂) = n₂' % (δ * δ₂)) :
    crtGammaSol δ δ₁ δ₂ n₁ n₂ = crtGammaSol δ δ₁ δ₂ n₁' n₂' := by
  unfold crtGammaSol
  simp only [h1, h2]

theorem crtGammaSol_spec {δ δ₁ δ₂ n₁ n₂ : ℕ}
    (hδ : 1 ≤ δ) (hδ₁ : 1 ≤ δ₁) (hδ₂ : 1 ≤ δ₂)
    (hc12 : Nat.Coprime δ₁ δ₂)
    (hcn1 : Nat.Coprime n₁ (δ * δ₁)) (hcn2 : Nat.Coprime n₂ (δ * δ₂))
    (hmod : n₁ % δ = n₂ % δ) :
    (crtGammaSol δ δ₁ δ₂ n₁ n₂ * (n₁ : ℤ)) ≡ 1 [ZMOD ((δ * δ₁ : ℕ) : ℤ)] ∧
    (crtGammaSol δ δ₁ δ₂ n₁ n₂ * (n₂ : ℤ)) ≡ 1 [ZMOD ((δ * δ₂ : ℕ) : ℤ)] := by
  let u₁ : ℤ := (BettinChandee.invVal (n₁ % (δ * δ₁)) (δ * δ₁) : ℤ)
  let u₂ : ℤ := (BettinChandee.invVal (n₂ % (δ * δ₂)) (δ * δ₂) : ℤ)
  let w : ℤ := (BettinChandee.invVal δ₁ δ₂ : ℤ)
  let lam0 : ℤ := u₁ + ((δ * δ₁ : ℕ) : ℤ) * w * ((u₂ - u₁) / (δ : ℤ))
  have hu1_eq : u₁ = (BettinChandee.invVal n₁ (δ * δ₁) : ℤ) := by
    dsimp [u₁]
    rw [BettinChandee.invVal_eq_of_modEq (Nat.mod_modEq n₁ (δ * δ₁))]
  have hu2_eq : u₂ = (BettinChandee.invVal n₂ (δ * δ₂) : ℤ) := by
    dsimp [u₂]
    rw [BettinChandee.invVal_eq_of_modEq (Nat.mod_modEq n₂ (δ * δ₂))]
  have hu1_mul : u₁ * (n₁ : ℤ) ≡ 1 [ZMOD ((δ * δ₁ : ℕ) : ℤ)] := by
    rw [hu1_eq, mul_comm _ (n₁ : ℤ)]
    exact int_modEq_invVal_mul (Nat.mul_pos hδ hδ₁) hcn1
  have hu2_mul : u₂ * (n₂ : ℤ) ≡ 1 [ZMOD ((δ * δ₂ : ℕ) : ℤ)] := by
    rw [hu2_eq, mul_comm _ (n₂ : ℤ)]
    exact int_modEq_invVal_mul (Nat.mul_pos hδ hδ₂) hcn2
  have hmod_n : (n₁ : ℤ) ≡ (n₂ : ℤ) [ZMOD (δ : ℤ)] := by
    have hnat : n₁ ≡ n₂ [MOD δ] := hmod
    exact_mod_cast hnat
  have hδ_dvd_sub : (δ : ℤ) ∣ (u₂ - u₁) := by
    have h1 : u₁ * (n₁ : ℤ) ≡ 1 [ZMOD (δ : ℤ)] :=
      hu1_mul.of_dvd (by rw [Nat.cast_mul]; exact dvd_mul_right _ _)
    have h2 : u₂ * (n₂ : ℤ) ≡ 1 [ZMOD (δ : ℤ)] :=
      hu2_mul.of_dvd (by rw [Nat.cast_mul]; exact dvd_mul_right _ _)
    have h2' : u₂ * (n₁ : ℤ) ≡ 1 [ZMOD (δ : ℤ)] :=
      (Int.ModEq.mul_left u₂ hmod_n).trans h2
    have h12 : u₁ * (n₁ : ℤ) ≡ u₂ * (n₁ : ℤ) [ZMOD (δ : ℤ)] := h1.trans h2'.symm
    have hdvd : (δ : ℤ) ∣ (n₁ : ℤ) * (u₂ - u₁) := by
      have h := Int.modEq_iff_dvd.mp h12
      have heq : u₂ * (n₁ : ℤ) - u₁ * (n₁ : ℤ) = (n₁ : ℤ) * (u₂ - u₁) := by ring
      rwa [heq] at h
    have hcop_d_n1 : Nat.Coprime δ n₁ := hcn1.coprime_mul_right_right.symm
    exact hcop_d_n1.isCoprime.dvd_of_dvd_mul_left hdvd
  have hmul_div : (δ : ℤ) * ((u₂ - u₁) / (δ : ℤ)) = u₂ - u₁ :=
    Int.mul_ediv_cancel' hδ_dvd_sub
  have hlam0_1 : lam0 ≡ u₁ [ZMOD ((δ * δ₁ : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have heq : u₁ - lam0 = ((δ * δ₁ : ℕ) : ℤ) * (-(w * ((u₂ - u₁) / (δ : ℤ)))) := by
      dsimp [lam0]; ring
    rw [heq]
    exact dvd_mul_right _ _
  have hlam0_2 : lam0 ≡ u₂ [ZMOD ((δ * δ₂ : ℕ) : ℤ)] := by
    have hw : (δ₁ : ℤ) * w ≡ 1 [ZMOD (δ₂ : ℤ)] := int_modEq_invVal_mul hδ₂ hc12
    have hδ2_dvd : (δ₂ : ℤ) ∣ (1 - (δ₁ : ℤ) * w) := Int.modEq_iff_dvd.mp hw
    rw [Int.modEq_iff_dvd]
    have heq : u₂ - lam0 = (u₂ - u₁) * (1 - (δ₁ : ℤ) * w) := by
      have hsub : (δ : ℤ) * (δ₁ : ℤ) * w * ((u₂ - u₁) / (δ : ℤ)) =
          (δ₁ : ℤ) * w * ((δ : ℤ) * ((u₂ - u₁) / (δ : ℤ))) := by ring
      dsimp [lam0]
      rw [hsub, hmul_div]
      ring
    rw [heq, Nat.cast_mul]
    exact mul_dvd_mul hδ_dvd_sub hδ2_dvd
  have hmod_lam : crtGammaSol δ δ₁ δ₂ n₁ n₂ ≡ lam0 [ZMOD ((δ * δ₁ * δ₂ : ℕ) : ℤ)] := by
    change lam0 % ((δ * δ₁ * δ₂ : ℕ) : ℤ) ≡ lam0 [ZMOD ((δ * δ₁ * δ₂ : ℕ) : ℤ)]
    exact Int.mod_modEq lam0 ((δ * δ₁ * δ₂ : ℕ) : ℤ)
  have hlam_1 : crtGammaSol δ δ₁ δ₂ n₁ n₂ ≡ u₁ [ZMOD ((δ * δ₁ : ℕ) : ℤ)] := by
    have hdvd1 : ((δ * δ₁ : ℕ) : ℤ) ∣ ((δ * δ₁ * δ₂ : ℕ) : ℤ) :=
      ⟨(δ₂ : ℤ), by push_cast; ring⟩
    exact (hmod_lam.of_dvd hdvd1).trans hlam0_1
  have hlam_2 : crtGammaSol δ δ₁ δ₂ n₁ n₂ ≡ u₂ [ZMOD ((δ * δ₂ : ℕ) : ℤ)] := by
    have hdvd : ((δ * δ₂ : ℕ) : ℤ) ∣ ((δ * δ₁ * δ₂ : ℕ) : ℤ) :=
      ⟨(δ₁ : ℤ), by push_cast; ring⟩
    exact (hmod_lam.of_dvd hdvd).trans hlam0_2
  exact ⟨(Int.ModEq.mul_right (n₁ : ℤ) hlam_1).trans hu1_mul,
         (Int.ModEq.mul_right (n₂ : ℤ) hlam_2).trans hu2_mul⟩

theorem comp_exists_crt_sol {q₁ q₂ n₁ n₂ : ℕ} {a : ℤ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hcn1 : Nat.Coprime n₁ q₁) (hcn2 : Nat.Coprime n₂ q₂)
    (hmod : n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂) :
    ∃ m₀ : ℕ, m₀ < qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ ∧
      (∀ m : ℕ, (((q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)) ∧
                 ((q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))) ↔
        m % (qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂) = m₀) ∧
      ((m₀ : ℤ) ≡ a * crtGammaSol (qGcd q₁ q₂) (qSmooth1 q₁ q₂) (qSmooth2 q₁ q₂) n₁ n₂
          [ZMOD ((qGamma q₁ q₂ : ℕ) : ℤ)]) ∧
      (((m₀ : ℤ) * (n₁ : ℤ)) ≡ a [ZMOD ((qPrime1 q₁ q₂ : ℕ) : ℤ)]) ∧
      (((m₀ : ℤ) * (n₂ : ℤ)) ≡ a [ZMOD ((qPrime2 q₁ q₂ : ℕ) : ℤ)]) := by
  have _ := hn₁
  have _ := hn₂
  set δ := qGcd q₁ q₂
  set δ₁ := qSmooth1 q₁ q₂
  set δ₂ := qSmooth2 q₁ q₂
  set k'₁ := qPrime1 q₁ q₂
  set k'₂ := qPrime2 q₁ q₂
  set γ := qGamma q₁ q₂
  set L := γ * k'₁ * k'₂
  set lam := crtGammaSol δ δ₁ δ₂ n₁ n₂
  obtain ⟨hδ, hδ₁, hδ₂, hk₁, hk₂, hγ⟩ := q_decomp_pos hq₁ hq₂
  obtain ⟨hc_s12, hc_k12, hc_k1g, hc_k2g, hc_k12g⟩ := q_decomp_coprime hq₁ hq₂
  have hq1_eq : q₁ = δ * δ₁ * k'₁ := q1_eq_decomp hq₁ hq₂
  have hq2_eq : q₂ = δ * δ₂ * k'₂ := q2_eq_decomp hq₁ hq₂
  have hcn1_dd1 : Nat.Coprime n₁ (δ * δ₁) :=
    hcn1.coprime_dvd_right ⟨k'₁, hq1_eq⟩
  have hcn1_k1 : Nat.Coprime n₁ k'₁ :=
    hcn1.coprime_dvd_right ⟨δ * δ₁, by rw [hq1_eq, mul_comm]⟩
  have hcn2_dd2 : Nat.Coprime n₂ (δ * δ₂) :=
    hcn2.coprime_dvd_right ⟨k'₂, hq2_eq⟩
  have hcn2_k2 : Nat.Coprime n₂ k'₂ :=
    hcn2.coprime_dvd_right ⟨δ * δ₂, by rw [hq2_eq, mul_comm]⟩
  obtain ⟨hlam1, hlam2⟩ := crtGammaSol_spec hδ hδ₁ hδ₂ hc_s12 hcn1_dd1 hcn2_dd2 hmod
  have hc_dd1_k1 : Nat.Coprime (δ * δ₁) k'₁ :=
    (hc_k1g.coprime_dvd_right ⟨δ₂, rfl⟩).symm
  have hc_dd2_k2 : Nat.Coprime (δ * δ₂) k'₂ :=
    (hc_k2g.coprime_dvd_right ⟨δ₁, by unfold qGamma; ring⟩).symm
  have hc_gk2_k1 : Nat.Coprime (γ * k'₂) k'₁ :=
    hc_k1g.symm.mul_left hc_k12.symm
  have hc_gk1_k2 : Nat.Coprime (γ * k'₁) k'₂ :=
    hc_k2g.symm.mul_left hc_k12
  let rg : ℤ := a * lam
  let r1 : ℤ := a * (BettinChandee.invVal n₁ k'₁ : ℤ)
  let r2 : ℤ := a * (BettinChandee.invVal n₂ k'₂ : ℤ)
  let z₀ : ℤ :=
    rg * (((k'₁ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ)) +
    r1 * (((γ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₂) k'₁ : ℤ)) +
    r2 * (((γ * k'₁ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₁) k'₂ : ℤ))
  have hz₀_g : z₀ ≡ rg [ZMOD (γ : ℤ)] := by
    have h1 : rg * (((k'₁ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ)) ≡
        rg * 1 [ZMOD (γ : ℤ)] :=
      Int.ModEq.mul_left rg (int_modEq_invVal_mul hγ hc_k12g)
    have h2 : r1 * (((γ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₂) k'₁ : ℤ)) ≡
        0 [ZMOD (γ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) _) _
    have h3 : r2 * (((γ * k'₁ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₁) k'₂ : ℤ)) ≡
        0 [ZMOD (γ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) _) _
    simpa [z₀] using (h1.add h2).add h3
  have hz₀_1 : z₀ ≡ r1 [ZMOD (k'₁ : ℤ)] := by
    have h1 : rg * (((k'₁ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ)) ≡
        0 [ZMOD (k'₁ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) _) _
    have h2 : r1 * (((γ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₂) k'₁ : ℤ)) ≡
        r1 * 1 [ZMOD (k'₁ : ℤ)] :=
      Int.ModEq.mul_left r1 (int_modEq_invVal_mul hk₁ hc_gk2_k1)
    have h3 : r2 * (((γ * k'₁ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₁) k'₂ : ℤ)) ≡
        0 [ZMOD (k'₁ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) _) _
    simpa [z₀] using (h1.add h2).add h3
  have hz₀_2 : z₀ ≡ r2 [ZMOD (k'₂ : ℤ)] := by
    have h1 : rg * (((k'₁ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ)) ≡
        0 [ZMOD (k'₂ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) _) _
    have h2 : r1 * (((γ * k'₂ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₂) k'₁ : ℤ)) ≡
        0 [ZMOD (k'₂ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) _) _
    have h3 : r2 * (((γ * k'₁ : ℕ) : ℤ) * (BettinChandee.invVal (γ * k'₁) k'₂ : ℤ)) ≡
        r2 * 1 [ZMOD (k'₂ : ℤ)] :=
      Int.ModEq.mul_left r2 (int_modEq_invVal_mul hk₂ hc_gk1_k2)
    simpa [z₀] using (h1.add h2).add h3
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.mul_pos hγ hk₁) hk₂
  have hL_posZ : (0 : ℤ) < (L : ℤ) := by omega
  let m₀ : ℕ := (z₀ % (L : ℤ)).toNat
  have hm₀_nn : 0 ≤ z₀ % (L : ℤ) := Int.emod_nonneg z₀ hL_posZ.ne'
  have hm₀_cast : (m₀ : ℤ) = z₀ % (L : ℤ) := Int.toNat_of_nonneg hm₀_nn
  have hm₀_lt : m₀ < L := by
    have hlt := Int.emod_lt_of_pos z₀ hL_posZ
    rw [← hm₀_cast] at hlt
    exact_mod_cast hlt
  have hm₀_z₀ : (m₀ : ℤ) ≡ z₀ [ZMOD (L : ℤ)] := by
    rw [hm₀_cast]
    exact Int.mod_modEq z₀ (L : ℤ)
  have hm₀_g : (m₀ : ℤ) ≡ rg [ZMOD (γ : ℤ)] :=
    (hm₀_z₀.of_dvd (by change (γ : ℤ) ∣ ((γ * k'₁ * k'₂ : ℕ) : ℤ); push_cast; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans hz₀_g
  have hm₀_r1 : (m₀ : ℤ) ≡ r1 [ZMOD (k'₁ : ℤ)] :=
    (hm₀_z₀.of_dvd (by change (k'₁ : ℤ) ∣ ((γ * k'₁ * k'₂ : ℕ) : ℤ); push_cast; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans hz₀_1
  have hm₀_r2 : (m₀ : ℤ) ≡ r2 [ZMOD (k'₂ : ℤ)] :=
    (hm₀_z₀.of_dvd (by change (k'₂ : ℤ) ∣ ((γ * k'₁ * k'₂ : ℕ) : ℤ); push_cast; exact dvd_mul_left _ _)).trans hz₀_2
  have hiff_k1 : ∀ x : ℤ, x * (n₁ : ℤ) ≡ a [ZMOD (k'₁ : ℤ)] ↔ x ≡ r1 [ZMOD (k'₁ : ℤ)] := by
    intro x
    constructor
    · intro h
      have hmul := Int.ModEq.mul_right (BettinChandee.invVal n₁ k'₁ : ℤ) h
      have hinv := Int.ModEq.mul_left x (int_modEq_invVal_mul hk₁ hcn1_k1)
      rw [mul_one] at hinv
      rw [mul_assoc] at hmul
      exact hinv.symm.trans hmul
    · intro h
      have hmul := Int.ModEq.mul_right (n₁ : ℤ) h
      have hinv := Int.ModEq.mul_left a (int_modEq_invVal_mul hk₁ hcn1_k1)
      rw [mul_one] at hinv
      have hcomm : r1 * (n₁ : ℤ) = a * ((n₁ : ℤ) * (BettinChandee.invVal n₁ k'₁ : ℤ)) := by
        dsimp [r1]; ring
      rw [hcomm] at hmul
      exact hmul.trans hinv
  have hiff_k2 : ∀ x : ℤ, x * (n₂ : ℤ) ≡ a [ZMOD (k'₂ : ℤ)] ↔ x ≡ r2 [ZMOD (k'₂ : ℤ)] := by
    intro x
    constructor
    · intro h
      have hmul := Int.ModEq.mul_right (BettinChandee.invVal n₂ k'₂ : ℤ) h
      have hinv := Int.ModEq.mul_left x (int_modEq_invVal_mul hk₂ hcn2_k2)
      rw [mul_one] at hinv
      rw [mul_assoc] at hmul
      exact hinv.symm.trans hmul
    · intro h
      have hmul := Int.ModEq.mul_right (n₂ : ℤ) h
      have hinv := Int.ModEq.mul_left a (int_modEq_invVal_mul hk₂ hcn2_k2)
      rw [mul_one] at hinv
      have hcomm : r2 * (n₂ : ℤ) = a * ((n₂ : ℤ) * (BettinChandee.invVal n₂ k'₂ : ℤ)) := by
        dsimp [r2]; ring
      rw [hcomm] at hmul
      exact hmul.trans hinv
  have hiff_dd1 : ∀ x : ℤ,
      x * (n₁ : ℤ) ≡ a [ZMOD ((δ * δ₁ : ℕ) : ℤ)] ↔ x ≡ rg [ZMOD ((δ * δ₁ : ℕ) : ℤ)] := by
    intro x
    constructor
    · intro h
      have hmul := Int.ModEq.mul_right lam h
      have hinv := Int.ModEq.mul_left x hlam1
      rw [mul_one] at hinv
      have hcomm : x * (n₁ : ℤ) * lam = x * (lam * (n₁ : ℤ)) := by ring
      rw [hcomm] at hmul
      exact hinv.symm.trans hmul
    · intro h
      have hmul := Int.ModEq.mul_right (n₁ : ℤ) h
      have hinv := Int.ModEq.mul_left a hlam1
      rw [mul_one] at hinv
      have hcomm : rg * (n₁ : ℤ) = a * (lam * (n₁ : ℤ)) := by dsimp [rg]; ring
      rw [hcomm] at hmul
      exact hmul.trans hinv
  have hiff_dd2 : ∀ x : ℤ,
      x * (n₂ : ℤ) ≡ a [ZMOD ((δ * δ₂ : ℕ) : ℤ)] ↔ x ≡ rg [ZMOD ((δ * δ₂ : ℕ) : ℤ)] := by
    intro x
    constructor
    · intro h
      have hmul := Int.ModEq.mul_right lam h
      have hinv := Int.ModEq.mul_left x hlam2
      rw [mul_one] at hinv
      have hcomm : x * (n₂ : ℤ) * lam = x * (lam * (n₂ : ℤ)) := by ring
      rw [hcomm] at hmul
      exact hinv.symm.trans hmul
    · intro h
      have hmul := Int.ModEq.mul_right (n₂ : ℤ) h
      have hinv := Int.ModEq.mul_left a hlam2
      rw [mul_one] at hinv
      have hcomm : rg * (n₂ : ℤ) = a * (lam * (n₂ : ℤ)) := by dsimp [rg]; ring
      rw [hcomm] at hmul
      exact hmul.trans hinv
  refine ⟨m₀, hm₀_lt, ?_, hm₀_g, (hiff_k1 (m₀ : ℤ)).mpr hm₀_r1, (hiff_k2 (m₀ : ℤ)).mpr hm₀_r2⟩
  intro m
  have h1_iff : ((q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)) ↔
      ((m : ℤ) * (n₁ : ℤ) ≡ a [ZMOD ((δ * δ₁ : ℕ) : ℤ)] ∧
       (m : ℤ) * (n₁ : ℤ) ≡ a [ZMOD (k'₁ : ℤ)]) := by
    rw [hq1_eq, Nat.cast_mul, ← Int.modEq_iff_dvd]
    exact ⟨fun h => (int_modEq_mul_iff_and hc_dd1_k1 _ _).mpr h.symm,
      fun h => ((int_modEq_mul_iff_and hc_dd1_k1 _ _).mp h).symm⟩
  have h2_iff : ((q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) ↔
      ((m : ℤ) * (n₂ : ℤ) ≡ a [ZMOD ((δ * δ₂ : ℕ) : ℤ)] ∧
       (m : ℤ) * (n₂ : ℤ) ≡ a [ZMOD (k'₂ : ℤ)]) := by
    rw [hq2_eq, Nat.cast_mul, ← Int.modEq_iff_dvd]
    exact ⟨fun h => (int_modEq_mul_iff_and hc_dd2_k2 _ _).mpr h.symm,
      fun h => ((int_modEq_mul_iff_and hc_dd2_k2 _ _).mp h).symm⟩
  have hmod_iff : m % L = m₀ ↔ (m : ℤ) ≡ (m₀ : ℤ) [ZMOD (L : ℤ)] := by
    rw [Int.natCast_modEq_iff]
    change m % L = m₀ ↔ m % L = m₀ % L
    rw [Nat.mod_eq_of_lt hm₀_lt]
  rw [h1_iff, h2_iff, hiff_dd1, hiff_k1, hiff_dd2, hiff_k2, hmod_iff]
  change (((m : ℤ) ≡ rg [ZMOD ((δ * δ₁ : ℕ) : ℤ)] ∧ (m : ℤ) ≡ r1 [ZMOD (k'₁ : ℤ)]) ∧
          ((m : ℤ) ≡ rg [ZMOD ((δ * δ₂ : ℕ) : ℤ)] ∧ (m : ℤ) ≡ r2 [ZMOD (k'₂ : ℤ)])) ↔
    (m : ℤ) ≡ (m₀ : ℤ) [ZMOD ((γ * k'₁ * k'₂ : ℕ) : ℤ)]
  rw [← int_modEq_mul_iff_and hc_gk1_k2, ← int_modEq_mul_iff_and hc_k1g.symm]
  constructor
  · rintro ⟨⟨hg1, hk1⟩, ⟨hg2, hk2⟩⟩
    have hg : (m : ℤ) ≡ rg [ZMOD (γ : ℤ)] :=
      (int_modEq_gamma_iff hδ hc_s12 (m : ℤ) rg).mp ⟨hg1, hg2⟩
    exact ⟨⟨hg.trans hm₀_g.symm, hk1.trans hm₀_r1.symm⟩, hk2.trans hm₀_r2.symm⟩
  · rintro ⟨⟨hg, hk1⟩, hk2⟩
    have hgg : (m : ℤ) ≡ rg [ZMOD (γ : ℤ)] := hg.trans hm₀_g
    obtain ⟨hg1, hg2⟩ := (int_modEq_gamma_iff hδ hc_s12 (m : ℤ) rg).mpr hgg
    exact ⟨⟨hg1, hk1.trans hm₀_r1⟩, ⟨hg2, hk2.trans hm₀_r2⟩⟩

theorem comp_coprime_pairs {q₁ q₂ n₁ n₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hcn1 : Nat.Coprime n₁ q₁) (hcn2 : Nat.Coprime n₂ q₂) :
    Nat.Coprime (qGamma q₁ q₂) (FouvryRadziwill.nPrime1 n₁ n₂) ∧
    Nat.Coprime (qGamma q₁ q₂) (qPrime2 q₁ q₂) ∧
    Nat.Coprime (FouvryRadziwill.nGcd n₁ n₂) (FouvryRadziwill.nPrime1 n₁ n₂) ∧
    Nat.Coprime (FouvryRadziwill.nSmooth n₁ n₂) (FouvryRadziwill.nPrime1 n₁ n₂) ∧
    Nat.Coprime (FouvryRadziwill.nGcd n₁ n₂) (qPrime2 q₁ q₂) ∧
    Nat.Coprime (FouvryRadziwill.nSmooth n₁ n₂) (qPrime2 q₁ q₂) ∧
    Nat.Coprime (FouvryRadziwill.nRed2 n₁ n₂) (FouvryRadziwill.nPrime1 n₁ n₂) ∧
    Nat.Coprime (FouvryRadziwill.nRed2 n₁ n₂) (qPrime2 q₁ q₂) ∧
    Nat.Coprime (qPrime1 q₁ q₂) (FouvryRadziwill.nPrime1 n₁ n₂) ∧
    Nat.Coprime (qPrime1 q₁ q₂) (qPrime2 q₁ q₂) ∧
    Nat.Coprime
      (qGamma q₁ q₂ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
        FouvryRadziwill.nRed2 n₁ n₂ * qPrime1 q₁ q₂)
      (FouvryRadziwill.nPrime1 n₁ n₂ * qPrime2 q₁ q₂) ∧
    Nat.Coprime
      (FouvryRadziwill.nPrime1 n₁ n₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂)
      (qGamma q₁ q₂ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂) := by
  have _ := hn₂
  set δ := qGcd q₁ q₂
  set δ₁ := qSmooth1 q₁ q₂
  set δ₂ := qSmooth2 q₁ q₂
  set k'₁ := qPrime1 q₁ q₂
  set k'₂ := qPrime2 q₁ q₂
  set γ := qGamma q₁ q₂
  set d := FouvryRadziwill.nGcd n₁ n₂
  set d₁ := FouvryRadziwill.nSmooth n₁ n₂
  set ν'₁ := FouvryRadziwill.nPrime1 n₁ n₂
  set ν₂ := FouvryRadziwill.nRed2 n₁ n₂
  have hq1_eq : q₁ = δ * δ₁ * k'₁ := q1_eq_decomp hq₁ hq₂
  have hq2_eq : q₂ = δ * δ₂ * k'₂ := q2_eq_decomp hq₁ hq₂
  have hn1_eq : n₁ = d * d₁ * ν'₁ := FouvryRadziwill.n1_eq_decomp hn₁
  have hn2_eq : n₂ = d * ν₂ := FouvryRadziwill.n2_eq_decomp
  obtain ⟨_, hc_k12, hc_k1g, hc_k2g, _⟩ := q_decomp_coprime hq₁ hq₂
  have hsm_q := qSmooth_isSmooth hq₁ hq₂
  have hcn1_δ : Nat.Coprime n₁ δ :=
    hcn1.coprime_dvd_right ⟨δ₁ * k'₁, by rw [hq1_eq]; ring⟩
  have hcn1_δ₁ : Nat.Coprime n₁ δ₁ :=
    hcn1.coprime_dvd_right ⟨δ * k'₁, by rw [hq1_eq]; ring⟩
  have hcn1_δ₂ : Nat.Coprime n₁ δ₂ := coprime_of_isSmoothOver hsm_q.2 hcn1_δ
  have hcn1_γ : Nat.Coprime n₁ γ := (hcn1_δ.mul_right hcn1_δ₁).mul_right hcn1_δ₂
  have hcn1_k1 : Nat.Coprime n₁ k'₁ :=
    hcn1.coprime_dvd_right ⟨δ * δ₁, by rw [hq1_eq]; ring⟩
  have hγ_d : Nat.Coprime γ d :=
    (hcn1_γ.coprime_dvd_left ⟨d₁ * ν'₁, by rw [hn1_eq]; ring⟩).symm
  have hγ_d1 : Nat.Coprime γ d₁ :=
    (hcn1_γ.coprime_dvd_left ⟨d * ν'₁, by rw [hn1_eq]; ring⟩).symm
  have hγ_nu1 : Nat.Coprime γ ν'₁ :=
    (hcn1_γ.coprime_dvd_left ⟨d * d₁, by rw [hn1_eq]; ring⟩).symm
  have hk1_d : Nat.Coprime k'₁ d :=
    (hcn1_k1.coprime_dvd_left ⟨d₁ * ν'₁, by rw [hn1_eq]; ring⟩).symm
  have hk1_d1 : Nat.Coprime k'₁ d₁ :=
    (hcn1_k1.coprime_dvd_left ⟨d * ν'₁, by rw [hn1_eq]; ring⟩).symm
  have hk1_nu1 : Nat.Coprime k'₁ ν'₁ :=
    (hcn1_k1.coprime_dvd_left ⟨d * d₁, by rw [hn1_eq]; ring⟩).symm
  have hγ_k2 : Nat.Coprime γ k'₂ := hc_k2g.symm
  have hd_nu1 : Nat.Coprime d ν'₁ := (FouvryRadziwill.nPrime1_coprime_nGcd hn₁).symm
  have hd1_nu1 : Nat.Coprime d₁ ν'₁ := (FouvryRadziwill.nPrime1_coprime_nSmooth hn₁).symm
  have hnu2_nu1 : Nat.Coprime ν₂ ν'₁ := (FouvryRadziwill.nPrime1_coprime_nRed2 hn₁).symm
  have hcn2_k2 : Nat.Coprime n₂ k'₂ :=
    hcn2.coprime_dvd_right ⟨δ * δ₂, by rw [hq2_eq]; ring⟩
  have hd_k2 : Nat.Coprime d k'₂ :=
    hcn2_k2.coprime_dvd_left ⟨ν₂, hn2_eq⟩
  have hnu2_k2 : Nat.Coprime ν₂ k'₂ :=
    hcn2_k2.coprime_dvd_left ⟨d, by rw [hn2_eq]; ring⟩
  have hd1_isSmooth : FouvryRadziwill.IsSmoothOver d d₁ :=
    fun p hp hpd => FouvryRadziwill.nSmooth_prime_dvd hn₁ hp hpd
  have hd1_k2 : Nat.Coprime d₁ k'₂ :=
    (coprime_of_isSmoothOver hd1_isSmooth hd_k2.symm).symm
  have hbig1 : Nat.Coprime (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) := by
    have hL1 : Nat.Coprime (γ * d * d₁ * ν₂ * k'₁) ν'₁ :=
      (((hγ_nu1.mul_left hd_nu1).mul_left hd1_nu1).mul_left hnu2_nu1).mul_left hk1_nu1
    have hL2 : Nat.Coprime (γ * d * d₁ * ν₂ * k'₁) k'₂ :=
      (((hγ_k2.mul_left hd_k2).mul_left hd1_k2).mul_left hnu2_k2).mul_left hc_k12
    exact hL1.mul_right hL2
  have hbig2 : Nat.Coprime (ν'₁ * k'₁ * k'₂) (γ * d * d₁) := by
    have hR1 : Nat.Coprime ν'₁ (γ * d * d₁) :=
      (hγ_nu1.symm.mul_right hd_nu1.symm).mul_right hd1_nu1.symm
    have hR2 : Nat.Coprime k'₁ (γ * d * d₁) :=
      (hc_k1g.mul_right hk1_d).mul_right hk1_d1
    have hR3 : Nat.Coprime k'₂ (γ * d * d₁) :=
      (hγ_k2.symm.mul_right hd_k2.symm).mul_right hd1_k2.symm
    exact (hR1.mul_left hR2).mul_left hR3
  exact ⟨hγ_nu1, hγ_k2, hd_nu1, hd1_nu1, hd_k2, hd1_k2,
         hnu2_nu1, hnu2_k2, hk1_nu1, hc_k12, hbig1, hbig2⟩

private lemma comp_crt_split_mod_one {γ k'₁ k'₂ n₁ n₂ m₀ : ℕ} {a lam : ℤ}
    (hγ : 1 ≤ γ) (hk₁ : 1 ≤ k'₁) (hk₂ : 1 ≤ k'₂)
    (hc_k12 : Nat.Coprime k'₁ k'₂) (hc_k1g : Nat.Coprime k'₁ γ) (hc_k2g : Nat.Coprime k'₂ γ)
    (hcn1 : Nat.Coprime n₁ k'₁) (hcn2 : Nat.Coprime n₂ k'₂)
    (hm₀_g : (m₀ : ℤ) ≡ a * lam [ZMOD (γ : ℤ)])
    (hm₀_1 : ((m₀ : ℤ) * (n₁ : ℤ)) ≡ a [ZMOD (k'₁ : ℤ)])
    (hm₀_2 : ((m₀ : ℤ) * (n₂ : ℤ)) ≡ a [ZMOD (k'₂ : ℤ)]) :
    ∃ k : ℤ,
      (m₀ : ℝ) / ((γ * k'₁ * k'₂ : ℕ) : ℝ) -
      ((a * lam * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ) : ℤ) : ℝ) / (γ : ℝ) -
      ((a * (BettinChandee.invVal (γ * n₁ * k'₂) k'₁ : ℤ) : ℤ) : ℝ) / (k'₁ : ℝ) -
      ((a * (BettinChandee.invVal (γ * n₂ * k'₁) k'₂ : ℤ) : ℤ) : ℝ) / (k'₂ : ℝ) =
      (k : ℝ) := by
  let I_g : ℤ := (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ)
  let I_1 : ℤ := (BettinChandee.invVal (γ * n₁ * k'₂) k'₁ : ℤ)
  let I_2 : ℤ := (BettinChandee.invVal (γ * n₂ * k'₁) k'₂ : ℤ)
  have hc_k12g : Nat.Coprime (k'₁ * k'₂) γ := hc_k1g.mul_left hc_k2g
  have hc_1 : Nat.Coprime (γ * n₁ * k'₂) k'₁ :=
    (hc_k1g.symm.mul_left hcn1).mul_left hc_k12.symm
  have hc_2 : Nat.Coprime (γ * n₂ * k'₁) k'₂ :=
    (hc_k2g.symm.mul_left hcn2).mul_left hc_k12
  have hIg : ((k'₁ * k'₂ : ℕ) : ℤ) * I_g ≡ 1 [ZMOD (γ : ℤ)] :=
    int_modEq_invVal_mul hγ hc_k12g
  have hI1 : ((γ * n₁ * k'₂ : ℕ) : ℤ) * I_1 ≡ 1 [ZMOD (k'₁ : ℤ)] :=
    int_modEq_invVal_mul hk₁ hc_1
  have hI2 : ((γ * n₂ * k'₁ : ℕ) : ℤ) * I_2 ≡ 1 [ZMOD (k'₂ : ℤ)] :=
    int_modEq_invVal_mul hk₂ hc_2
  let P : ℤ :=
    (m₀ : ℤ) -
    ((k'₁ * k'₂ : ℕ) : ℤ) * (a * lam * I_g) -
    ((γ * k'₂ : ℕ) : ℤ) * (a * I_1) -
    ((γ * k'₁ : ℕ) : ℤ) * (a * I_2)
  have hP_g : P ≡ 0 [ZMOD (γ : ℤ)] := by
    have h1 : ((k'₁ * k'₂ : ℕ) : ℤ) * (a * lam * I_g) ≡ a * lam [ZMOD (γ : ℤ)] := by
      have hm := Int.ModEq.mul_left (a * lam) hIg
      rw [mul_one] at hm
      have heq : a * lam * (((k'₁ * k'₂ : ℕ) : ℤ) * I_g) =
          ((k'₁ * k'₂ : ℕ) : ℤ) * (a * lam * I_g) := by ring
      rwa [heq] at hm
    have h2 : ((γ * k'₂ : ℕ) : ℤ) * (a * I_1) ≡ 0 [ZMOD (γ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) _
    have h3 : ((γ * k'₁ : ℕ) : ℤ) * (a * I_2) ≡ 0 [ZMOD (γ : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) _
    have hsub := ((hm₀_g.sub h1).sub h2).sub h3
    have hzero : a * lam - a * lam - 0 - 0 = 0 := by ring
    rwa [hzero] at hsub
  have hP_1 : P ≡ 0 [ZMOD (k'₁ : ℤ)] := by
    have hmul : (n₁ : ℤ) * P ≡ 0 [ZMOD (k'₁ : ℤ)] := by
      have h1 : (n₁ : ℤ) * (((k'₁ * k'₂ : ℕ) : ℤ) * (a * lam * I_g)) ≡ 0 [ZMOD (k'₁ : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) _) _
      have h2 : (n₁ : ℤ) * (((γ * k'₂ : ℕ) : ℤ) * (a * I_1)) ≡ a [ZMOD (k'₁ : ℤ)] := by
        have hm := Int.ModEq.mul_left a hI1
        rw [mul_one] at hm
        have heq : a * (((γ * n₁ * k'₂ : ℕ) : ℤ) * I_1) =
            (n₁ : ℤ) * (((γ * k'₂ : ℕ) : ℤ) * (a * I_1)) := by push_cast; ring
        rwa [heq] at hm
      have h3 : (n₁ : ℤ) * (((γ * k'₁ : ℕ) : ℤ) * (a * I_2)) ≡ 0 [ZMOD (k'₁ : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) _) _
      have h0 : (n₁ : ℤ) * (m₀ : ℤ) ≡ a [ZMOD (k'₁ : ℤ)] := by rwa [mul_comm]
      have hsub := ((h0.sub h1).sub h2).sub h3
      have hL : (n₁ : ℤ) * (m₀ : ℤ) -
          (n₁ : ℤ) * (((k'₁ * k'₂ : ℕ) : ℤ) * (a * lam * I_g)) -
          (n₁ : ℤ) * (((γ * k'₂ : ℕ) : ℤ) * (a * I_1)) -
          (n₁ : ℤ) * (((γ * k'₁ : ℕ) : ℤ) * (a * I_2)) = (n₁ : ℤ) * P := by
        dsimp [P]; ring
      have hR : a - 0 - a - 0 = 0 := by ring
      rwa [hL, hR] at hsub
    rw [Int.modEq_zero_iff_dvd] at hmul ⊢
    exact hcn1.symm.isCoprime.dvd_of_dvd_mul_left hmul
  have hP_2 : P ≡ 0 [ZMOD (k'₂ : ℤ)] := by
    have hmul : (n₂ : ℤ) * P ≡ 0 [ZMOD (k'₂ : ℤ)] := by
      have h1 : (n₂ : ℤ) * (((k'₁ * k'₂ : ℕ) : ℤ) * (a * lam * I_g)) ≡ 0 [ZMOD (k'₂ : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) _) _
      have h2 : (n₂ : ℤ) * (((γ * k'₂ : ℕ) : ℤ) * (a * I_1)) ≡ 0 [ZMOD (k'₂ : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) _) _
      have h3 : (n₂ : ℤ) * (((γ * k'₁ : ℕ) : ℤ) * (a * I_2)) ≡ a [ZMOD (k'₂ : ℤ)] := by
        have hm := Int.ModEq.mul_left a hI2
        rw [mul_one] at hm
        have heq : a * (((γ * n₂ * k'₁ : ℕ) : ℤ) * I_2) =
            (n₂ : ℤ) * (((γ * k'₁ : ℕ) : ℤ) * (a * I_2)) := by push_cast; ring
        rwa [heq] at hm
      have h0 : (n₂ : ℤ) * (m₀ : ℤ) ≡ a [ZMOD (k'₂ : ℤ)] := by rwa [mul_comm]
      have hsub := ((h0.sub h1).sub h2).sub h3
      have hL : (n₂ : ℤ) * (m₀ : ℤ) -
          (n₂ : ℤ) * (((k'₁ * k'₂ : ℕ) : ℤ) * (a * lam * I_g)) -
          (n₂ : ℤ) * (((γ * k'₂ : ℕ) : ℤ) * (a * I_1)) -
          (n₂ : ℤ) * (((γ * k'₁ : ℕ) : ℤ) * (a * I_2)) = (n₂ : ℤ) * P := by
        dsimp [P]; ring
      have hR : a - 0 - 0 - a = 0 := by ring
      rwa [hL, hR] at hsub
    rw [Int.modEq_zero_iff_dvd] at hmul ⊢
    exact hcn2.symm.isCoprime.dvd_of_dvd_mul_left hmul
  have hP_gk1 : P ≡ 0 [ZMOD ((γ * k'₁ : ℕ) : ℤ)] :=
    (int_modEq_mul_iff_and hc_k1g.symm P 0).mp ⟨hP_g, hP_1⟩
  have hP_all : P ≡ 0 [ZMOD ((γ * k'₁ * k'₂ : ℕ) : ℤ)] :=
    (int_modEq_mul_iff_and (hc_k2g.symm.mul_left hc_k12) P 0).mp ⟨hP_gk1, hP_2⟩
  obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp hP_all
  refine ⟨k, ?_⟩
  have hγ0 : (γ : ℝ) ≠ 0 := by positivity
  have hk10 : (k'₁ : ℝ) ≠ 0 := by positivity
  have hk20 : (k'₂ : ℝ) ≠ 0 := by positivity
  have hkR : (P : ℝ) = ((γ * k'₁ * k'₂ : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
  dsimp [P, I_g, I_1, I_2] at hkR
  push_cast at hkR ⊢
  field_simp [hγ0, hk10, hk20]
  linarith only [hkR]

private lemma comp_combine_kloosterman_mod_one {γ d d₁ ν'₁ ν₂ k'₁ k'₂ : ℕ}
    (hν'₁ : 1 ≤ ν'₁) (hk₂ : 1 ≤ k'₂)
    (hc_1 : Nat.Coprime (γ * d * d₁ * k'₁) (ν'₁ * k'₂))
    (hc_2 : Nat.Coprime (γ * d * ν₂ * k'₁) k'₂)
    (hc_3 : Nat.Coprime (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂)) :
    ∃ k : ℤ,
      -(BettinChandee.invVal (γ * d * d₁ * k'₁) (ν'₁ * k'₂) : ℝ) / ((ν'₁ * k'₂ : ℕ) : ℝ) +
      (BettinChandee.invVal (γ * d * ν₂ * k'₁) k'₂ : ℝ) / (k'₂ : ℝ) -
      ((((((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) *
        (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ) : ℤ) : ℝ)) /
        ((ν'₁ * k'₂ : ℕ) : ℝ) =
      (k : ℝ) := by
  let J₁ : ℤ := (BettinChandee.invVal (γ * d * d₁ * k'₁) (ν'₁ * k'₂) : ℤ)
  let J₂ : ℤ := (BettinChandee.invVal (γ * d * ν₂ * k'₁) k'₂ : ℤ)
  let J₃ : ℤ := (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ)
  let M : ℤ := ((γ * d * d₁ * ν₂ * k'₁ : ℕ) : ℤ)
  let N : ℤ := -J₁ + (ν'₁ : ℤ) * J₂ - (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * J₃
  have hJ1 : ((γ * d * d₁ * k'₁ : ℕ) : ℤ) * J₁ ≡ 1 [ZMOD ((ν'₁ * k'₂ : ℕ) : ℤ)] :=
    int_modEq_invVal_mul (Nat.mul_pos hν'₁ hk₂) hc_1
  have hJ2 : ((γ * d * ν₂ * k'₁ : ℕ) : ℤ) * J₂ ≡ 1 [ZMOD (k'₂ : ℤ)] :=
    int_modEq_invVal_mul hk₂ hc_2
  have hJ3 : M * J₃ ≡ 1 [ZMOD ((ν'₁ * k'₂ : ℕ) : ℤ)] :=
    int_modEq_invVal_mul (Nat.mul_pos hν'₁ hk₂) hc_3
  have hterm1 : M * (-J₁) ≡ -(ν₂ : ℤ) [ZMOD ((ν'₁ * k'₂ : ℕ) : ℤ)] := by
    have hm := Int.ModEq.mul_left (-(ν₂ : ℤ)) hJ1
    rw [mul_one] at hm
    have heq : -(ν₂ : ℤ) * (((γ * d * d₁ * k'₁ : ℕ) : ℤ) * J₁) = M * (-J₁) := by
      dsimp [M]; ring
    rwa [heq] at hm
  have hterm2 : M * ((ν'₁ : ℤ) * J₂) ≡ ((d₁ * ν'₁ : ℕ) : ℤ) [ZMOD ((ν'₁ * k'₂ : ℕ) : ℤ)] := by
    have hdvd2 : (k'₂ : ℤ) ∣ (1 - ((γ * d * ν₂ * k'₁ : ℕ) : ℤ) * J₂) :=
      Int.modEq_iff_dvd.mp hJ2
    rw [Int.modEq_iff_dvd]
    have heq : ((d₁ * ν'₁ : ℕ) : ℤ) - M * ((ν'₁ : ℤ) * J₂) =
        ((d₁ : ℤ) * (ν'₁ : ℤ)) * (1 - ((γ * d * ν₂ * k'₁ : ℕ) : ℤ) * J₂) := by
      dsimp [M]; ring
    rw [heq, Nat.cast_mul]
    exact mul_dvd_mul (dvd_mul_left (ν'₁ : ℤ) (d₁ : ℤ)) hdvd2
  have hterm3 : M * ((((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * J₃) ≡
      ((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ) [ZMOD ((ν'₁ * k'₂ : ℕ) : ℤ)] := by
    have hm := Int.ModEq.mul_left (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) hJ3
    rw [mul_one] at hm
    have heq : (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * (M * J₃) =
        M * ((((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * J₃) := by ring
    rwa [heq] at hm
  have hMN : M * N ≡ 0 [ZMOD ((ν'₁ * k'₂ : ℕ) : ℤ)] := by
    have hsum := (hterm1.add hterm2).sub hterm3
    have hL : M * (-J₁) + M * ((ν'₁ : ℤ) * J₂) -
        M * ((((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * J₃) = M * N := by
      dsimp [N]; ring
    have hR : -(ν₂ : ℤ) + ((d₁ * ν'₁ : ℕ) : ℤ) - (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) = 0 := by
      ring
    rwa [hL, hR] at hsum
  have hN_dvd : ((ν'₁ * k'₂ : ℕ) : ℤ) ∣ N :=
    hc_3.symm.isCoprime.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hMN)
  obtain ⟨k, hk⟩ := hN_dvd
  refine ⟨k, ?_⟩
  have hnu10 : (ν'₁ : ℝ) ≠ 0 := by positivity
  have hk20 : (k'₂ : ℝ) ≠ 0 := by positivity
  have hkR : (N : ℝ) = ((ν'₁ * k'₂ : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
  dsimp [N, J₁, J₂, J₃] at hkR
  push_cast at hkR ⊢
  field_simp [hnu10, hk20]
  linarith only [hkR]

theorem comp_eC_crt_reciprocity {q₁ q₂ n₁ n₂ m₀ : ℕ} {a h : ℤ} {M t : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hcn1 : Nat.Coprime n₁ q₁) (hcn2 : Nat.Coprime n₂ q₂)
    (hmod : n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂)
    (hm₀_g : (m₀ : ℤ) ≡ a * crtGammaSol (qGcd q₁ q₂) (qSmooth1 q₁ q₂) (qSmooth2 q₁ q₂) n₁ n₂
        [ZMOD ((qGamma q₁ q₂ : ℕ) : ℤ)])
    (hm₀_1 : ((m₀ : ℤ) * (n₁ : ℤ)) ≡ a [ZMOD ((qPrime1 q₁ q₂ : ℕ) : ℤ)])
    (hm₀_2 : ((m₀ : ℤ) * (n₂ : ℤ)) ≡ a [ZMOD ((qPrime2 q₁ q₂ : ℕ) : ℤ)]) :
    BettinChandee.eC (((h * (m₀ : ℤ) : ℤ) : ℝ) /
        ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ)) *
      BettinChandee.eC (-(t * (h : ℝ) * M /
        ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ))) =
    compWErr1Phase M a h t q₁ q₂ n₁ n₂ := by
  have _ := hmod
  set δ := qGcd q₁ q₂
  set δ₁ := qSmooth1 q₁ q₂
  set δ₂ := qSmooth2 q₁ q₂
  set k'₁ := qPrime1 q₁ q₂
  set k'₂ := qPrime2 q₁ q₂
  set γ := qGamma q₁ q₂
  set d := FouvryRadziwill.nGcd n₁ n₂
  set d₁ := FouvryRadziwill.nSmooth n₁ n₂
  set ν'₁ := FouvryRadziwill.nPrime1 n₁ n₂
  set ν₂ := FouvryRadziwill.nRed2 n₁ n₂
  set lam := crtGammaSol δ δ₁ δ₂ n₁ n₂
  obtain ⟨_, _, _, hk₁, hk₂, hγ⟩ := q_decomp_pos hq₁ hq₂
  obtain ⟨_, hc_k12, hc_k1g, hc_k2g, _⟩ := q_decomp_coprime hq₁ hq₂
  obtain ⟨hγ_nu1, hγ_k2, hd_nu1, hd1_nu1, hd_k2, hd1_k2,
          _, hnu2_k2, hk1_nu1, _, hbig1, hbig2⟩ :=
    comp_coprime_pairs hq₁ hq₂ hn₁ hn₂ hcn1 hcn2
  have hd_pos : 1 ≤ d := FouvryRadziwill.nGcd_pos hn₁
  have hd1_pos : 1 ≤ d₁ := FouvryRadziwill.nSmooth_pos hn₁
  have hnu1_pos : 1 ≤ ν'₁ := FouvryRadziwill.nPrime1_pos hn₁
  have hq1_eq : q₁ = δ * δ₁ * k'₁ := q1_eq_decomp hq₁ hq₂
  have hq2_eq : q₂ = δ * δ₂ * k'₂ := q2_eq_decomp hq₁ hq₂
  have hn1_eq : n₁ = d * d₁ * ν'₁ := FouvryRadziwill.n1_eq_decomp hn₁
  have hn2_eq : n₂ = d * ν₂ := FouvryRadziwill.n2_eq_decomp
  have hcn1_k1 : Nat.Coprime n₁ k'₁ :=
    hcn1.coprime_dvd_right ⟨δ * δ₁, by rw [hq1_eq, mul_comm]⟩
  have hcn2_k2 : Nat.Coprime n₂ k'₂ :=
    hcn2.coprime_dvd_right ⟨δ * δ₂, by rw [hq2_eq, mul_comm]⟩
  obtain ⟨k₁, hk₁_eq⟩ := comp_crt_split_mod_one hγ hk₁ hk₂ hc_k12 hc_k1g hc_k2g
    hcn1_k1 hcn2_k2 hm₀_g hm₀_1 hm₀_2
  have hc_αβ : Nat.Coprime (γ * d * d₁) k'₁ :=
    (hbig2.coprime_dvd_left ⟨ν'₁ * k'₂, by ring⟩).symm
  have hc_αC : Nat.Coprime (γ * d * d₁) (ν'₁ * k'₂) :=
    ((hγ_nu1.mul_left hd_nu1).mul_left hd1_nu1).mul_right
      ((hγ_k2.mul_left hd_k2).mul_left hd1_k2)
  have hc_βC : Nat.Coprime k'₁ (ν'₁ * k'₂) := hk1_nu1.mul_right hc_k12
  obtain ⟨k₂, hk₂_eq⟩ := BettinChandee.reciprocity_three
    (Nat.mul_pos (Nat.mul_pos hγ hd_pos) hd1_pos) hk₁ (Nat.mul_pos hnu1_pos hk₂)
    hc_αβ hc_αC hc_βC
  have hc_comb1 : Nat.Coprime (γ * d * d₁ * k'₁) (ν'₁ * k'₂) :=
    hbig1.coprime_dvd_left ⟨ν₂, by ring⟩
  have hc_comb2 : Nat.Coprime (γ * d * ν₂ * k'₁) k'₂ :=
    ((hγ_k2.mul_left hd_k2).mul_left hnu2_k2).mul_left hc_k12
  obtain ⟨k₃, hk₃_eq⟩ := comp_combine_kloosterman_mod_one hnu1_pos hk₂ hc_comb1 hc_comb2 hbig1
  have hmul1 : γ * d * d₁ * (ν'₁ * k'₂) = γ * n₁ * k'₂ := by rw [hn1_eq]; ring
  have hmul2 : k'₁ * (ν'₁ * k'₂) = ν'₁ * k'₁ * k'₂ := by ring
  have hmul3 : γ * d * ν₂ * k'₁ = γ * n₂ * k'₁ := by rw [hn2_eq]; ring
  rw [hmul1, hmul2] at hk₂_eq
  rw [hmul3] at hk₃_eq
  have hmain :
      BettinChandee.eC (((h * (m₀ : ℤ) : ℤ) : ℝ) / ((γ * k'₁ * k'₂ : ℕ) : ℝ)) =
      BettinChandee.eC (((a * h : ℤ) : ℝ) / ((γ * d * d₁ * ν'₁ * k'₁ * k'₂ : ℕ) : ℝ)) *
      BettinChandee.eC ((((a * lam * h *
          (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ)) *
      BettinChandee.eC (-(((a * h : ℤ) *
          (BettinChandee.invVal (ν'₁ * k'₁ * k'₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
          ((γ * d * d₁ : ℕ) : ℝ)) *
      BettinChandee.eC ((((a * (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
          (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ) : ℤ) : ℝ)) /
          ((ν'₁ * k'₂ : ℕ) : ℝ)) := by
    rw [← BettinChandee.eC_add, ← BettinChandee.eC_add, ← BettinChandee.eC_add]
    apply BettinChandee.eC_eq_of_int_sub (k := h * k₁ + a * h * k₂ + a * h * k₃)
    have hden6 : ((γ * d * d₁ : ℕ) : ℝ) * (k'₁ : ℝ) * ((ν'₁ * k'₂ : ℕ) : ℝ) =
        ((γ * d * d₁ * ν'₁ * k'₁ * k'₂ : ℕ) : ℝ) := by push_cast; ring
    rw [hden6] at hk₂_eq
    have heq1 : (h : ℝ) * (
        (m₀ : ℝ) / ((γ * k'₁ * k'₂ : ℕ) : ℝ) -
        ((a * lam * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ) : ℤ) : ℝ) / (γ : ℝ) -
        ((a * (BettinChandee.invVal (γ * n₁ * k'₂) k'₁ : ℤ) : ℤ) : ℝ) / (k'₁ : ℝ) -
        ((a * (BettinChandee.invVal (γ * n₂ * k'₁) k'₂ : ℤ) : ℤ) : ℝ) / (k'₂ : ℝ)) =
        (h : ℝ) * (k₁ : ℝ) := congrArg (fun x => (h : ℝ) * x) hk₁_eq
    have heq2 : ((a * h : ℤ) : ℝ) * (
        (BettinChandee.invVal (γ * n₁ * k'₂) k'₁ : ℝ) / (k'₁ : ℝ) +
        (BettinChandee.invVal (ν'₁ * k'₁ * k'₂) (γ * d * d₁) : ℝ) / ((γ * d * d₁ : ℕ) : ℝ) +
        (BettinChandee.invVal (γ * d * d₁ * k'₁) (ν'₁ * k'₂) : ℝ) / ((ν'₁ * k'₂ : ℕ) : ℝ) -
        1 / ((γ * d * d₁ * ν'₁ * k'₁ * k'₂ : ℕ) : ℝ)) =
        ((a * h : ℤ) : ℝ) * (k₂ : ℝ) := congrArg (fun x => ((a * h : ℤ) : ℝ) * x) hk₂_eq
    have heq3 : ((a * h : ℤ) : ℝ) * (
        -(BettinChandee.invVal (γ * d * d₁ * k'₁) (ν'₁ * k'₂) : ℝ) / ((ν'₁ * k'₂ : ℕ) : ℝ) +
        (BettinChandee.invVal (γ * n₂ * k'₁) k'₂ : ℝ) / (k'₂ : ℝ) -
        ((((((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) *
          (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ) : ℤ) : ℝ)) /
          ((ν'₁ * k'₂ : ℕ) : ℝ)) =
        ((a * h : ℤ) : ℝ) * (k₃ : ℝ) := congrArg (fun x => ((a * h : ℤ) : ℝ) * x) hk₃_eq
    have hsum :
        ((h * (m₀ : ℤ) : ℤ) : ℝ) / ((γ * k'₁ * k'₂ : ℕ) : ℝ) -
        (((a * h : ℤ) : ℝ) / ((γ * d * d₁ * ν'₁ * k'₁ * k'₂ : ℕ) : ℝ) +
         (((a * lam * h * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ) +
         -(((a * h : ℤ) *
            (BettinChandee.invVal (ν'₁ * k'₁ * k'₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
            ((γ * d * d₁ : ℕ) : ℝ) +
         (((a * (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
            (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ) : ℤ) : ℝ)) /
            ((ν'₁ * k'₂ : ℕ) : ℝ)) =
        (h : ℝ) * (
          (m₀ : ℝ) / ((γ * k'₁ * k'₂ : ℕ) : ℝ) -
          ((a * lam * (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ) : ℤ) : ℝ) / (γ : ℝ) -
          ((a * (BettinChandee.invVal (γ * n₁ * k'₂) k'₁ : ℤ) : ℤ) : ℝ) / (k'₁ : ℝ) -
          ((a * (BettinChandee.invVal (γ * n₂ * k'₁) k'₂ : ℤ) : ℤ) : ℝ) / (k'₂ : ℝ)) +
        ((a * h : ℤ) : ℝ) * (
          (BettinChandee.invVal (γ * n₁ * k'₂) k'₁ : ℝ) / (k'₁ : ℝ) +
          (BettinChandee.invVal (ν'₁ * k'₁ * k'₂) (γ * d * d₁) : ℝ) / ((γ * d * d₁ : ℕ) : ℝ) +
          (BettinChandee.invVal (γ * d * d₁ * k'₁) (ν'₁ * k'₂) : ℝ) / ((ν'₁ * k'₂ : ℕ) : ℝ) -
          1 / ((γ * d * d₁ * ν'₁ * k'₁ * k'₂ : ℕ) : ℝ)) +
        ((a * h : ℤ) : ℝ) * (
          -(BettinChandee.invVal (γ * d * d₁ * k'₁) (ν'₁ * k'₂) : ℝ) / ((ν'₁ * k'₂ : ℕ) : ℝ) +
          (BettinChandee.invVal (γ * n₂ * k'₁) k'₂ : ℝ) / (k'₂ : ℝ) -
          ((((((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) *
            (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ) : ℤ) : ℝ)) /
            ((ν'₁ * k'₂ : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hsum, heq1, heq2, heq3]
    push_cast; ring
  unfold compWErr1Phase
  change BettinChandee.eC (((h * (m₀ : ℤ) : ℤ) : ℝ) / ((γ * k'₁ * k'₂ : ℕ) : ℝ)) *
      BettinChandee.eC (-(t * (h : ℝ) * M / ((γ * k'₁ * k'₂ : ℕ) : ℝ))) =
    BettinChandee.eC (((a * h : ℤ) : ℝ) / ((γ * d * d₁ * ν'₁ * k'₁ * k'₂ : ℕ) : ℝ)) *
    BettinChandee.eC (-(t * (h : ℝ) * M / ((γ * k'₁ * k'₂ : ℕ) : ℝ))) *
    BettinChandee.eC ((((a * lam * h *
        (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ)) *
    BettinChandee.eC (-(((a * h : ℤ) *
        (BettinChandee.invVal (ν'₁ * k'₁ * k'₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
        ((γ * d * d₁ : ℕ) : ℝ)) *
    BettinChandee.eC ((((a * (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
        (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ) : ℤ) : ℝ)) /
        ((ν'₁ * k'₂ : ℕ) : ℝ))
  rw [hmain]
  ring

end FouvryRadziwillComp
