import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Branch2WeilHelpers
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform

open Finset BigOperators

namespace FouvryRadziwillComp

section ElementaryHelpers

lemma comp_coprime_of_isSmoothOver {a b m : ℕ}
    (hsm : FouvryRadziwill.IsSmoothOver b m) (hcop : Nat.Coprime a b) :
    Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpdvd.trans (Nat.gcd_dvd_left a m)
  have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_right a m)
  have hpb : p ∣ b := hsm p hp hpm
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

lemma comp_regime_Q_bounds {N Q D : ℝ} {H : ℕ}
    (hN : 2 ≤ N) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hHQ : 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q) :
    4096 * D ^ (3 : ℕ) < Q ∧ 4096 < Q ∧ 16 * (H : ℝ) * (2 * N) ^ 3 < Q ∧
    2 * N + 2 < Q ∧ 16 * N ^ 2 < Q ∧ (H : ℝ) < Q := by
  have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hD3 : (1 : ℝ) ≤ D ^ (3 : ℕ) := one_le_pow₀ hD
  have h2N : 4 ≤ 2 * N := by linarith only [hN]
  have hsq : 16 ≤ (2 * N) ^ 2 := by nlinarith only [h2N]
  have hcube_eq : (2 * N) ^ 3 = (2 * N) ^ 2 * (2 * N) := by ring
  have hcube : 64 ≤ (2 * N) ^ 3 := by nlinarith only [h2N, hsq, hcube_eq]
  have hH_mul : (2 * N) ^ 3 ≤ (H : ℝ) * (2 * N) ^ 3 :=
    le_mul_of_one_le_left (by linarith only [hcube]) hHR
  have h4096D3 : 4096 * D ^ (3 : ℕ) < Q := by
    have h1 : 64 ≤ (H : ℝ) * (2 * N) ^ 3 := by linarith only [hcube, hH_mul]
    have h2 : 64 * D ^ (3 : ℕ) * 64 ≤ 64 * D ^ (3 : ℕ) * ((H : ℝ) * (2 * N) ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2, hHQ, show 64 * D ^ (3 : ℕ) * 64 = 4096 * D ^ (3 : ℕ) by ring,
      show 64 * D ^ (3 : ℕ) * ((H : ℝ) * (2 * N) ^ 3) =
        64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 by ring]
  have h4096 : 4096 < Q := by linarith only [hD3, h4096D3]
  have h16HQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q := by
    have h1 : 16 * ((H : ℝ) * (2 * N) ^ 3) ≤ 64 * D ^ (3 : ℕ) * ((H : ℝ) * (2 * N) ^ 3) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [hD3]
    linarith only [h1, hHQ, show 16 * ((H : ℝ) * (2 * N) ^ 3) = 16 * (H : ℝ) * (2 * N) ^ 3 by ring,
      show 64 * D ^ (3 : ℕ) * ((H : ℝ) * (2 * N) ^ 3) =
        64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 by ring]
  obtain ⟨_, h2N2, h16N2, hHQ'⟩ := FouvryRadziwill.regime_Q_bounds hN hH h16HQ
  exact ⟨h4096D3, h4096, h16HQ, h2N2, h16N2, hHQ'⟩

lemma compSet_bounds {Q : ℝ} {a : ℤ} {q : ℕ} (hQ : 2 < Q) (hq : q ∈ compSet Q a) :
    Q / 2 < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧ 1 ≤ q ∧ Nat.Coprime q a.natAbs := by
  obtain ⟨hqI, hq1, hqcop⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqlo, hqhi⟩ := Finset.mem_Icc.mp hqI
  have hlo1 : Q - 1 < (⌊Q⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Q]
  have hlo2 : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqlo
  have hhi1 : (q : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hqhi
  have hhi2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith only [hQ])
  exact ⟨by linarith only [hQ, hlo1, hlo2], by linarith only [hhi1, hhi2], hq1, hqcop⟩

lemma div_range_bounds {Q D : ℝ} {s : ℕ}
    (hD : 1 ≤ D) (hQ : 4096 * D ^ (3 : ℕ) < Q) (hs : 1 ≤ s) (hsD : (s : ℝ) ≤ D ^ 2) :
    1 ≤ ⌊Q⌋₊ / s ∧ ⌊Q⌋₊ / s ≤ ⌊2 * Q⌋₊ / s ∧
    Q / (2 * (s : ℝ)) < ((⌊Q⌋₊ / s : ℕ) : ℝ) ∧
    ((⌊2 * Q⌋₊ / s : ℕ) : ℝ) ≤ 2 * Q / (s : ℝ) ∧
    (((⌊2 * Q⌋₊ / s + 1 - ⌊Q⌋₊ / s : ℕ) : ℝ)) ≤ 2 * Q / (s : ℝ) ∧
    (((Finset.Icc (⌊Q⌋₊ / s) (⌊2 * Q⌋₊ / s)).card : ℝ)) ≤ 2 * Q / (s : ℝ) := by
  have hD3 : 1 ≤ D ^ (3 : ℕ) := one_le_pow₀ hD
  have hD23 : D ^ 2 ≤ D ^ (3 : ℕ) := by
    have : D ^ (3 : ℕ) = D ^ 2 * D := by ring
    nlinarith only [this, hD, sq_nonneg D]
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hQ_pos : 0 < Q := by linarith only [hD3, hQ]
  have hfl_gt : Q - 1 < (⌊Q⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Q]
  have hs_lt_fl : s ≤ ⌊Q⌋₊ := by
    have hlt : (s : ℝ) < (⌊Q⌋₊ : ℝ) := by linarith only [hsD, hD23, hD3, hQ, hfl_gt]
    exact_mod_cast hlt.le
  have hL_pos : 1 ≤ ⌊Q⌋₊ / s := Nat.div_pos hs_lt_fl (by omega)
  have hLR : ⌊Q⌋₊ / s ≤ ⌊2 * Q⌋₊ / s :=
    Nat.div_le_div_right (Nat.floor_mono (by linarith only [hQ_pos]))
  have hL_gt : Q / (2 * (s : ℝ)) < ((⌊Q⌋₊ / s : ℕ) : ℝ) := by
    have hnat : ⌊Q⌋₊ < (⌊Q⌋₊ / s + 1) * s := by
      have h1 := Nat.div_add_mod ⌊Q⌋₊ s
      have h2 := Nat.mod_lt ⌊Q⌋₊ (by omega : 0 < s)
      nlinarith only [h1, h2]
    have hreal : (⌊Q⌋₊ : ℝ) < (((⌊Q⌋₊ / s : ℕ) : ℝ) + 1) * (s : ℝ) := by exact_mod_cast hnat
    have hhalf : Q / 2 < ((⌊Q⌋₊ / s : ℕ) : ℝ) * (s : ℝ) := by
      nlinarith only [hreal, hfl_gt, hsD, hD23, hD3, hQ]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))]
    linarith only [hhalf]
  have hR_le : ((⌊2 * Q⌋₊ / s : ℕ) : ℝ) ≤ 2 * Q / (s : ℝ) := by
    have h1 : ((⌊2 * Q⌋₊ / s : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) / (s : ℝ) := Nat.cast_div_le
    have h2 : (⌊2 * Q⌋₊ : ℝ) / (s : ℝ) ≤ (2 * Q) / (s : ℝ) :=
      div_le_div_of_nonneg_right (Nat.floor_le (by linarith only [hQ_pos])) hs_posR.le
    exact h1.trans h2
  have hlen_nat : ⌊2 * Q⌋₊ / s + 1 - ⌊Q⌋₊ / s ≤ ⌊2 * Q⌋₊ / s := by omega
  have hlen_le : (((⌊2 * Q⌋₊ / s + 1 - ⌊Q⌋₊ / s : ℕ) : ℝ)) ≤ 2 * Q / (s : ℝ) :=
    (by exact_mod_cast hlen_nat : _ ≤ ((⌊2 * Q⌋₊ / s : ℕ) : ℝ)).trans hR_le
  have hcard_le : (((Finset.Icc (⌊Q⌋₊ / s) (⌊2 * Q⌋₊ / s)).card : ℝ)) ≤ 2 * Q / (s : ℝ) := by
    rw [Nat.card_Icc]
    exact hlen_le
  exact ⟨hL_pos, hLR, hL_gt, hR_le, hlen_le, hcard_le⟩

lemma gcd_mul_right_le {a b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Nat.gcd a (b * c) ≤ b * Nat.gcd a c := by
  set u := Nat.gcd a (b * c)
  have hu_pos : 1 ≤ u := Nat.gcd_pos_of_pos_right a (Nat.mul_pos hb hc)
  set v := Nat.gcd u b
  have hv_pos : 1 ≤ v := Nat.gcd_pos_of_pos_right u hb
  set u' := u / v
  set b' := b / v
  have huv : v * u' = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u b)
  have hbv : v * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right u b)
  have hcop : Nat.Coprime u' b' := Nat.coprime_div_gcd_div_gcd hv_pos
  have hu_dvd_bc : u ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hu'_dvd_b'c : u' ∣ b' * c := by
    obtain ⟨t, ht⟩ := hu_dvd_bc
    refine ⟨t, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hv_pos
    calc
      v * (b' * c) = (v * b') * c := by ring
      _ = b * c := by rw [hbv]
      _ = u * t := ht
      _ = (v * u') * t := by rw [← huv]
      _ = v * (u' * t) := by ring
  have hu'_dvd_c : u' ∣ c := hcop.dvd_of_dvd_mul_left hu'_dvd_b'c
  have hu'_dvd_a : u' ∣ a :=
    dvd_trans ⟨v, by rw [mul_comm u' v]; exact huv.symm⟩ (Nat.gcd_dvd_left a (b * c))
  have hu'_dvd_gcd : u' ∣ Nat.gcd a c := Nat.dvd_gcd hu'_dvd_a hu'_dvd_c
  have hu'_le : u' ≤ Nat.gcd a c := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hc) hu'_dvd_gcd
  have hv_le : v ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right u b)
  calc
    u = v * u' := huv.symm
    _ ≤ b * Nat.gcd a c := Nat.mul_le_mul hv_le hu'_le

lemma sum_gcd_div_le {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    ∑ n ∈ Finset.Icc 1 B, (Nat.gcd m n : ℝ) / (n : ℝ) ≤
      FouvryRadziwill.tau m * (Real.log (B : ℝ) + 1) := by
  have _ := hB
  have hmaps : ∀ n ∈ Finset.Icc 1 B, Nat.gcd m n ∈ m.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m n, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ g ∈ m.divisors,
      ∑ n ∈ (Finset.Icc 1 B).filter (fun n => Nat.gcd m n = g), (Nat.gcd m n : ℝ) / (n : ℝ) ≤
        Real.log (B : ℝ) + 1 := by
    intro g hg
    have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hsub : (Finset.Icc 1 B).filter (fun n => Nat.gcd m n = g) ⊆
        (Finset.Icc 1 B).image (fun j => g * j) := by
      intro n hn
      obtain ⟨hnI, hgeq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnB⟩ := Finset.mem_Icc.mp hnI
      have hg_dvd : g ∣ n := hgeq ▸ Nat.gcd_dvd_right m n
      obtain ⟨j, rfl⟩ := hg_dvd
      have hj1 : 1 ≤ j := by
        by_contra hj0
        push Not at hj0
        interval_cases j
        simp at hn1
      have hjB : j ≤ B := (Nat.le_mul_of_pos_left j hg_pos).trans hnB
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjB⟩, rfl⟩
    have hsum_eq :
        ∑ n ∈ (Finset.Icc 1 B).filter (fun n => Nat.gcd m n = g), (Nat.gcd m n : ℝ) / (n : ℝ) =
        ∑ n ∈ (Finset.Icc 1 B).filter (fun n => Nat.gcd m n = g), (g : ℝ) / (n : ℝ) :=
      Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
    rw [hsum_eq]
    have hmono :
        ∑ n ∈ (Finset.Icc 1 B).filter (fun n => Nat.gcd m n = g), (g : ℝ) / (n : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 B).image (fun j => g * j), (g : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have himg :
        ∑ n ∈ (Finset.Icc 1 B).image (fun j => g * j), (g : ℝ) / (n : ℝ) =
        ∑ j ∈ Finset.Icc 1 B, (j : ℝ)⁻¹ := by
      rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hg_pos h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hg0 : (g : ℝ) ≠ 0 := by positivity
      have hj0 : (j : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hj).1
        positivity
      push_cast
      field_simp [hg0, hj0]
    exact (hmono.trans (le_of_eq himg)).trans (FouvryRadziwill.sum_Icc_inv_le_local B)
  calc
    ∑ g ∈ m.divisors, ∑ n ∈ (Finset.Icc 1 B).filter (fun n => Nat.gcd m n = g),
        (Nat.gcd m n : ℝ) / (n : ℝ)
      ≤ ∑ _g ∈ m.divisors, (Real.log (B : ℝ) + 1) := Finset.sum_le_sum hfib
    _ = FouvryRadziwill.tau m * (Real.log (B : ℝ) + 1) := by
        unfold FouvryRadziwill.tau
        rw [Finset.sum_const, nsmul_eq_mul]

end ElementaryHelpers

section CompCoreDecomposition

noncomputable def compK2Set (Q : ℝ) (a : ℤ) (δ δ₁ δ₂ d : ℕ) : Finset ℕ :=
  (Finset.Icc (⌊Q⌋₊ / (δ * δ₂)) (⌊2 * Q⌋₊ / (δ * δ₂))).filter (fun k'₂ : ℕ =>
    δ * δ₂ * k'₂ ∈ compSet Q a ∧
    Nat.Coprime k'₂ (δ * δ₁ * δ₂) ∧
    Nat.Coprime k'₂ d)

noncomputable def compK1Set (Q : ℝ) (a : ℤ) (δ δ₁ δ₂ d d₁ r₁ k'₂ : ℕ) : Finset ℕ :=
  (Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun k'₁ : ℕ =>
    δ * δ₁ * k'₁ ∈ compSet Q a ∧
    Nat.Coprime k'₁ (δ * δ₁ * δ₂) ∧
    Nat.Coprime k'₁ (d * d₁) ∧
    Nat.Coprime k'₁ k'₂ ∧
    k'₁ % (δ * δ₁ * δ₂ * d * d₁) = r₁)

noncomputable def compValidTriples (N : ℝ) (H δ δ₁ δ₂ d d₁ r₃ k'₂ : ℕ) :
    Finset (ℤ × ℕ × ℕ) :=
  (FouvryRadziwill.validTriples N H d d₁ r₃).filter (fun p =>
    Nat.Coprime (d * d₁ * p.2.1) (δ * δ₁) ∧
    Nat.Coprime (d * p.2.2) (δ * δ₂ * k'₂) ∧
    (d * d₁ * p.2.1) % δ = (d * p.2.2) % δ)

noncomputable def compTripleWeight (a : ℤ) (β : ℕ → ℂ)
    (δ δ₁ δ₂ d d₁ r₁ k'₂ : ℕ) (p : ℤ × ℕ × ℕ) : ℂ :=
  let γ := δ * δ₁ * δ₂
  let lam := crtGammaSol δ δ₁ δ₂ (d * d₁ * p.2.1) (d * p.2.2)
  β (d * d₁ * p.2.1) * starRingEnd ℂ (β (d * p.2.2)) *
  BettinChandee.eC
    ((((a * lam * p.1 * (BettinChandee.invVal (r₁ * k'₂) γ : ℤ) : ℤ) : ℝ)) /
      ((γ : ℕ) : ℝ)) *
  BettinChandee.eC
    (-(((a * p.1 : ℤ) *
      (BettinChandee.invVal (p.2.1 * r₁ * k'₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
      ((γ * d * d₁ : ℕ) : ℝ))

noncomputable def compTripleCoeff (a : ℤ) (γ d d₁ k'₂ : ℕ) (p : ℤ × ℕ × ℕ) : ℤ :=
  a * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * p.1 *
    (BettinChandee.invVal (γ * d * d₁ * p.2.2) (p.2.1 * k'₂) : ℤ)

noncomputable def compInnerSum (M : ℝ) (a : ℤ) (t : ℝ) (β : ℕ → ℂ)
    (N : ℝ) (H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁ : ℕ) : ℂ :=
  ∑ p ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂,
    if Nat.Coprime k'₁ p.2.1 then
      compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ p *
      BettinChandee.eC
        (FouvryRadziwill.phaseSlope M a t d d₁ p.2.1 * (p.1 : ℝ) /
          (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ))) *
      BettinChandee.eC
        (((compTripleCoeff a (δ * δ₁ * δ₂) d d₁ k'₂ p *
          (BettinChandee.invVal k'₁ (p.2.1 * k'₂) : ℤ) : ℤ) : ℝ) /
          ((p.2.1 * k'₂ : ℕ) : ℝ))
    else 0

noncomputable def compCombAlpha (a : ℤ) (γ d d₁ k'₂ : ℕ) (p₁ p₂ : ℤ × ℕ × ℕ) : ℤ :=
  compTripleCoeff a γ d d₁ k'₂ p₁ * ((Nat.lcm p₁.2.1 p₂.2.1 / p₁.2.1 : ℕ) : ℤ) -
  compTripleCoeff a γ d d₁ k'₂ p₂ * ((Nat.lcm p₁.2.1 p₂.2.1 / p₂.2.1 : ℕ) : ℤ)

def diagDiff (d₁ : ℕ) (p₁ p₂ : ℤ × ℕ × ℕ) : ℤ :=
  p₁.1 * (((d₁ * p₁.2.1 : ℕ) : ℤ) - (p₁.2.2 : ℤ)) * (p₂.2.1 : ℤ) * (p₂.2.2 : ℤ) -
  p₂.1 * (((d₁ * p₂.2.1 : ℕ) : ℤ) - (p₂.2.2 : ℤ)) * (p₁.2.1 : ℤ) * (p₁.2.2 : ℤ)

lemma compValidTriples_subset_validTriples (N : ℝ) (H δ δ₁ δ₂ d d₁ r₃ k'₂ : ℕ) :
    compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ ⊆ FouvryRadziwill.validTriples N H d d₁ r₃ :=
  Finset.filter_subset _ _

lemma compValidTriples_coprime_aux {N : ℝ} {H δ δ₁ δ₂ d d₁ r₃ k'₂ : ℕ} {p : ℤ × ℕ × ℕ}
    (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂) (hsm_d : FouvryRadziwill.IsSmoothOver d d₁)
    (hcop_k2g : Nat.Coprime k'₂ (δ * δ₁ * δ₂)) (hcop_k2d : Nat.Coprime k'₂ d)
    (hp : p ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂) :
    Nat.Coprime (δ * δ₁ * δ₂) p.2.1 ∧
    Nat.Coprime (δ * δ₁ * δ₂ * d * d₁) p.2.1 ∧
    Nat.Coprime (δ * δ₁ * δ₂ * d * d₁ * p.2.2) (p.2.1 * k'₂) := by
  obtain ⟨hp_v, hcn1_dd1, hcn2_q2, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, _, _, _, _, _, _, hcop_nu1_dd1, hcop_d1nu1_nu2, _⟩ :=
    FouvryRadziwill.validTriples_mem_props hp_v
  have hnu1_dd1 : Nat.Coprime p.2.1 (δ * δ₁) :=
    hcn1_dd1.coprime_dvd_left (dvd_mul_left p.2.1 (d * d₁))
  have hnu1_δ : Nat.Coprime p.2.1 δ := hnu1_dd1.coprime_dvd_right (dvd_mul_right δ δ₁)
  have hnu1_δ₂ : Nat.Coprime p.2.1 δ₂ := comp_coprime_of_isSmoothOver hs2 hnu1_δ
  have hγ_nu1 : Nat.Coprime (δ * δ₁ * δ₂) p.2.1 := (hnu1_dd1.mul_right hnu1_δ₂).symm
  have hγdd1_nu1 : Nat.Coprime (δ * δ₁ * δ₂ * d * d₁) p.2.1 := by
    have : δ * δ₁ * δ₂ * d * d₁ = (δ * δ₁ * δ₂) * (d * d₁) := by ring
    rw [this]
    exact hγ_nu1.mul_left hcop_nu1_dd1.symm
  have hnu2_nu1 : Nat.Coprime p.2.2 p.2.1 :=
    (hcop_d1nu1_nu2.coprime_dvd_left (dvd_mul_left p.2.1 d₁)).symm
  have hL1 : Nat.Coprime (δ * δ₁ * δ₂ * d * d₁ * p.2.2) p.2.1 :=
    hγdd1_nu1.mul_left hnu2_nu1
  have hd1_k2 : Nat.Coprime d₁ k'₂ := (comp_coprime_of_isSmoothOver hsm_d hcop_k2d).symm
  have hnu2_k2 : Nat.Coprime p.2.2 k'₂ :=
    (hcn2_q2.coprime_dvd_left (dvd_mul_left p.2.2 d)).coprime_dvd_right
      (dvd_mul_left k'₂ (δ * δ₂))
  have hL2 : Nat.Coprime (δ * δ₁ * δ₂ * d * d₁ * p.2.2) k'₂ :=
    ((hcop_k2g.symm.mul_left hcop_k2d.symm).mul_left hd1_k2).mul_left hnu2_k2
  exact ⟨hγ_nu1, hγdd1_nu1, hL1.mul_right hL2⟩

private lemma compWErr1Phase_eq_factored {M N : ℝ} {H δ δ₁ δ₂ d d₁ r₁ r₃ k'₁ k'₂ : ℕ}
    {a : ℤ} {t : ℝ} {p : ℤ × ℕ × ℕ}
    (hδ : 1 ≤ δ) (hδ₁ : 1 ≤ δ₁) (hδ₂ : 1 ≤ δ₂) (hk₁ : 1 ≤ k'₁) (hk₂ : 1 ≤ k'₂)
    (hs1 : FouvryRadziwill.IsSmoothOver δ δ₁) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hc_s12 : Nat.Coprime δ₁ δ₂)
    (hc_k1g : Nat.Coprime k'₁ (δ * δ₁ * δ₂)) (hc_k2g : Nat.Coprime k'₂ (δ * δ₁ * δ₂))
    (hc_k12 : Nat.Coprime k'₁ k'₂)
    (hd : 1 ≤ d) (hd₁ : 1 ≤ d₁) (hsm_d : FouvryRadziwill.IsSmoothOver d d₁)
    (hc_k2d : Nat.Coprime k'₂ d) (hc_k1_nu1 : Nat.Coprime k'₁ p.2.1)
    (hr₁ : k'₁ % (δ * δ₁ * δ₂ * d * d₁) = r₁)
    (hp : p ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂) :
    compWErr1Phase M a p.1 t (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) (d * d₁ * p.2.1) (d * p.2.2) =
      BettinChandee.eC
        ((((a * crtGammaSol δ δ₁ δ₂ (d * d₁ * p.2.1) (d * p.2.2) * p.1 *
          (BettinChandee.invVal (r₁ * k'₂) (δ * δ₁ * δ₂) : ℤ) : ℤ) : ℝ)) /
          ((δ * δ₁ * δ₂ : ℕ) : ℝ)) *
      BettinChandee.eC
        (-(((a * p.1 : ℤ) *
          (BettinChandee.invVal (p.2.1 * r₁ * k'₂) (δ * δ₁ * δ₂ * d * d₁) : ℤ) : ℤ) : ℝ) /
          ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℝ)) *
      BettinChandee.eC
        (FouvryRadziwill.phaseSlope M a t d d₁ p.2.1 * (p.1 : ℝ) /
          (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ))) *
      BettinChandee.eC
        (((compTripleCoeff a (δ * δ₁ * δ₂) d d₁ k'₂ p *
          (BettinChandee.invVal k'₁ (p.2.1 * k'₂) : ℤ) : ℤ) : ℝ) /
          ((p.2.1 * k'₂ : ℕ) : ℝ)) := by
  obtain ⟨hp_v, _, _, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hnu1_lo, _, hnu2_lo, _, _, _, hcop_nu1_dd1, hcop_d1nu1_nu2, _⟩ :=
    FouvryRadziwill.validTriples_mem_props hp_v
  have hc_k1_δ : Nat.Coprime k'₁ δ := hc_k1g.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
  have hc_k1_δ₂ : Nat.Coprime k'₁ δ₂ := hc_k1g.coprime_dvd_right (dvd_mul_left δ₂ (δ * δ₁))
  have hc_k2_δ : Nat.Coprime k'₂ δ := hc_k2g.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
  have hc_k2_δ₁ : Nat.Coprime k'₂ δ₁ := hc_k2g.coprime_dvd_right ⟨δ * δ₂, by ring⟩
  have hc_12 : Nat.Coprime (δ₁ * k'₁) (δ₂ * k'₂) :=
    (hc_s12.mul_right hc_k2_δ₁.symm).mul_left (hc_k1_δ₂.mul_right hc_k12)
  have hquniq := q_decomp_unique hδ hδ₁ hδ₂ hk₁ hk₂ hs1 hs2 hc_12 hc_k1_δ hc_k2_δ
  have hγ_eq : qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ * δ₁ * δ₂ := by
    unfold qGamma; rw [hquniq.1, hquniq.2.1, hquniq.2.2.1]
  have hnuniq := FouvryRadziwill.decomp_unique (n₁ := d * d₁ * p.2.1) (n₂ := d * p.2.2) rfl rfl
    hd hd₁ hnu1_lo hnu2_lo hsm_d (hcop_nu1_dd1.coprime_dvd_right (dvd_mul_right d d₁)) hcop_d1nu1_nu2
  have hmod_all : k'₁ ≡ r₁ [MOD δ * δ₁ * δ₂ * d * d₁] := by
    rw [← hr₁]; exact (Nat.mod_modEq k'₁ (δ * δ₁ * δ₂ * d * d₁)).symm
  have hmod_γ : k'₁ ≡ r₁ [MOD δ * δ₁ * δ₂] :=
    hmod_all.of_dvd ⟨d * d₁, by ring⟩
  have hinv_γ : BettinChandee.invVal (k'₁ * k'₂) (δ * δ₁ * δ₂) =
      BettinChandee.invVal (r₁ * k'₂) (δ * δ₁ * δ₂) :=
    BettinChandee.invVal_eq_of_modEq (hmod_γ.mul_right k'₂)
  have hinv_all : BettinChandee.invVal (p.2.1 * k'₁ * k'₂) (δ * δ₁ * δ₂ * d * d₁) =
      BettinChandee.invVal (p.2.1 * r₁ * k'₂) (δ * δ₁ * δ₂ * d * d₁) :=
    BettinChandee.invVal_eq_of_modEq ((hmod_all.mul_left p.2.1).mul_right k'₂)
  have hf12 :
      BettinChandee.eC (((a * p.1 : ℤ) : ℝ) / ((δ * δ₁ * δ₂ * d * d₁ * p.2.1 * k'₁ * k'₂ : ℕ) : ℝ)) *
        BettinChandee.eC (-(t * (p.1 : ℝ) * M / ((δ * δ₁ * δ₂ * k'₁ * k'₂ : ℕ) : ℝ))) =
      BettinChandee.eC
        (FouvryRadziwill.phaseSlope M a t d d₁ p.2.1 * (p.1 : ℝ) /
          (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ))) := by
    rw [← BettinChandee.eC_add]
    congr 1
    unfold FouvryRadziwill.phaseSlope
    have hγ0 : ((δ * δ₁ * δ₂ : ℕ) : ℝ) ≠ 0 := by
      have : 0 < δ * δ₁ * δ₂ := Nat.mul_pos (Nat.mul_pos hδ hδ₁) hδ₂
      positivity
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hd10 : (d₁ : ℝ) ≠ 0 := by positivity
    have hnu10 : (p.2.1 : ℝ) ≠ 0 := by positivity
    have hk10 : (k'₁ : ℝ) ≠ 0 := by positivity
    have hk20 : (k'₂ : ℝ) ≠ 0 := by positivity
    have hcast1 : ((δ * δ₁ * δ₂ * d * d₁ * p.2.1 * k'₁ * k'₂ : ℕ) : ℝ) =
        ((δ * δ₁ * δ₂ : ℕ) : ℝ) * (d : ℝ) * (d₁ : ℝ) * (p.2.1 : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ) := by
      push_cast; ring
    have hcast2 : ((δ * δ₁ * δ₂ * k'₁ * k'₂ : ℕ) : ℝ) =
        ((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ) := by
      push_cast; ring
    rw [hcast1, hcast2]
    push_cast
    field_simp [hγ0, hd0, hd10, hnu10, hk10, hk20]
    ring
  have hcop_u : Nat.Coprime (δ * δ₁ * δ₂ * d * d₁ * p.2.2) (p.2.1 * k'₂) :=
    (compValidTriples_coprime_aux hs2 hsm_d hc_k2g hc_k2d hp).2.2
  have hcop_k1m : Nat.Coprime k'₁ (p.2.1 * k'₂) := hc_k1_nu1.mul_right hc_k12
  have hf5 :
      BettinChandee.eC ((((a * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * p.1 *
        (BettinChandee.invVal (δ * δ₁ * δ₂ * d * d₁ * p.2.2 * k'₁) (p.2.1 * k'₂) : ℤ) : ℤ) : ℝ)) /
        ((p.2.1 * k'₂ : ℕ) : ℝ)) =
      BettinChandee.eC
        (((compTripleCoeff a (δ * δ₁ * δ₂) d d₁ k'₂ p *
          (BettinChandee.invVal k'₁ (p.2.1 * k'₂) : ℤ) : ℤ) : ℝ) /
          ((p.2.1 * k'₂ : ℕ) : ℝ)) := by
    unfold compTripleCoeff
    exact FouvryRadziwill.eC_invVal_mul_split (Nat.mul_pos hnu1_lo hk₂) hcop_u hcop_k1m
  unfold compWErr1Phase
  dsimp only
  change BettinChandee.eC (((a * p.1 : ℤ) : ℝ) /
        ((qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
          FouvryRadziwill.nGcd (d * d₁ * p.2.1) (d * p.2.2) *
          FouvryRadziwill.nSmooth (d * d₁ * p.2.1) (d * p.2.2) *
          FouvryRadziwill.nPrime1 (d * d₁ * p.2.1) (d * p.2.2) *
          qPrime1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
          qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) : ℕ) : ℝ)) *
      BettinChandee.eC (-(t * (p.1 : ℝ) * M /
        ((qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
          qPrime1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
          qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) : ℕ) : ℝ))) *
      BettinChandee.eC ((((a * crtGammaSol (qGcd (δ * δ₁ * k'₁) (δ * δ₂ * k'₂))
          (qSmooth1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂))
          (qSmooth2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂)) (d * d₁ * p.2.1) (d * p.2.2) * p.1 *
          (BettinChandee.invVal
            (qPrime1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) * qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂))
            (qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂)) : ℤ) : ℤ) : ℝ)) /
        ((qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) : ℕ) : ℝ)) *
      BettinChandee.eC (-(((a * p.1 : ℤ) *
          (BettinChandee.invVal
            (FouvryRadziwill.nPrime1 (d * d₁ * p.2.1) (d * p.2.2) *
              qPrime1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
              qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂))
            (qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
              FouvryRadziwill.nGcd (d * d₁ * p.2.1) (d * p.2.2) *
              FouvryRadziwill.nSmooth (d * d₁ * p.2.1) (d * p.2.2)) : ℤ) : ℤ) : ℝ) /
        ((qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
          FouvryRadziwill.nGcd (d * d₁ * p.2.1) (d * p.2.2) *
          FouvryRadziwill.nSmooth (d * d₁ * p.2.1) (d * p.2.2) : ℕ) : ℝ)) *
      BettinChandee.eC ((((a * (((FouvryRadziwill.nSmooth (d * d₁ * p.2.1) (d * p.2.2) *
            FouvryRadziwill.nPrime1 (d * d₁ * p.2.1) (d * p.2.2) : ℕ) : ℤ) -
          (FouvryRadziwill.nRed2 (d * d₁ * p.2.1) (d * p.2.2) : ℤ)) * p.1 *
          (BettinChandee.invVal
            (qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) *
              FouvryRadziwill.nGcd (d * d₁ * p.2.1) (d * p.2.2) *
              FouvryRadziwill.nSmooth (d * d₁ * p.2.1) (d * p.2.2) *
              FouvryRadziwill.nRed2 (d * d₁ * p.2.1) (d * p.2.2) *
              qPrime1 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂))
            (FouvryRadziwill.nPrime1 (d * d₁ * p.2.1) (d * p.2.2) *
              qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂)) : ℤ) : ℤ) : ℝ)) /
        ((FouvryRadziwill.nPrime1 (d * d₁ * p.2.1) (d * p.2.2) *
          qPrime2 (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) : ℕ) : ℝ)) = _
  rw [hγ_eq, hquniq.1, hquniq.2.1, hquniq.2.2.1, hquniq.2.2.2.1, hquniq.2.2.2.2,
    hnuniq.1, hnuniq.2.1, hnuniq.2.2.1, hnuniq.2.2.2, hf12, hinv_γ, hinv_all, hf5]
  ring

private lemma comp_inner_n1_n2_sum_eq {M N D : ℝ} {H δ δ₁ δ₂ k'₁ k'₂ : ℕ}
    {a : ℤ} {t : ℝ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hD : 1 ≤ D)
    (hδ : 1 ≤ δ) (hδ₁ : 1 ≤ δ₁) (hδ₂ : 1 ≤ δ₂) (hk₁ : 1 ≤ k'₁) (hk₂ : 1 ≤ k'₂)
    (hs1 : FouvryRadziwill.IsSmoothOver δ δ₁) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hc_s12 : Nat.Coprime δ₁ δ₂)
    (hc_k1g : Nat.Coprime k'₁ (δ * δ₁ * δ₂)) (hc_k2g : Nat.Coprime k'₂ (δ * δ₁ * δ₂))
    (hc_k12 : Nat.Coprime k'₁ k'₂) :
    (∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ : ℕ => Nat.Coprime n₁ (δ * δ₁ * k'₁)),
      ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ (δ * δ₂ * k'₂) ∧
          n₁ % δ = n₂ % δ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          compWErr1Phase M a h t (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) n₁ n₂) =
    ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
      ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
        ∑ r₃ ∈ Finset.range (d * d₁),
          if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
          else 0 := by
  let S_pair : Finset (ℕ × ℕ) :=
    ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)).filter (fun pair =>
      Nat.Coprime pair.1 (δ * δ₁ * k'₁) ∧
      Nat.Coprime pair.2 (δ * δ₂ * k'₂) ∧
      pair.1 % δ = pair.2 % δ ∧
      (FouvryRadziwill.nGcd pair.1 pair.2 : ℝ) ≤ D ∧
      (FouvryRadziwill.nSmooth pair.1 pair.2 : ℝ) ≤ D)
  let F_pair : ℕ × ℕ → ℂ := fun pair =>
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      β pair.1 * starRingEnd ℂ (β pair.2) *
        compWErr1Phase M a h t (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) pair.1 pair.2
  have hlhs :
      (∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ : ℕ => Nat.Coprime n₁ (δ * δ₁ * k'₁)),
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ (δ * δ₂ * k'₂) ∧
            n₁ % δ = n₂ % δ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            compWErr1Phase M a h t (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) n₁ n₂) =
      ∑ pair ∈ S_pair, F_pair pair := by
    dsimp only [S_pair]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    by_cases hc1 : Nat.Coprime n₁ (δ * δ₁ * k'₁)
    · rw [ite_eq_left hc1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases hc2 : Nat.Coprime n₂ (δ * δ₂ * k'₂) ∧ n₁ % δ = n₂ % δ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D
      · have hcond : Nat.Coprime n₁ (δ * δ₁ * k'₁) ∧ Nat.Coprime n₂ (δ * δ₂ * k'₂) ∧
            n₁ % δ = n₂ % δ ∧ (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧
            (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D := ⟨hc1, hc2⟩
        rw [ite_eq_left hc2, ite_eq_left hcond, Finset.mul_sum]
      · have hcond : ¬ (Nat.Coprime n₁ (δ * δ₁ * k'₁) ∧ Nat.Coprime n₂ (δ * δ₂ * k'₂) ∧
            n₁ % δ = n₂ % δ ∧ (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧
            (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D) := fun h => hc2 h.2
        rw [ite_eq_right hc2, ite_eq_right hcond]
    · rw [ite_eq_right hc1]
      symm
      refine Finset.sum_eq_zero fun n₂ _ => ?_
      exact ite_eq_right (fun h => hc1 h.1)
  rw [hlhs]
  let idx : ℕ × ℕ → ℕ × ℕ × ℕ := fun pair =>
    (FouvryRadziwill.nGcd pair.1 pair.2, FouvryRadziwill.nSmooth pair.1 pair.2,
      FouvryRadziwill.nPrime1 pair.1 pair.2 %
        (FouvryRadziwill.nGcd pair.1 pair.2 * FouvryRadziwill.nSmooth pair.1 pair.2))
  let D_idx : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 ⌊D⌋₊).biUnion fun d =>
      ((Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁)).biUnion fun d₁ =>
        (Finset.range (d * d₁)).image fun r₃ => (d, d₁, r₃)
  have hmaps : ∀ pair ∈ S_pair, idx pair ∈ D_idx := by
    intro pair hpair
    obtain ⟨hprod, _, _, _, hd_le, hd1_le⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hn1, _⟩ := Finset.mem_product.mp hprod
    have hn1_pos : 1 ≤ pair.1 := FouvryRadziwill.dyadic2_pos (by linarith only [hN]) hn1
    have hd_pos : 1 ≤ FouvryRadziwill.nGcd pair.1 pair.2 := FouvryRadziwill.nGcd_pos hn1_pos
    have hd1_pos : 1 ≤ FouvryRadziwill.nSmooth pair.1 pair.2 := FouvryRadziwill.nSmooth_pos hn1_pos
    have hd_fl : FouvryRadziwill.nGcd pair.1 pair.2 ≤ ⌊D⌋₊ :=
      (Nat.le_floor_iff (by linarith only [hD])).mpr hd_le
    have hd1_fl : FouvryRadziwill.nSmooth pair.1 pair.2 ≤ ⌊D⌋₊ :=
      (Nat.le_floor_iff (by linarith only [hD])).mpr hd1_le
    have hsm : FouvryRadziwill.IsSmoothOver (FouvryRadziwill.nGcd pair.1 pair.2)
        (FouvryRadziwill.nSmooth pair.1 pair.2) :=
      fun p hp hpd => FouvryRadziwill.nSmooth_prime_dvd hn1_pos hp hpd
    refine Finset.mem_biUnion.mpr ⟨FouvryRadziwill.nGcd pair.1 pair.2,
      Finset.mem_Icc.mpr ⟨hd_pos, hd_fl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨FouvryRadziwill.nSmooth pair.1 pair.2,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, hd1_fl⟩, hsm⟩, ?_⟩
    refine Finset.mem_image.mpr
      ⟨FouvryRadziwill.nPrime1 pair.1 pair.2 %
        (FouvryRadziwill.nGcd pair.1 pair.2 * FouvryRadziwill.nSmooth pair.1 pair.2),
       Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd_pos hd1_pos)), rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbiu :
      ∑ key ∈ D_idx, ∑ pair ∈ S_pair.filter (fun pair => idx pair = key), F_pair pair =
      ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
          ∑ r₃ ∈ Finset.range (d * d₁),
            ∑ pair ∈ S_pair.filter (fun pair => idx pair = (d, d₁, r₃)), F_pair pair := by
    dsimp only [D_idx]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ h; simpa using h
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (by simpa using (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) heq).symm)
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (by simpa using (congrArg Prod.fst heq).symm)
  rw [hbiu]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun d₁ hd₁ =>
    Finset.sum_congr rfl fun r₃ _ => ?_
  have hd_lo : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_hi : d ≤ ⌊D⌋₊ := (Finset.mem_Icc.mp hd).2
  have hd1_lo : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
  have hd1_hi : d₁ ≤ ⌊D⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
  have hsm_d : FouvryRadziwill.IsSmoothOver d d₁ := (Finset.mem_filter.mp hd₁).2
  by_cases hck : Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁)
  · rw [ite_eq_left hck]
    let V_nu : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 ⌊2 * N⌋₊) ×ˢ (Finset.Icc 1 ⌊2 * N⌋₊)).filter (fun nu =>
        d * d₁ * nu.1 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
        d * nu.2 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
        Nat.Coprime nu.1 (d * d₁) ∧
        Nat.Coprime (d₁ * nu.1) nu.2 ∧
        nu.1 % (d * d₁) = r₃ ∧
        Nat.Coprime (d * d₁ * nu.1) (δ * δ₁) ∧
        Nat.Coprime (d * nu.2) (δ * δ₂ * k'₂) ∧
        (d * d₁ * nu.1) % δ = (d * nu.2) % δ)
    have hbij :
        ∑ pair ∈ S_pair.filter (fun pair => idx pair = (d, d₁, r₃)), F_pair pair =
        ∑ nu ∈ V_nu.filter (fun nu => Nat.Coprime k'₁ nu.1), F_pair (d * d₁ * nu.1, d * nu.2) := by
      refine (Finset.sum_bij (fun (nu : ℕ × ℕ) _ => (d * d₁ * nu.1, d * nu.2)) ?_ ?_ ?_ ?_).symm
      · intro nu hnu
        obtain ⟨hV, hck1_nu1⟩ := Finset.mem_filter.mp hnu
        obtain ⟨hprod, hn1, hn2, hcop1, hcop2, hmod, hc_n1dd, hc_n2q2, hmodδ⟩ :=
          Finset.mem_filter.mp hV
        obtain ⟨hnu1, hnu2⟩ := Finset.mem_product.mp hprod
        have huniq := FouvryRadziwill.decomp_unique (n₁ := d * d₁ * nu.1) (n₂ := d * nu.2) rfl rfl
          hd_lo hd1_lo (Finset.mem_Icc.mp hnu1).1 (Finset.mem_Icc.mp hnu2).1 hsm_d
          (hcop1.coprime_dvd_right (dvd_mul_right d d₁)) hcop2
        have hc_n1q1 : Nat.Coprime (d * d₁ * nu.1) (δ * δ₁ * k'₁) :=
          hc_n1dd.mul_right (hck.2.symm.mul_left hck1_nu1.symm)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hn1, hn2⟩, hc_n1q1, hc_n2q2, hmodδ, ?_, ?_⟩, ?_⟩
        · rw [huniq.1]; exact (Nat.le_floor_iff (by linarith only [hD])).mp hd_hi
        · rw [huniq.2.1]; exact (Nat.le_floor_iff (by linarith only [hD])).mp hd1_hi
        · dsimp only [idx]; rw [huniq.1, huniq.2.1, huniq.2.2.1, hmod]
      · intro nu1 _ nu2 _ heq
        have h1 : d * d₁ * nu1.1 = d * d₁ * nu2.1 := congrArg Prod.fst heq
        have h2 : d * nu1.2 = d * nu2.2 := congrArg Prod.snd heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_lo hd1_lo) h1)
          (Nat.eq_of_mul_eq_mul_left hd_lo h2)
      · intro pair hpair
        obtain ⟨hS, hidx⟩ := Finset.mem_filter.mp hpair
        obtain ⟨hprod, hc_n1q1, hc_n2q2, hmodδ, _, _⟩ := Finset.mem_filter.mp hS
        obtain ⟨hn1, hn2⟩ := Finset.mem_product.mp hprod
        have hn1_pos : 1 ≤ pair.1 := FouvryRadziwill.dyadic2_pos (by linarith only [hN]) hn1
        have hn2_pos : 1 ≤ pair.2 := FouvryRadziwill.dyadic2_pos (by linarith only [hN]) hn2
        have hgd : FouvryRadziwill.nGcd pair.1 pair.2 = d := congrArg Prod.fst hidx
        have hsm_eq : FouvryRadziwill.nSmooth pair.1 pair.2 = d₁ := congrArg (fun z => z.2.1) hidx
        have hmod_eq : FouvryRadziwill.nPrime1 pair.1 pair.2 % (d * d₁) = r₃ := by
          have h := congrArg (fun z => z.2.2) hidx
          dsimp only [idx] at h
          rwa [hgd, hsm_eq] at h
        have hn1_eq : pair.1 = d * d₁ * FouvryRadziwill.nPrime1 pair.1 pair.2 := by
          have h := FouvryRadziwill.n1_eq_decomp (n₂ := pair.2) hn1_pos
          rwa [hgd, hsm_eq] at h
        have hn2_eq : pair.2 = d * FouvryRadziwill.nRed2 pair.1 pair.2 := by
          have h := FouvryRadziwill.n2_eq_decomp (n₁ := pair.1) (n₂ := pair.2)
          rwa [hgd] at h
        have hnu1_pos : 1 ≤ FouvryRadziwill.nPrime1 pair.1 pair.2 :=
          FouvryRadziwill.nPrime1_pos hn1_pos
        have hnu2_pos : 1 ≤ FouvryRadziwill.nRed2 pair.1 pair.2 :=
          FouvryRadziwill.nRed2_pos hn2_pos
        have hnu1_hi : FouvryRadziwill.nPrime1 pair.1 pair.2 ≤ ⌊2 * N⌋₊ := by
          have h1 := (Finset.mem_Ioc.mp hn1).2
          have h2 : FouvryRadziwill.nPrime1 pair.1 pair.2 ≤
              d * d₁ * FouvryRadziwill.nPrime1 pair.1 pair.2 :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hd_lo hd1_lo)
          omega
        have hnu2_hi : FouvryRadziwill.nRed2 pair.1 pair.2 ≤ ⌊2 * N⌋₊ := by
          have h1 := (Finset.mem_Ioc.mp hn2).2
          have h2 : FouvryRadziwill.nRed2 pair.1 pair.2 ≤ d * FouvryRadziwill.nRed2 pair.1 pair.2 :=
            Nat.le_mul_of_pos_left _ hd_lo
          omega
        have hcop1 : Nat.Coprime (FouvryRadziwill.nPrime1 pair.1 pair.2) (d * d₁) := by
          rw [← hgd, ← hsm_eq]
          exact (FouvryRadziwill.nPrime1_coprime_nGcd hn1_pos).mul_right
            (FouvryRadziwill.nPrime1_coprime_nSmooth hn1_pos)
        have hcop2 : Nat.Coprime (d₁ * FouvryRadziwill.nPrime1 pair.1 pair.2)
            (FouvryRadziwill.nRed2 pair.1 pair.2) := by
          rw [← hsm_eq]
          exact FouvryRadziwill.nSmooth_mul_nPrime1_coprime_nRed2 hn1_pos
        have hc_n1dd : Nat.Coprime (d * d₁ * FouvryRadziwill.nPrime1 pair.1 pair.2) (δ * δ₁) := by
          rw [← hn1_eq]
          exact hc_n1q1.coprime_dvd_right (dvd_mul_right (δ * δ₁) k'₁)
        have hc_k1nu1 : Nat.Coprime k'₁ (FouvryRadziwill.nPrime1 pair.1 pair.2) := by
          have h1 : Nat.Coprime pair.1 k'₁ :=
            hc_n1q1.coprime_dvd_right (dvd_mul_left k'₁ (δ * δ₁))
          rw [hn1_eq] at h1
          exact (h1.coprime_dvd_left (dvd_mul_left _ (d * d₁))).symm
        refine ⟨(FouvryRadziwill.nPrime1 pair.1 pair.2, FouvryRadziwill.nRed2 pair.1 pair.2),
          ?_, Prod.ext hn1_eq.symm hn2_eq.symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hnu1_pos, hnu1_hi⟩, Finset.mem_Icc.mpr ⟨hnu2_pos, hnu2_hi⟩⟩,
          hn1_eq ▸ hn1, hn2_eq ▸ hn2, hcop1, hcop2, hmod_eq, hc_n1dd, hn2_eq ▸ hc_n2q2,
          hn1_eq ▸ hn2_eq ▸ hmodδ⟩, hc_k1nu1⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_filter]
    have hprod_eq : compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ =
        ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)) ×ˢ V_nu := by
      ext p
      simp only [compValidTriples, FouvryRadziwill.validTriples, V_nu,
        Finset.mem_filter, Finset.mem_product]
      tauto
    unfold compInnerSum
    rw [hprod_eq, Finset.sum_product]
    dsimp only [F_pair]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun nu hnu => ?_
    by_cases hck1 : Nat.Coprime k'₁ nu.1
    · rw [ite_eq_left hck1]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hp_mem : (h, nu) ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ := by
        rw [hprod_eq]; exact Finset.mem_product.mpr ⟨hh, hnu⟩
      rw [ite_eq_left hck1]
      have hph := compWErr1Phase_eq_factored (M := M) (a := a) (t := t)
        hδ hδ₁ hδ₂ hk₁ hk₂ hs1 hs2 hc_s12 hc_k1g hc_k2g hc_k12
        hd_lo hd1_lo hsm_d hck.1 hck1 rfl hp_mem
      dsimp only at hph
      dsimp only [compTripleWeight]
      rw [hph]
      ring
    · rw [ite_eq_right hck1]
      symm
      refine Finset.sum_eq_zero fun h _ => ite_eq_right hck1
  · rw [ite_eq_right hck]
    refine Finset.sum_eq_zero fun pair hpair => ?_
    obtain ⟨hS, hidx⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hprod, hc_n1q1, hc_n2q2, _, _, _⟩ := Finset.mem_filter.mp hS
    obtain ⟨hn1, _⟩ := Finset.mem_product.mp hprod
    have hn1_pos : 1 ≤ pair.1 := FouvryRadziwill.dyadic2_pos (by linarith only [hN]) hn1
    have hgd : FouvryRadziwill.nGcd pair.1 pair.2 = d := congrArg Prod.fst hidx
    have hsm_eq : FouvryRadziwill.nSmooth pair.1 pair.2 = d₁ := congrArg (fun z => z.2.1) hidx
    have hd_dvd_n2 : d ∣ pair.2 := by
      have h := FouvryRadziwill.n2_eq_decomp (n₁ := pair.1) (n₂ := pair.2)
      rw [hgd] at h
      exact ⟨FouvryRadziwill.nRed2 pair.1 pair.2, h⟩
    have hdd1_dvd_n1 : d * d₁ ∣ pair.1 := by
      have h := FouvryRadziwill.n1_eq_decomp (n₂ := pair.2) hn1_pos
      rw [hgd, hsm_eq] at h
      exact ⟨FouvryRadziwill.nPrime1 pair.1 pair.2, h⟩
    have hc_k2d : Nat.Coprime k'₂ d :=
      ((hc_n2q2.coprime_dvd_left hd_dvd_n2).coprime_dvd_right (dvd_mul_left k'₂ (δ * δ₂))).symm
    have hc_k1dd1 : Nat.Coprime k'₁ (d * d₁) :=
      ((hc_n1q1.coprime_dvd_left hdd1_dvd_n1).coprime_dvd_right (dvd_mul_left k'₁ (δ * δ₁))).symm
    exact absurd ⟨hc_k2d, hc_k1dd1⟩ hck

lemma compWErr1Core_eq_sum_innerSum {M N Q D : ℝ} {H : ℕ} {a : ℤ} {t : ℝ} {c β : ℕ → ℂ}
    (hN : 2 ≤ N) (hD : 1 ≤ D) :
    compWErr1Core M N Q D H a t c β =
      ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ δ₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁),
          ∑ δ₂ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
              FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂),
            (1 / ((δ * δ₁ * δ₂ : ℕ) : ℂ)) *
            ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
              ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
                ∑ r₃ ∈ Finset.range (d * d₁),
                  ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                    ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                      (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                      ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                        (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                        compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁ := by
  unfold compWErr1Core
  let Q_pair : Finset (ℕ × ℕ) :=
    ((compSet Q a) ×ˢ (compSet Q a)).filter (fun qp =>
      (qGcd qp.1 qp.2 : ℝ) ≤ D ∧
      (qSmooth1 qp.1 qp.2 : ℝ) ≤ D ∧
      (qSmooth2 qp.1 qp.2 : ℝ) ≤ D)
  let G_q : ℕ × ℕ → ℂ := fun qp =>
    (c qp.1 * starRingEnd ℂ (c qp.2)) /
      (((qGamma qp.1 qp.2 * qPrime1 qp.1 qp.2 * qPrime2 qp.1 qp.2 : ℕ) : ℝ) : ℂ) *
    ∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ : ℕ => Nat.Coprime n₁ qp.1),
      ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ qp.2 ∧
          n₁ % qGcd qp.1 qp.2 = n₂ % qGcd qp.1 qp.2 ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          compWErr1Phase M a h t qp.1 qp.2 n₁ n₂
  have hlhs_q :
      (∑ q₁ ∈ compSet Q a,
        ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
            (qGcd q₁ q₂ : ℝ) ≤ D ∧
            (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧
            (qSmooth2 q₁ q₂ : ℝ) ≤ D),
          G_q (q₁, q₂)) =
      ∑ qp ∈ Q_pair, G_q qp := by
    dsimp only [Q_pair]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_filter]
  change (∑ q₁ ∈ compSet Q a,
      ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧
          (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧
          (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        G_q (q₁, q₂)) = _
  rw [hlhs_q]
  let qIdx : ℕ × ℕ → ℕ × ℕ × ℕ := fun qp =>
    (qGcd qp.1 qp.2, qSmooth1 qp.1 qp.2, qSmooth2 qp.1 qp.2)
  let Q_idx : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 ⌊D⌋₊).biUnion fun δ =>
      ((Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁)).biUnion fun δ₁ =>
        ((Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
          FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂)).image fun δ₂ => (δ, δ₁, δ₂)
  have hmaps_q : ∀ qp ∈ Q_pair, qIdx qp ∈ Q_idx := by
    intro qp hqp
    obtain ⟨hprod, hδ_le, hδ1_le, hδ2_le⟩ := Finset.mem_filter.mp hqp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
    have hq1_pos : 1 ≤ qp.1 := (Finset.mem_filter.mp hq1).2.1
    have hq2_pos : 1 ≤ qp.2 := (Finset.mem_filter.mp hq2).2.1
    obtain ⟨hδ_pos, hδ1_pos, hδ2_pos, _, _, _⟩ := q_decomp_pos hq1_pos hq2_pos
    obtain ⟨hs1, hs2⟩ := qSmooth_isSmooth hq1_pos hq2_pos
    obtain ⟨hc12, _, _, _, _⟩ := q_decomp_coprime hq1_pos hq2_pos
    refine Finset.mem_biUnion.mpr ⟨qGcd qp.1 qp.2,
      Finset.mem_Icc.mpr ⟨hδ_pos, (Nat.le_floor_iff (by linarith only [hD])).mpr hδ_le⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨qSmooth1 qp.1 qp.2, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hδ1_pos, (Nat.le_floor_iff (by linarith only [hD])).mpr hδ1_le⟩, hs1⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨qSmooth2 qp.1 qp.2, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hδ2_pos, (Nat.le_floor_iff (by linarith only [hD])).mpr hδ2_le⟩,
        hs2, hc12⟩, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_q]
  have hbiu_q :
      ∑ key ∈ Q_idx, ∑ qp ∈ Q_pair.filter (fun qp => qIdx qp = key), G_q qp =
      ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ δ₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁),
          ∑ δ₂ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
              FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂),
            ∑ qp ∈ Q_pair.filter (fun qp => qIdx qp = (δ, δ₁, δ₂)), G_q qp := by
    dsimp only [Q_idx]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun δ₁ _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ h; simpa using h
      · intro δ₁ _ δ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (by simpa using (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) heq).symm)
    · intro δ₁ _ δ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (by simpa using (congrArg Prod.fst heq).symm)
  rw [hbiu_q]
  refine Finset.sum_congr rfl fun δ hδ => Finset.sum_congr rfl fun δ₁ hδ₁ =>
    Finset.sum_congr rfl fun δ₂ hδ₂ => ?_
  have hδ_lo : 1 ≤ δ := (Finset.mem_Icc.mp hδ).1
  have hδ_hi : δ ≤ ⌊D⌋₊ := (Finset.mem_Icc.mp hδ).2
  have hδ1_lo : 1 ≤ δ₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ₁).1).1
  have hδ1_hi : δ₁ ≤ ⌊D⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ₁).1).2
  have hs1 : FouvryRadziwill.IsSmoothOver δ δ₁ := (Finset.mem_filter.mp hδ₁).2
  have hδ2_lo : 1 ≤ δ₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ₂).1).1
  have hδ2_hi : δ₂ ≤ ⌊D⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ₂).1).2
  have hs2 : FouvryRadziwill.IsSmoothOver δ δ₂ := (Finset.mem_filter.mp hδ₂).2.1
  have hc_s12 : Nat.Coprime δ₁ δ₂ := (Finset.mem_filter.mp hδ₂).2.2
  let K2_all : Finset ℕ :=
    (Finset.Icc (⌊Q⌋₊ / (δ * δ₂)) (⌊2 * Q⌋₊ / (δ * δ₂))).filter (fun k'₂ =>
      δ * δ₂ * k'₂ ∈ compSet Q a ∧ Nat.Coprime k'₂ (δ * δ₁ * δ₂))
  let K1_all : ℕ → Finset ℕ := fun k'₂ =>
    (Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun k'₁ =>
      δ * δ₁ * k'₁ ∈ compSet Q a ∧ Nat.Coprime k'₁ (δ * δ₁ * δ₂) ∧ Nat.Coprime k'₁ k'₂)
  let K12 : Finset (ℕ × ℕ) :=
    ((Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))) ×ˢ
      (Finset.Icc (⌊Q⌋₊ / (δ * δ₂)) (⌊2 * Q⌋₊ / (δ * δ₂)))).filter (fun kk =>
      δ * δ₁ * kk.1 ∈ compSet Q a ∧ δ * δ₂ * kk.2 ∈ compSet Q a ∧
      Nat.Coprime kk.1 (δ * δ₁ * δ₂) ∧ Nat.Coprime kk.2 (δ * δ₁ * δ₂) ∧
      Nat.Coprime kk.1 kk.2)
  have hbij_q :
      ∑ qp ∈ Q_pair.filter (fun qp => qIdx qp = (δ, δ₁, δ₂)), G_q qp =
      ∑ kk ∈ K12, G_q (δ * δ₁ * kk.1, δ * δ₂ * kk.2) := by
    refine (Finset.sum_bij (fun (kk : ℕ × ℕ) _ => (δ * δ₁ * kk.1, δ * δ₂ * kk.2)) ?_ ?_ ?_ ?_).symm
    · intro kk hkk
      obtain ⟨_, hq1, hq2, hck1, hck2, hck12⟩ := Finset.mem_filter.mp hkk
      have hk1_pos : 1 ≤ kk.1 := by
        have h1 : 1 ≤ δ * δ₁ * kk.1 := (Finset.mem_filter.mp hq1).2.1
        by_contra h0; push Not at h0; interval_cases kk.1; simp at h1
      have hk2_pos : 1 ≤ kk.2 := by
        have h1 : 1 ≤ δ * δ₂ * kk.2 := (Finset.mem_filter.mp hq2).2.1
        by_contra h0; push Not at h0; interval_cases kk.2; simp at h1
      have hc_k1_δ : Nat.Coprime kk.1 δ := hck1.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
      have hc_k1_δ₂ : Nat.Coprime kk.1 δ₂ := hck1.coprime_dvd_right (dvd_mul_left δ₂ (δ * δ₁))
      have hc_k2_δ : Nat.Coprime kk.2 δ := hck2.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
      have hc_k2_δ₁ : Nat.Coprime kk.2 δ₁ := hck2.coprime_dvd_right ⟨δ * δ₂, by ring⟩
      have hc_12 : Nat.Coprime (δ₁ * kk.1) (δ₂ * kk.2) :=
        (hc_s12.mul_right hc_k2_δ₁.symm).mul_left (hc_k1_δ₂.mul_right hck12)
      have hu := q_decomp_unique hδ_lo hδ1_lo hδ2_lo hk1_pos hk2_pos hs1 hs2 hc_12 hc_k1_δ hc_k2_δ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1, hq2⟩,
        ?_, ?_, ?_⟩, ?_⟩
      · rw [hu.1]; exact (Nat.le_floor_iff (by linarith only [hD])).mp hδ_hi
      · rw [hu.2.1]; exact (Nat.le_floor_iff (by linarith only [hD])).mp hδ1_hi
      · rw [hu.2.2.1]; exact (Nat.le_floor_iff (by linarith only [hD])).mp hδ2_hi
      · dsimp only [qIdx]; rw [hu.1, hu.2.1, hu.2.2.1]
    · intro kk1 _ kk2 _ heq
      have h1 : δ * δ₁ * kk1.1 = δ * δ₁ * kk2.1 := congrArg Prod.fst heq
      have h2 : δ * δ₂ * kk1.2 = δ * δ₂ * kk2.2 := congrArg Prod.snd heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hδ_lo hδ1_lo) h1)
        (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hδ_lo hδ2_lo) h2)
    · intro qp hqp
      obtain ⟨hQ, hidx⟩ := Finset.mem_filter.mp hqp
      obtain ⟨hprod, _, _, _⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
      have hq1_pos : 1 ≤ qp.1 := (Finset.mem_filter.mp hq1).2.1
      have hq2_pos : 1 ≤ qp.2 := (Finset.mem_filter.mp hq2).2.1
      have hδ_eq : qGcd qp.1 qp.2 = δ := congrArg Prod.fst hidx
      have hδ1_eq : qSmooth1 qp.1 qp.2 = δ₁ := congrArg (fun z => z.2.1) hidx
      have hδ2_eq : qSmooth2 qp.1 qp.2 = δ₂ := congrArg (fun z => z.2.2) hidx
      have hq1_eq : qp.1 = δ * δ₁ * qPrime1 qp.1 qp.2 := by
        have h := q1_eq_decomp hq1_pos hq2_pos
        rwa [hδ_eq, hδ1_eq] at h
      have hq2_eq : qp.2 = δ * δ₂ * qPrime2 qp.1 qp.2 := by
        have h := q2_eq_decomp hq1_pos hq2_pos
        rwa [hδ_eq, hδ2_eq] at h
      have hγ_eq : qGamma qp.1 qp.2 = δ * δ₁ * δ₂ := by
        unfold qGamma; rw [hδ_eq, hδ1_eq, hδ2_eq]
      obtain ⟨_, hc_k12, hc_k1g, hc_k2g, _⟩ := q_decomp_coprime hq1_pos hq2_pos
      rw [hγ_eq] at hc_k1g hc_k2g
      have hq1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1
      have hq2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1
      have hk1_I : qPrime1 qp.1 qp.2 ∈ Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁)) := by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have h := Nat.div_le_div_right (c := δ * δ₁) (hq1_eq ▸ hq1_I.1)
          rwa [Nat.mul_div_cancel_left _ (Nat.mul_pos hδ_lo hδ1_lo)] at h
        · have h := Nat.div_le_div_right (c := δ * δ₁) (hq1_eq ▸ hq1_I.2)
          rwa [Nat.mul_div_cancel_left _ (Nat.mul_pos hδ_lo hδ1_lo)] at h
      have hk2_I : qPrime2 qp.1 qp.2 ∈ Finset.Icc (⌊Q⌋₊ / (δ * δ₂)) (⌊2 * Q⌋₊ / (δ * δ₂)) := by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have h := Nat.div_le_div_right (c := δ * δ₂) (hq2_eq ▸ hq2_I.1)
          rwa [Nat.mul_div_cancel_left _ (Nat.mul_pos hδ_lo hδ2_lo)] at h
        · have h := Nat.div_le_div_right (c := δ * δ₂) (hq2_eq ▸ hq2_I.2)
          rwa [Nat.mul_div_cancel_left _ (Nat.mul_pos hδ_lo hδ2_lo)] at h
      refine ⟨(qPrime1 qp.1 qp.2, qPrime2 qp.1 qp.2), ?_, Prod.ext hq1_eq.symm hq2_eq.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk1_I, hk2_I⟩,
        hq1_eq ▸ hq1, hq2_eq ▸ hq2, hc_k1g, hc_k2g, hc_k12⟩
    · intro _ _; rfl
  rw [hbij_q]
  have hK12_rewrite :
      ∑ kk ∈ K12, G_q (δ * δ₁ * kk.1, δ * δ₂ * kk.2) =
      (1 / ((δ * δ₁ * δ₂ : ℕ) : ℂ)) *
      ∑ k'₂ ∈ K2_all, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
        ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
          ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
                  compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
                else 0 := by
    have hsplit_K12 :
        ∑ kk ∈ K12, G_q (δ * δ₁ * kk.1, δ * δ₂ * kk.2) =
        ∑ k'₂ ∈ K2_all, ∑ k'₁ ∈ K1_all k'₂, G_q (δ * δ₁ * k'₁, δ * δ₂ * k'₂) := by
      dsimp only [K12, K2_all, K1_all]
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k'₂ _ => ?_
      by_cases h2 : δ * δ₂ * k'₂ ∈ compSet Q a ∧ Nat.Coprime k'₂ (δ * δ₁ * δ₂)
      · rw [ite_eq_left h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k'₁ _ => ?_
        by_cases h1 : δ * δ₁ * k'₁ ∈ compSet Q a ∧ Nat.Coprime k'₁ (δ * δ₁ * δ₂) ∧
            Nat.Coprime k'₁ k'₂
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h2.1, h1.2.1, h2.2, h1.2.2⟩]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.2.1, h.2.2.2.2⟩)]
      · rw [ite_eq_right h2]
        refine Finset.sum_eq_zero fun k'₁ _ => ite_eq_right (fun h => h2 ⟨h.2.1, h.2.2.2.1⟩)
    rw [hsplit_K12, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k'₂ hk₂ => ?_
    obtain ⟨_, hq2, hck2⟩ := Finset.mem_filter.mp hk₂
    have hk2_pos : 1 ≤ k'₂ := by
      have h1 : 1 ≤ δ * δ₂ * k'₂ := (Finset.mem_filter.mp hq2).2.1
      by_contra h0; push Not at h0; interval_cases k'₂; simp at h1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k'₁ hk₁ => ?_
    obtain ⟨_, hq1, hck1, hck12⟩ := Finset.mem_filter.mp hk₁
    have hk1_pos : 1 ≤ k'₁ := by
      have h1 : 1 ≤ δ * δ₁ * k'₁ := (Finset.mem_filter.mp hq1).2.1
      by_contra h0; push Not at h0; interval_cases k'₁; simp at h1
    have hc_k1_δ : Nat.Coprime k'₁ δ := hck1.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
    have hc_k1_δ₂ : Nat.Coprime k'₁ δ₂ := hck1.coprime_dvd_right (dvd_mul_left δ₂ (δ * δ₁))
    have hc_k2_δ : Nat.Coprime k'₂ δ := hck2.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
    have hc_k2_δ₁ : Nat.Coprime k'₂ δ₁ := hck2.coprime_dvd_right ⟨δ * δ₂, by ring⟩
    have hc_12 : Nat.Coprime (δ₁ * k'₁) (δ₂ * k'₂) :=
      (hc_s12.mul_right hc_k2_δ₁.symm).mul_left (hc_k1_δ₂.mul_right hck12)
    have hu := q_decomp_unique hδ_lo hδ1_lo hδ2_lo hk1_pos hk2_pos hs1 hs2 hc_12 hc_k1_δ hc_k2_δ
    have hγ_eq : qGamma (δ * δ₁ * k'₁) (δ * δ₂ * k'₂) = δ * δ₁ * δ₂ := by
      unfold qGamma; rw [hu.1, hu.2.1, hu.2.2.1]
    dsimp only [G_q]
    rw [hγ_eq, hu.1, hu.2.2.2.1, hu.2.2.2.2]
    rw [comp_inner_n1_n2_sum_eq hN hD hδ_lo hδ1_lo hδ2_lo hk1_pos hk2_pos hs1 hs2 hc_s12
      hck1 hck2 hck12]
    have hcast : (((δ * δ₁ * δ₂ * k'₁ * k'₂ : ℕ) : ℝ) : ℂ) =
        ((δ * δ₁ * δ₂ : ℕ) : ℂ) * (k'₁ : ℂ) * (k'₂ : ℂ) := by push_cast; ring
    rw [hcast]
    ring
  rw [hK12_rewrite]
  apply congrArg ((1 / ((δ * δ₁ * δ₂ : ℕ) : ℂ)) * ·)
  -- Pull d, d₁, r₃ out of k'₂ and k'₁
  have hpull :
      ∑ k'₂ ∈ K2_all, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
        ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
          ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                (if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
                  compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
                else 0) =
      ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
          ∑ r₃ ∈ Finset.range (d * d₁),
            ∑ k'₂ ∈ K2_all, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
              ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                (if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
                  compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
                else 0) := by
    have hinner : ∀ k'₂ ∈ K2_all,
        ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
          ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                (if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
                  compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
                else 0) =
        ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
          ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
            ∑ r₃ ∈ Finset.range (d * d₁),
              ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                (if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
                  compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
                else 0) := by
      intro k'₂ _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k'₂ hk₂ => by rw [hinner k'₂ hk₂]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
  rw [hpull]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun d₁ hd₁ =>
    Finset.sum_congr rfl fun r₃ _ => ?_
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd1_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
  have hmod_pos : 0 < δ * δ₁ * δ₂ * d * d₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hδ_lo hδ1_lo) hδ2_lo) hd_pos) hd1_pos
  have hk2_filt :
      ∑ k'₂ ∈ K2_all, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
        ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
          (if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
          else 0) =
      ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
        ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
          ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁ := by
    have hK2_eq : compK2Set Q a δ δ₁ δ₂ d = K2_all.filter (fun k'₂ => Nat.Coprime k'₂ d) := by
      ext k'₂
      simp only [compK2Set, K2_all, Finset.mem_filter]
      tauto
    rw [hK2_eq]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k'₂ _ => ?_
    by_cases hck2d : Nat.Coprime k'₂ d
    · rw [ite_eq_left hck2d]
      apply congrArg ((starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) * ·)
      let K1_dd1 := (K1_all k'₂).filter (fun k'₁ => Nat.Coprime k'₁ (d * d₁))
      have h1 :
          ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
            (if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
              compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
            else 0) =
          ∑ k'₁ ∈ K1_dd1, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁ := by
        dsimp only [K1_dd1]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k'₁ _ => ?_
        by_cases hck1d : Nat.Coprime k'₁ (d * d₁)
        · rw [ite_eq_left ⟨hck2d, hck1d⟩, ite_eq_left hck1d]
        · rw [ite_eq_right (fun h => hck1d h.2), ite_eq_right hck1d, mul_zero]
      rw [h1]
      have hmaps_r1 : ∀ k'₁ ∈ K1_dd1,
          k'₁ % (δ * δ₁ * δ₂ * d * d₁) ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁) :=
        fun k'₁ _ => Finset.mem_range.mpr (Nat.mod_lt k'₁ hmod_pos)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_r1]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      have hfilt : K1_dd1.filter (fun k'₁ => k'₁ % (δ * δ₁ * δ₂ * d * d₁) = r₁) =
          compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂ := by
        ext k'₁
        simp only [K1_dd1, K1_all, compK1Set, Finset.mem_filter]
        tauto
      rw [hfilt]
      refine Finset.sum_congr rfl fun k'₁ hk₁ => ?_
      rw [(Finset.mem_filter.mp hk₁).2.2.2.2.2]
    · rw [ite_eq_right hck2d]
      have hzero : ∑ k'₁ ∈ K1_all k'₂, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
          (if Nat.Coprime k'₂ d ∧ Nat.Coprime k'₁ (d * d₁) then
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ (k'₁ % (δ * δ₁ * δ₂ * d * d₁)) r₃ k'₂ k'₁
          else 0) = 0 :=
        Finset.sum_eq_zero fun k'₁ _ => by rw [ite_eq_right (fun h => hck2d h.1), mul_zero]
      rw [hzero, mul_zero]
  rw [hk2_filt]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

end CompCoreDecomposition

section OffDiagAlgebra

lemma comp_gcd_combAlpha_le {N Q : ℝ} {H δ δ₁ δ₂ d d₁ r₃ k'₂ : ℕ} {a : ℤ}
    {p₁ p₂ : ℤ × ℕ × ℕ}
    (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂) (hsm_d : FouvryRadziwill.IsSmoothOver d d₁)
    (hk₂ : k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d)
    (hp₁ : p₁ ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂)
    (hp₂ : p₂ ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂) :
    Nat.gcd (compCombAlpha a (δ * δ₁ * δ₂) d d₁ k'₂ p₁ p₂).natAbs k'₂ ≤
      Nat.gcd (Nat.lcm p₁.2.1 p₂.2.1 * (diagDiff d₁ p₁ p₂).natAbs) k'₂ := by
  obtain ⟨_, hq2_cs, hcop_k2g, hcop_k2d⟩ := Finset.mem_filter.mp hk₂
  have hq2_pos : 1 ≤ δ * δ₂ * k'₂ := (Finset.mem_filter.mp hq2_cs).2.1
  have hq2_cop_a : Nat.Coprime (δ * δ₂ * k'₂) a.natAbs := (Finset.mem_filter.mp hq2_cs).2.2
  have hk2_pos : 1 ≤ k'₂ := by
    by_contra h0; push Not at h0; interval_cases k'₂; simp at hq2_pos
  have hk2_cop_a : Nat.Coprime k'₂ a.natAbs :=
    hq2_cop_a.coprime_dvd_left (dvd_mul_left k'₂ (δ * δ₂))
  have hnu1_lo : 1 ≤ p₁.2.1 :=
    (FouvryRadziwill.validTriples_mem_props (Finset.mem_filter.mp hp₁).1).2.1
  have hnu1'_lo : 1 ≤ p₂.2.1 :=
    (FouvryRadziwill.validTriples_mem_props (Finset.mem_filter.mp hp₂).1).2.1
  have hcop_u1 := (compValidTriples_coprime_aux hs2 hsm_d hcop_k2g hcop_k2d hp₁).2.2
  have hcop_u2 := (compValidTriples_coprime_aux hs2 hsm_d hcop_k2g hcop_k2d hp₂).2.2
  set γ : ℕ := δ * δ₁ * δ₂
  have hinv1 : ((γ * d * d₁ * p₁.2.2 : ℕ) : ℤ) *
      (BettinChandee.invVal (γ * d * d₁ * p₁.2.2) (p₁.2.1 * k'₂) : ℤ) ≡ 1 [ZMOD (k'₂ : ℤ)] := by
    have h := (BettinChandee.invVal_mul_modEq (Nat.mul_pos hnu1_lo hk2_pos) hcop_u1).of_dvd
      (dvd_mul_left k'₂ p₁.2.1)
    exact_mod_cast h
  have hinv2 : ((γ * d * d₁ * p₂.2.2 : ℕ) : ℤ) *
      (BettinChandee.invVal (γ * d * d₁ * p₂.2.2) (p₂.2.1 * k'₂) : ℤ) ≡ 1 [ZMOD (k'₂ : ℤ)] := by
    have h := (BettinChandee.invVal_mul_modEq (Nat.mul_pos hnu1'_lo hk2_pos) hcop_u2).of_dvd
      (dvd_mul_left k'₂ p₂.2.1)
    exact_mod_cast h
  set m₁ : ℕ := Nat.lcm p₁.2.1 p₂.2.1 / p₁.2.1
  set m₂ : ℕ := Nat.lcm p₁.2.1 p₂.2.1 / p₂.2.1
  have hm1_eq : m₁ * p₁.2.1 = Nat.lcm p₁.2.1 p₂.2.1 :=
    Nat.div_mul_cancel (Nat.dvd_lcm_left p₁.2.1 p₂.2.1)
  have hm2_eq : m₂ * p₂.2.1 = Nat.lcm p₁.2.1 p₂.2.1 :=
    Nat.div_mul_cancel (Nat.dvd_lcm_right p₁.2.1 p₂.2.1)
  let L_int : ℤ := p₁.1 * (((d₁ * p₁.2.1 : ℕ) : ℤ) - (p₁.2.2 : ℤ)) * (p₂.2.1 : ℤ) * (p₂.2.2 : ℤ)
  let R_int : ℤ := p₂.1 * (((d₁ * p₂.2.1 : ℕ) : ℤ) - (p₂.2.2 : ℤ)) * (p₁.2.1 : ℤ) * (p₁.2.2 : ℤ)
  let U : ℤ := ((γ * d * d₁ * p₁.2.2 * p₂.2.2 * p₁.2.1 * p₂.2.1 : ℕ) : ℤ)
  have hlhs_eq :
      compTripleCoeff a γ d d₁ k'₂ p₁ * (m₁ : ℤ) * U =
      (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * L_int) *
        (((γ * d * d₁ * p₁.2.2 : ℕ) : ℤ) *
          (BettinChandee.invVal (γ * d * d₁ * p₁.2.2) (p₁.2.1 * k'₂) : ℤ)) := by
    have hm1Z : (m₁ : ℤ) * (p₁.2.1 : ℤ) = (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) := by exact_mod_cast hm1_eq
    unfold compTripleCoeff
    dsimp only [L_int, U]
    rw [← hm1Z]
    push_cast
    ring
  have hrhs_eq :
      compTripleCoeff a γ d d₁ k'₂ p₂ * (m₂ : ℤ) * U =
      (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * R_int) *
        (((γ * d * d₁ * p₂.2.2 : ℕ) : ℤ) *
          (BettinChandee.invVal (γ * d * d₁ * p₂.2.2) (p₂.2.1 * k'₂) : ℤ)) := by
    have hm2Z : (m₂ : ℤ) * (p₂.2.1 : ℤ) = (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) := by exact_mod_cast hm2_eq
    unfold compTripleCoeff
    dsimp only [R_int, U]
    rw [← hm2Z]
    push_cast
    ring
  have hmod_U :
      compCombAlpha a γ d d₁ k'₂ p₁ p₂ * U ≡
        a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * diagDiff d₁ p₁ p₂ [ZMOD (k'₂ : ℤ)] := by
    have h1 := Int.ModEq.mul_left (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * L_int) hinv1
    have h2 := Int.ModEq.mul_left (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * R_int) hinv2
    rw [mul_one] at h1 h2
    have hsub := h1.sub h2
    have hL : compCombAlpha a γ d d₁ k'₂ p₁ p₂ * U =
        compTripleCoeff a γ d d₁ k'₂ p₁ * (m₁ : ℤ) * U -
        compTripleCoeff a γ d d₁ k'₂ p₂ * (m₂ : ℤ) * U := by
      unfold compCombAlpha; ring
    have hR : a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * L_int -
        a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * R_int =
        a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * diagDiff d₁ p₁ p₂ := by
      unfold diagDiff; dsimp only [L_int, R_int]; ring
    rw [hL, hlhs_eq, hrhs_eq, ← hR]
    exact hsub
  set g : ℕ := Nat.gcd (compCombAlpha a γ d d₁ k'₂ p₁ p₂).natAbs k'₂
  have hg_dvd_k2 : g ∣ k'₂ := Nat.gcd_dvd_right _ _
  have hg_dvd_alpha : (g : ℤ) ∣ compCombAlpha a γ d d₁ k'₂ p₁ p₂ :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hmod_g :
      compCombAlpha a γ d d₁ k'₂ p₁ p₂ * U ≡
        a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * diagDiff d₁ p₁ p₂ [ZMOD (g : ℤ)] :=
    hmod_U.of_dvd (Int.natCast_dvd_natCast.mpr hg_dvd_k2)
  have hg_dvd_rhs : (g : ℤ) ∣ a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * diagDiff d₁ p₁ p₂ := by
    have h0 : compCombAlpha a γ d d₁ k'₂ p₁ p₂ * U ≡ 0 [ZMOD (g : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hg_dvd_alpha U)
    exact Int.modEq_zero_iff_dvd.mp (hmod_g.symm.trans h0)
  have hg_dvd_nat : g ∣ a.natAbs * (Nat.lcm p₁.2.1 p₂.2.1 * (diagDiff d₁ p₁ p₂).natAbs) := by
    have h := Int.natCast_dvd.mp hg_dvd_rhs
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] at h
    exact h
  have hg_cop_a : Nat.Coprime g a.natAbs := hk2_cop_a.coprime_dvd_left hg_dvd_k2
  have hg_dvd_M : g ∣ Nat.lcm p₁.2.1 p₂.2.1 * (diagDiff d₁ p₁ p₂).natAbs :=
    hg_cop_a.dvd_of_dvd_mul_left hg_dvd_nat
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk2_pos) (Nat.dvd_gcd hg_dvd_M hg_dvd_k2)

lemma diagDiff_natAbs_le {N : ℝ} {H d d₁ r₃ : ℕ} {p₁ p₂ : ℤ × ℕ × ℕ}
    (hN : 2 ≤ N) (hd : 1 ≤ d)
    (hp₁ : p₁ ∈ FouvryRadziwill.validTriples N H d d₁ r₃)
    (hp₂ : p₂ ∈ FouvryRadziwill.validTriples N H d d₁ r₃) :
    ((diagDiff d₁ p₁ p₂).natAbs : ℝ) ≤ 2 * (H : ℝ) * (2 * N) ^ 3 := by
  have hbd_side : ∀ (p q : ℤ × ℕ × ℕ),
      p ∈ FouvryRadziwill.validTriples N H d d₁ r₃ →
      q ∈ FouvryRadziwill.validTriples N H d d₁ r₃ →
      ((p.1 * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * (q.2.1 : ℤ) * (q.2.2 : ℤ)).natAbs : ℝ) ≤
        (H : ℝ) * (2 * N) ^ 3 := by
    intro p q hp hq
    obtain ⟨hhp, _, _, _, hnu2p_hi, hn1p, _, _, _, _⟩ := FouvryRadziwill.validTriples_mem_props hp
    obtain ⟨_, _, hnu1q_hi, _, hnu2q_hi, _, _, _, _, _⟩ := FouvryRadziwill.validTriples_mem_props hq
    have hhp_le : p.1.natAbs ≤ H := by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hhp).1
      omega
    have hd1nu1_le : d₁ * p.2.1 ≤ ⌊2 * N⌋₊ := by
      have h1 := (Finset.mem_Ioc.mp hn1p).2
      have h2 : d₁ * p.2.1 ≤ d * (d₁ * p.2.1) := Nat.le_mul_of_pos_left _ hd
      linarith only [h1, h2, show d * (d₁ * p.2.1) = d * d₁ * p.2.1 by ring]
    have hdiff_le : (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)).natAbs ≤ ⌊2 * N⌋₊ := by omega
    have hfl_le : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith only [hN])
    have hnat_le :
        (p.1 * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * (q.2.1 : ℤ) * (q.2.2 : ℤ)).natAbs ≤
          H * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hhp_le hdiff_le) hnu1q_hi) hnu2q_hi
    have hR1 :
        ((p.1 * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * (q.2.1 : ℤ) * (q.2.2 : ℤ)).natAbs : ℝ) ≤
          (H : ℝ) * (⌊2 * N⌋₊ : ℝ) ^ 3 := by
      have : ((H * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ : ℕ) : ℝ) = (H : ℝ) * (⌊2 * N⌋₊ : ℝ) ^ 3 := by
        push_cast; ring
      rw [← this]
      exact_mod_cast hnat_le
    have hpow : (⌊2 * N⌋₊ : ℝ) ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le 3
    exact hR1.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg H))
  have h1 := hbd_side p₁ p₂ hp₁ hp₂
  have h2 := hbd_side p₂ p₁ hp₂ hp₁
  have htri : (diagDiff d₁ p₁ p₂).natAbs ≤
      (p₁.1 * (((d₁ * p₁.2.1 : ℕ) : ℤ) - (p₁.2.2 : ℤ)) * (p₂.2.1 : ℤ) * (p₂.2.2 : ℤ)).natAbs +
      (p₂.1 * (((d₁ * p₂.2.1 : ℕ) : ℤ) - (p₂.2.2 : ℤ)) * (p₁.2.1 : ℤ) * (p₁.2.2 : ℤ)).natAbs :=
    Int.natAbs_sub_le _ _
  have htriR : ((diagDiff d₁ p₁ p₂).natAbs : ℝ) ≤
      ((p₁.1 * (((d₁ * p₁.2.1 : ℕ) : ℤ) - (p₁.2.2 : ℤ)) * (p₂.2.1 : ℤ) * (p₂.2.2 : ℤ)).natAbs : ℝ) +
      ((p₂.1 * (((d₁ * p₂.2.1 : ℕ) : ℤ) - (p₂.2.2 : ℤ)) * (p₁.2.1 : ℤ) * (p₁.2.2 : ℤ)).natAbs : ℝ) := by
    exact_mod_cast htri
  linarith only [htriR, h1, h2]

end OffDiagAlgebra

end FouvryRadziwillComp
