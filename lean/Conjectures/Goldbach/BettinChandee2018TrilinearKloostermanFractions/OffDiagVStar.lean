import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs

open Finset BigOperators

namespace BettinChandee

-- Part 1: Basic Combinatorial, Arithmetic, and Convexity Helpers

private lemma card_Lset_dvd_le_vstar {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {p q : ℕ} (hp : p ∈ Lset ∪ {1}) (hq : q ∈ Lset ∪ {1})
    (hpq : p ≠ q → p = 1 ∨ q = 1) :
    ((Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ)).card : ℝ) ≤ 4 * (L : ℝ) / ((p + q : ℕ) : ℝ) := by
  have hL1 : 1 ≤ L := hA.1
  by_cases hp1 : p = 1
  · by_cases hq1 : q = 1
    · subst hp1; subst hq1
      have hcard : (Lset.filter (fun ℓ => 1 ∣ ℓ ∧ 1 ∣ ℓ)).card ≤ 2 * L :=
        (Finset.card_filter_le _ _).trans (isAmpSet_card_le hA)
      have hcardR : ((Lset.filter (fun ℓ => 1 ∣ ℓ ∧ 1 ∣ ℓ)).card : ℝ) ≤ 2 * (L : ℝ) := by
        exact_mod_cast hcard
      have hden : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hden]
      linarith only [hcardR]
    · subst hp1
      have hqL : q ∈ Lset := by
        rcases Finset.mem_union.mp hq with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) hq1
      have hq_info := hA.2 q hqL
      have hq_prime : q.Prime := by
        rcases hq_info.2.2 with h | h
        · exact absurd h hq1
        · exact h
      have hsub : Lset.filter (fun ℓ => 1 ∣ ℓ ∧ q ∣ ℓ) ⊆ {q} := by
        intro ℓ hℓ
        obtain ⟨hℓL, _, hqℓ⟩ := Finset.mem_filter.mp hℓ
        rw [Finset.mem_singleton]
        rcases (hA.2 ℓ hℓL).2.2 with rfl | hℓp
        · exact absurd (Nat.dvd_one.mp hqℓ) hq_prime.ne_one
        · exact ((Nat.prime_dvd_prime_iff_eq hq_prime hℓp).mp hqℓ).symm
      have hcard : ((Lset.filter (fun ℓ => 1 ∣ ℓ ∧ q ∣ ℓ)).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      have hsum_le : ((1 + q : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by
        exact_mod_cast (by omega : 1 + q ≤ 4 * L)
      exact hcard.trans ((le_div_iff₀ (by positivity : (0 : ℝ) < ((1 + q : ℕ) : ℝ))).mpr
        (by linarith only [hsum_le]))
  · have hpL : p ∈ Lset := by
      rcases Finset.mem_union.mp hp with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) hp1
    have hp_info := hA.2 p hpL
    have hp_prime : p.Prime := by
      rcases hp_info.2.2 with h | h
      · exact absurd h hp1
      · exact h
    have hsub : Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ) ⊆ {p} := by
      intro ℓ hℓ
      obtain ⟨hℓL, hpℓ, _⟩ := Finset.mem_filter.mp hℓ
      rw [Finset.mem_singleton]
      rcases (hA.2 ℓ hℓL).2.2 with rfl | hℓp
      · exact absurd (Nat.dvd_one.mp hpℓ) hp_prime.ne_one
      · exact ((Nat.prime_dvd_prime_iff_eq hp_prime hℓp).mp hpℓ).symm
    have hcard : ((Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ)).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hq_le : q ≤ 2 * L := by
      by_cases heq : p = q
      · omega
      · rcases hpq heq with h | h
        · exact absurd h hp1
        · omega
    have hsum_le : ((p + q : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by
      exact_mod_cast (by omega : p + q ≤ 4 * L)
    have hsum_pos : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < p + q)
    exact hcard.trans ((le_div_iff₀ hsum_pos).mpr (by linarith only [hsum_le]))

private lemma card_dRange_le (D : ℕ) : ((dRange D).card : ℝ) ≤ 2 * (D : ℝ) := by
  have hsub : dRange D ⊆ (Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ)) ∪
      (Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ)) := by
    intro d hd
    obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    by_cases hpos : 0 < d
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨d.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨d.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  have hcard : (dRange D).card ≤ 2 * D := by
    calc (dRange D).card
        ≤ ((Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ)) ∪
            (Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ))).card +
            ((Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 D).card + (Finset.Icc 1 D).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * D := by simp; omega
  exact_mod_cast hcard

private lemma log_add_one_le_rpow {ε' x : ℝ} (hε' : 0 < ε') (hx : 1 ≤ x) :
    Real.log x + 1 ≤ (1 + 1 / ε') * x ^ ε' := by
  have hxpos : 0 < x := by linarith only [hx]
  have hrpow_pos : 0 < x ^ ε' := Real.rpow_pos_of_pos hxpos ε'
  have hrpow_ge1 : 1 ≤ x ^ ε' := Real.one_le_rpow hx hε'.le
  have hlog : Real.log (x ^ ε') ≤ x ^ ε' - 1 := Real.log_le_sub_one_of_pos hrpow_pos
  rw [Real.log_rpow hxpos] at hlog
  have hlogx : Real.log x ≤ x ^ ε' / ε' := by
    rw [le_div_iff₀ hε']
    linarith only [hlog]
  have hcalc : (1 + 1 / ε') * x ^ ε' = x ^ ε' + x ^ ε' / ε' := by ring
  linarith only [hlogx, hrpow_ge1, hcalc]

private lemma mem_innerSet_iff_vstar
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ} :
    (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ↔
      ℓ₁ ∈ Lset ∧ ℓ₂ ∈ Lset ∧ d ∈ dRange (dMax L M N / (q₁ * p₂)) ∧
      p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁ ∧ p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂ ∧
      Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁' * n₂') ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧
      validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d := by
  classical
  unfold innerSet
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma exists_crt_linear_modEq {η step X : ℕ} {d : ℤ}
    (hstep : 1 ≤ step) (hcop_ηs : Nat.Coprime η step)
    (hcop_ds : Nat.Coprime d.natAbs step) :
    ∃ v : ℤ, ∀ m : ℕ,
      ((m : ℤ) ≡ v [ZMOD ((η * step : ℕ) : ℤ)]) ↔
        (η ∣ m ∧ (step : ℤ) ∣ (-d) * (m : ℤ) + (X : ℤ)) := by
  set d₀ : ℕ := (d % (step : ℤ)).toNat
  have hd₀_eq : (d₀ : ℤ) = d % (step : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg d (by omega))
  have hd_mod : d ≡ (d₀ : ℤ) [ZMOD (step : ℤ)] := by
    rw [hd₀_eq]; exact (Int.mod_modEq d (step : ℤ)).symm
  have hd₀_cop : Nat.Coprime d₀ step := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    rw [← hcop_ds.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right d₀ step)
    have hdiv : d = (step : ℤ) * (d / (step : ℤ)) + (d₀ : ℤ) := by
      rw [hd₀_eq]; exact (Int.mul_ediv_add_emod d (step : ℤ)).symm
    have h1 : ((Nat.gcd d₀ step : ℕ) : ℤ) ∣ (d₀ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d₀ step)
    have h2 : ((Nat.gcd d₀ step : ℕ) : ℤ) ∣ (step : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d₀ step)
    exact Int.natCast_dvd.mp (hdiv ▸ dvd_add (dvd_mul_of_dvd_left h2 _) h1)
  have hinv_d : (d₀ : ℤ) * (invVal d₀ step : ℤ) ≡ 1 [ZMOD (step : ℤ)] := by
    have h := invVal_mul_modEq hstep hd₀_cop
    exact_mod_cast h
  have hd_inv : d * (invVal d₀ step : ℤ) ≡ 1 [ZMOD (step : ℤ)] :=
    (hd_mod.mul_right _).trans hinv_d
  set vs : ℤ := (invVal d₀ step : ℤ) * (X : ℤ)
  set v : ℤ := (η : ℤ) * (invVal η step : ℤ) * vs
  have hv_η : v ≡ 0 [ZMOD (η : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    exact ⟨(invVal η step : ℤ) * vs, by dsimp [v]; ring⟩
  have hη_inv : (η : ℤ) * (invVal η step : ℤ) ≡ 1 [ZMOD (step : ℤ)] := by
    have h := invVal_mul_modEq hstep hcop_ηs
    exact_mod_cast h
  have hv_s : v ≡ vs [ZMOD (step : ℤ)] := by
    dsimp [v]
    simpa [one_mul] using hη_inv.mul_right vs
  refine ⟨v, fun m => ?_⟩
  have hcrt : ((m : ℤ) ≡ v [ZMOD ((η * step : ℕ) : ℤ)]) ↔
      ((m : ℤ) ≡ v [ZMOD (η : ℤ)] ∧ (m : ℤ) ≡ v [ZMOD (step : ℤ)]) := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
    exact ⟨fun h => ⟨(dvd_mul_right η step).trans h, (dvd_mul_left step η).trans h⟩,
      fun ⟨h1, h2⟩ => hcop_ηs.mul_dvd_of_dvd_of_dvd h1 h2⟩
  have hη_iff : ((m : ℤ) ≡ v [ZMOD (η : ℤ)]) ↔ η ∣ m := by
    constructor
    · intro hm
      have h0 : (m : ℤ) ≡ 0 [ZMOD (η : ℤ)] := hm.trans hv_η
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h0)
    · intro hm
      have h0 : (m : ℤ) ≡ 0 [ZMOD (η : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hm)
      exact h0.trans hv_η.symm
  have hs_iff : ((m : ℤ) ≡ v [ZMOD (step : ℤ)]) ↔ (step : ℤ) ∣ (-d) * (m : ℤ) + (X : ℤ) := by
    constructor
    · intro hm
      have hm_vs : (m : ℤ) ≡ vs [ZMOD (step : ℤ)] := hm.trans hv_s
      have hdm : d * (m : ℤ) ≡ (X : ℤ) [ZMOD (step : ℤ)] := by
        have h1 : d * (m : ℤ) ≡ d * vs [ZMOD (step : ℤ)] := hm_vs.mul_left d
        have h2 : d * vs = (d * (invVal d₀ step : ℤ)) * (X : ℤ) := by dsimp [vs]; ring
        have h3 : (d * (invVal d₀ step : ℤ)) * (X : ℤ) ≡ 1 * (X : ℤ) [ZMOD (step : ℤ)] :=
          hd_inv.mul_right (X : ℤ)
        rw [one_mul] at h3
        exact h1.trans (h2 ▸ h3)
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hdm
      exact ⟨t, by linarith only [ht]⟩
    · intro hdvd
      obtain ⟨t, ht⟩ := hdvd
      have hdm : d * (m : ℤ) ≡ (X : ℤ) [ZMOD (step : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨t, by linarith only [ht]⟩
      have h1 : (invVal d₀ step : ℤ) * (d * (m : ℤ)) ≡ vs [ZMOD (step : ℤ)] :=
        hdm.mul_left (invVal d₀ step : ℤ)
      have h2 : (invVal d₀ step : ℤ) * (d * (m : ℤ)) = (d * (invVal d₀ step : ℤ)) * (m : ℤ) := by
        ring
      have h3 : (d * (invVal d₀ step : ℤ)) * (m : ℤ) ≡ (m : ℤ) [ZMOD (step : ℤ)] := by
        simpa [one_mul] using hd_inv.mul_right (m : ℤ)
      exact ((h3.symm.trans (h2 ▸ h1)).trans hv_s.symm)
  rw [hcrt, hη_iff, hs_iff]

private lemma convex_filter_dyadic_eq_Icc {M Y_lo Y_hi : ℝ} {X : ℕ} {d : ℤ}
    (hM : 0 ≤ M)
    (hS : ((dyadic M).filter (fun m : ℕ =>
      Y_lo < (X : ℝ) - (m : ℝ) * (d : ℝ) ∧ (X : ℝ) - (m : ℝ) * (d : ℝ) ≤ Y_hi)).Nonempty) :
    let S := (dyadic M).filter (fun m : ℕ =>
      Y_lo < (X : ℝ) - (m : ℝ) * (d : ℝ) ∧ (X : ℝ) - (m : ℝ) * (d : ℝ) ≤ Y_hi)
    let L_m := S.min' hS
    let R_m := S.max' hS
    S = Finset.Icc L_m R_m ∧ L_m ≤ R_m ∧ L_m ∈ dyadic M ∧ R_m ∈ dyadic M ∧
      ((R_m + 1 - L_m : ℕ) : ℝ) ≤ M := by
  set S := (dyadic M).filter (fun m : ℕ =>
    Y_lo < (X : ℝ) - (m : ℝ) * (d : ℝ) ∧ (X : ℝ) - (m : ℝ) * (d : ℝ) ≤ Y_hi)
  set L_m := S.min' hS
  set R_m := S.max' hS
  have hL_mem : L_m ∈ S := S.min'_mem hS
  have hR_mem : R_m ∈ S := S.max'_mem hS
  have hLR : L_m ≤ R_m := S.min'_le R_m hR_mem
  have hL_dy : L_m ∈ dyadic M := (Finset.mem_filter.mp hL_mem).1
  have hR_dy : R_m ∈ dyadic M := (Finset.mem_filter.mp hR_mem).1
  have hL_bd := (Finset.mem_filter.mp hL_mem).2
  have hR_bd := (Finset.mem_filter.mp hR_mem).2
  have hSeq : S = Finset.Icc L_m R_m := by
    ext m
    simp only [Finset.mem_Icc]
    constructor
    · intro hm; exact ⟨S.min'_le m hm, S.le_max' m hm⟩
    · rintro ⟨hm1, hm2⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have hL_ioc := Finset.mem_Ioc.mp hL_dy
        have hR_ioc := Finset.mem_Ioc.mp hR_dy
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · have hm1R : (L_m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm2R : (m : ℝ) ≤ (R_m : ℝ) := by exact_mod_cast hm2
        by_cases hd0 : (0 : ℝ) ≤ (d : ℝ)
        · have h1 : (L_m : ℝ) * (d : ℝ) ≤ (m : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hm1R hd0
          have h2 : (m : ℝ) * (d : ℝ) ≤ (R_m : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hm2R hd0
          exact ⟨by linarith only [hR_bd.1, h2], by linarith only [hL_bd.2, h1]⟩
        · push Not at hd0
          have h1 : (m : ℝ) * (-(d : ℝ)) ≤ (R_m : ℝ) * (-(d : ℝ)) :=
            mul_le_mul_of_nonneg_right hm2R (by linarith only [hd0])
          have h2 : (L_m : ℝ) * (-(d : ℝ)) ≤ (m : ℝ) * (-(d : ℝ)) :=
            mul_le_mul_of_nonneg_right hm1R (by linarith only [hd0])
          exact ⟨by linarith only [hL_bd.1, h2], by linarith only [hR_bd.2, h1]⟩
  have hlen : ((R_m + 1 - L_m : ℕ) : ℝ) ≤ M := by
    have hcard : R_m + 1 - L_m = S.card := by
      rw [hSeq, Nat.card_Icc]
    have hsub : S.card ≤ (dyadic M).card := Finset.card_filter_le _ _
    have hcardR : ((R_m + 1 - L_m : ℕ) : ℝ) ≤ ((dyadic M).card : ℝ) := by
      exact_mod_cast (hcard ▸ hsub)
    exact hcardR.trans (dyadic_card_le hM)
  exact ⟨hSeq, hLR, hL_dy, hR_dy, hlen⟩

-- Part 2: Phase Cancellation, Outer Index Set, and Reindexing

private lemma phaseDiff_sub_same_u (b m n₁ n₂ a₁ a₁' a₂ : ℕ) (ϑ : ℤ) (lam : ℝ) :
    phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam - phaseDiff b m n₁ n₂ a₁' a₂ ϑ lam =
      (((ϑ * ((a₁ : ℤ) - (a₁' : ℤ)) * (invVal m (b * n₁) : ℤ) : ℤ) : ℝ) / ((b * n₁ : ℕ) : ℝ)) +
        lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ)) / ((m : ℝ) * ((b * n₁ : ℕ) : ℝ)) := by
  unfold phaseDiff phaseBC
  push_cast
  ring

private lemma coprime_d_natAbs_all_of_innerSet
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c) :
    Nat.Coprime d.natAbs ((ℓ₁ / q₁) * (ℓ₂ / p₂) * p₁ * q₂ * n₁') := by
  obtain ⟨_, _, _, hp1, hq1, hp2, hq2, hcop_all, hcop12, hv⟩ := mem_innerSet_iff_vstar.mp hu
  have hd_dvd : d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ := hv.2.1
  have h1_dvd : ℓ₁ / q₁ ∣ ℓ₁ := Nat.div_dvd_of_dvd hq1
  have h2_dvd : ℓ₂ / p₂ ∣ ℓ₂ := Nat.div_dvd_of_dvd hp2
  have hcop_l1_n2 : Nat.Coprime ℓ₁ n₂' :=
    (hcop_all.coprime_mul_left_right).coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)
  have hcop_l2_n1 : Nat.Coprime ℓ₂ n₁' :=
    ((hcop_all.coprime_mul_right_right).coprime_mul_left_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_n1_n2 : Nat.Coprime n₁' n₂' :=
    ((Finset.mem_filter.mp hn₂).2.coprime_mul_left_right).symm
  set X : ℕ := (ℓ₁ / q₁) * p₁ * n₁'
  set Y : ℕ := (ℓ₂ / p₂) * q₂ * n₂'
  have hcop_XY : Nat.Coprime X Y := by
    have c1 : Nat.Coprime ((ℓ₁ / q₁) * p₁) ((ℓ₂ / p₂) * q₂) :=
      (((hcop12.coprime_dvd_left h1_dvd).coprime_dvd_right h2_dvd).mul_right
        ((hcop12.coprime_dvd_left h1_dvd).coprime_dvd_right hq2)).mul_left
      (((hcop12.coprime_dvd_left hp1).coprime_dvd_right h2_dvd).mul_right
        ((hcop12.coprime_dvd_left hp1).coprime_dvd_right hq2))
    have c2 : Nat.Coprime ((ℓ₁ / q₁) * p₁) n₂' :=
      (hcop_l1_n2.coprime_dvd_left h1_dvd).mul_left (hcop_l1_n2.coprime_dvd_left hp1)
    have c3 : Nat.Coprime n₁' ((ℓ₂ / p₂) * q₂) :=
      (hcop_l2_n1.symm.coprime_dvd_right h2_dvd).mul_right (hcop_l2_n1.symm.coprime_dvd_right hq2)
    exact (c1.mul_right c2).mul_left (c3.mul_right hcop_n1_n2)
  have hd_sub : (d.natAbs : ℤ) ∣ (X : ℤ) - (Y : ℤ) :=
    (Int.natAbs_dvd.mpr dvd_rfl).trans hd_dvd
  have hcop_dX : Nat.Coprime d.natAbs X := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd d.natAbs X
    have hg_d : (g : ℤ) ∣ (X : ℤ) - (Y : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans hd_sub
    have hg_X : g ∣ X := Nat.gcd_dvd_right _ _
    have hg_Y : g ∣ Y := Int.natCast_dvd_natCast.mp (by simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hg_X) hg_d)
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hg_X hg_Y).trans (by rw [hcop_XY.gcd_eq_one]))
  have hcop_dY : Nat.Coprime d.natAbs Y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd d.natAbs Y
    have hg_d : (g : ℤ) ∣ (X : ℤ) - (Y : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans hd_sub
    have hg_Y : g ∣ Y := Nat.gcd_dvd_right _ _
    have hg_X : g ∣ X := Int.natCast_dvd_natCast.mp (by simpa using dvd_add hg_d (Int.natCast_dvd_natCast.mpr hg_Y))
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hg_X hg_Y).trans (by rw [hcop_XY.gcd_eq_one]))
  have hd_lt1 : Nat.Coprime d.natAbs (ℓ₁ / q₁) :=
    hcop_dX.coprime_dvd_right ((dvd_mul_right _ p₁).trans (dvd_mul_right _ n₁'))
  have hd_p1 : Nat.Coprime d.natAbs p₁ :=
    hcop_dX.coprime_dvd_right ((dvd_mul_left _ (ℓ₁ / q₁)).trans (dvd_mul_right _ n₁'))
  have hd_n1 : Nat.Coprime d.natAbs n₁' := hcop_dX.coprime_dvd_right (dvd_mul_left _ _)
  have hd_lt2 : Nat.Coprime d.natAbs (ℓ₂ / p₂) :=
    hcop_dY.coprime_dvd_right ((dvd_mul_right _ q₂).trans (dvd_mul_right _ n₂'))
  have hd_q2 : Nat.Coprime d.natAbs q₂ :=
    hcop_dY.coprime_dvd_right ((dvd_mul_left _ (ℓ₂ / p₂)).trans (dvd_mul_right _ n₂'))
  exact (((hd_lt1.mul_right hd_lt2).mul_right hd_p1).mul_right hd_q2).mul_right hd_n1

private noncomputable def outerUSet (b L : ℕ) (M N : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (p₁ p₂ q₁ q₂ n₁' : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (Lset.filter (fun ℓ₁ => p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁) ×ˢ
   Lset.filter (fun ℓ₂ => p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂) ×ˢ
   dRange (dMax L M N / (q₁ * p₂))).filter (fun u =>
    let ℓ₁ := u.1; let ℓ₂ := u.2.1; let d := u.2.2
    Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁') ∧
    Nat.Coprime ℓ₁ ℓ₂ ∧
    Nat.Coprime d.natAbs ((ℓ₁ / q₁) * (ℓ₂ / p₂) * p₁ * q₂ * n₁'))

private noncomputable def innerPairSet (b η : ℕ) (M N : ℝ) (p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ : ℕ)
    (d : ℤ) : Finset (ℕ × ℕ) :=
  by
    classical
    exact (n2Set b N q₁ q₂ n₁' ×ˢ cSet b q₁ p₂).filter (fun p =>
      Nat.Coprime (ℓ₁ * ℓ₂) p.1 ∧
      validM b η M p₁ p₂ q₁ q₂ n₁' p.1 p.2 ℓ₁ ℓ₂ d)

private noncomputable def vstarPhase (b p₁ p₂ n₁' a₁ a₁' : ℕ) (ϑ : ℤ) (lam : ℝ) (m : ℕ) : ℂ :=
  let γ : ℕ := b * (p₁ * p₂ * n₁')
  eC (((ϑ * ((a₁ : ℤ) - (a₁' : ℤ)) * (invVal m γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
    eC (lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ)) / ((m : ℝ) * (γ : ℝ)))

private lemma sumVStar_eq_reindexed (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (lam : ℝ) (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) :
    sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ =
      ((dyadic A).card : ℂ) *
        ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
        ∑ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁',
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
          ν a₁ * starRingEnd ℂ (ν a₁') *
            ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' u.1 u.2.1 u.2.2,
              vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' p.1 u.1 u.2.1 u.2.2) := by
  classical
  unfold sumVStar sumTbPred
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁' _ => ?_
  trans (((dyadic A).card : ℂ) *
        ∑ n₂' ∈ n2Set b N q₁ q₂ n₁',
        ∑ c ∈ cSet b q₁ p₂,
        ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
          ν a₁ * starRingEnd ℂ (ν a₁') *
            vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have ha2 : ∀ a₂ ∈ dyadic A,
        ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
        ∑ u' ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          (if (fun u u' a₁ a₁' _ => Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧ u = u' ∧ a₁ ≠ a₁')
              u u' a₁ a₁' a₂
           then tbTerm b p₁ p₂ q₁ q₂ n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν else 0) =
        ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
          ν a₁ * starRingEnd ℂ (ν a₁') *
            vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2) := by
      intro a₂ _
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcop12 : Nat.Coprime u.1 u.2.1 := (mem_innerSet_iff_vstar.mp hu).2.2.2.2.2.2.2.2.1
      have hcop_sq : Nat.Coprime (u.1 * u.1) (u.2.1 * u.2.1) :=
        (hcop12.mul_left hcop12).mul_right (hcop12.mul_left hcop12)
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a₁' _ => ?_
        by_cases hne : a₁' ≠ a₁
        · have hne' : a₁ ≠ a₁' := Ne.symm hne
          rw [ite_eq_left ⟨hcop_sq, rfl, hne'⟩, ite_eq_left hne]
          unfold tbTerm vstarPhase
          dsimp only
          rw [phaseDiff_sub_same_u, eC_add]
        · rw [ite_eq_right (fun h => hne h.2.2.symm), ite_eq_right hne]
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₁' _ => ?_
        exact ite_eq_right (fun h => hu' h.2.1.symm)
      · intro hnot; exact absurd hu hnot
    refine (Finset.sum_congr rfl fun a₂ ha₂ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    convert ha2 a₂ ha₂
  apply congrArg (((dyadic A).card : ℂ) * ·)
  set F : ℕ → (ℕ × ℕ × ℤ) → ℂ := fun n₂' u =>
    ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
      ν a₁ * starRingEnd ℂ (ν a₁') *
        vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2)
  have hinner_eq : ∀ n₂' ∈ n2Set b N q₁ q₂ n₁', ∀ c ∈ cSet b q₁ p₂,
      innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c =
        (outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁').filter (fun u =>
          Nat.Coprime (u.1 * u.2.1) n₂' ∧
          validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c u.1 u.2.1 u.2.2) := by
    intro n₂' hn₂ c _
    ext ⟨ℓ₁, ℓ₂, d⟩
    simp only [mem_innerSet_iff_vstar, outerUSet, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      have hcop_d := coprime_d_natAbs_all_of_innerSet hn₂ (mem_innerSet_iff_vstar.mpr h)
      obtain ⟨h1, h2, h3, hp1, hq1, hp2, hq2, hall, h12, hv⟩ := h
      exact ⟨⟨⟨⟨h1, hp1, hq1⟩, ⟨h2, hp2, hq2⟩, h3⟩,
        hall.coprime_mul_right_right, h12, hcop_d⟩, hall.coprime_mul_left_right, hv⟩
    · rintro ⟨⟨⟨⟨h1, hp1, hq1⟩, ⟨h2, hp2, hq2⟩, h3⟩, hcop1, h12, _⟩, hcop2, hv⟩
      exact ⟨h1, h2, h3, hp1, hq1, hp2, hq2, hcop1.mul_right hcop2, h12, hv⟩
  have hswap1 :
      ∑ n₂' ∈ n2Set b N q₁ q₂ n₁', ∑ c ∈ cSet b q₁ p₂,
        ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c, F n₂' u =
      ∑ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁',
        ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' u.1 u.2.1 u.2.2, F p.1 u := by
    trans (∑ n₂' ∈ n2Set b N q₁ q₂ n₁', ∑ c ∈ cSet b q₁ p₂,
        ∑ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁',
          if Nat.Coprime (u.1 * u.2.1) n₂' ∧ validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c u.1 u.2.1 u.2.2
          then F n₂' u else 0)
    · refine Finset.sum_congr rfl fun n₂' hn₂ => Finset.sum_congr rfl fun c hc => ?_
      rw [hinner_eq n₂' hn₂ c hc, Finset.sum_filter]
    · rw [← Finset.sum_product']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold innerPairSet
      rw [Finset.sum_filter]
  rw [hswap1]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [F]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁' _ => ?_
  rw [Finset.mul_sum]

-- Part 3: Bijection Between (n2', c) and m

private lemma inner_sum_bij_m
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ : ℕ} {d v : ℤ}
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hu : (ℓ₁, ℓ₂, d) ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁')
    (hv : ∀ m : ℕ, ((m : ℤ) ≡ v [ZMOD ((η * ((ℓ₂ / p₂) * q₂) : ℕ) : ℤ)]) ↔
      (η ∣ m ∧ (((ℓ₂ / p₂) * q₂ : ℕ) : ℤ) ∣ (-d) * (m : ℤ) + (((ℓ₁ / q₁) * p₁ * n₁' : ℕ) : ℤ)))
    (g : ℕ → ℂ) :
    let lt1 := ℓ₁ / q₁
    let lt2 := ℓ₂ / p₂
    let X := lt1 * p₁ * n₁'
    let step := lt2 * q₂
    let γ := b * (p₁ * p₂ * n₁')
    let δ := ℓ₁ * ℓ₂
    let c₀ := (b * q₁ * ℓ₂) / gcdInfty d.natAbs (b * q₁ * ℓ₂)
    let k := η * step
    let Y_lo := (step : ℝ) * (N / (2 * ((q₁ * q₂ : ℕ) : ℝ)))
    let Y_hi := (step : ℝ) * (N / ((q₁ * q₂ : ℕ) : ℝ))
    let S := (dyadic M).filter (fun m : ℕ =>
      Y_lo < (X : ℝ) - (m : ℝ) * (d : ℝ) ∧ (X : ℝ) - (m : ℝ) * (d : ℝ) ≤ Y_hi)
    ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d,
      g (mNat p₁ p₂ q₁ q₂ n₁' p.1 ℓ₁ ℓ₂ d) =
    ∑ m ∈ S.filter (fun m : ℕ =>
      (m : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime m (γ * δ) ∧
      Nat.Coprime (((-d) * (m : ℤ) + (X : ℤ)) / (step : ℤ)).natAbs c₀), g m := by
  classical
  dsimp only
  set lt1 := ℓ₁ / q₁
  set lt2 := ℓ₂ / p₂
  set X := lt1 * p₁ * n₁'
  set step := lt2 * q₂
  set γ := b * (p₁ * p₂ * n₁')
  set δ := ℓ₁ * ℓ₂
  set c₀ := (b * q₁ * ℓ₂) / gcdInfty d.natAbs (b * q₁ * ℓ₂)
  set k := η * step
  set Y_lo := (step : ℝ) * (N / (2 * ((q₁ * q₂ : ℕ) : ℝ)))
  set Y_hi := (step : ℝ) * (N / ((q₁ * q₂ : ℕ) : ℝ))
  set S := (dyadic M).filter (fun m : ℕ =>
    Y_lo < (X : ℝ) - (m : ℝ) * (d : ℝ) ∧ (X : ℝ) - (m : ℝ) * (d : ℝ) ≤ Y_hi)
  have hpos := quadSet_pos hA hpq
  have hp1_pos : 1 ≤ p₁ := hpos.1
  have hp2_pos : 1 ≤ p₂ := hpos.2.1
  have hq1_pos : 1 ≤ q₁ := hpos.2.2.1
  have hq2_pos : 1 ≤ q₂ := hpos.2.2.2
  have hu_mem := Finset.mem_filter.mp hu
  obtain ⟨hℓ1_mem, hℓ2_d⟩ := Finset.mem_product.mp hu_mem.1
  obtain ⟨hℓ2_mem, hd_mem⟩ := Finset.mem_product.mp hℓ2_d
  obtain ⟨hℓ1_L, hp1_dvd, hq1_dvd⟩ := Finset.mem_filter.mp hℓ1_mem
  obtain ⟨hℓ2_L, hp2_dvd, hq2_dvd⟩ := Finset.mem_filter.mp hℓ2_mem
  obtain ⟨hcop_ll_bϑn1, hcop12, hcop_d_all⟩ := hu_mem.2
  have hd_ne : d ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  have hℓ1_pos : 1 ≤ ℓ₁ := isAmpSet_pos hA hℓ1_L
  have hℓ2_pos : 1 ≤ ℓ₂ := isAmpSet_pos hA hℓ2_L
  have hlt1_pos : 1 ≤ lt1 := Nat.div_pos (Nat.le_of_dvd hℓ1_pos hq1_dvd) hq1_pos
  have hlt2_pos : 1 ≤ lt2 := Nat.div_pos (Nat.le_of_dvd hℓ2_pos hp2_dvd) hp2_pos
  have hstep_pos : 1 ≤ step := Nat.mul_pos hlt2_pos hq2_pos
  have hstep_posR : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep_pos
  have hq1q2_pos : 1 ≤ q₁ * q₂ := Nat.mul_pos hq1_pos hq2_pos
  have hq1q2_posR : (0 : ℝ) < ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast hq1q2_pos
  have hbqp_pos : 1 ≤ b * q₁ * p₂ := Nat.mul_pos (Nat.mul_pos hb hq1_pos) hp2_pos
  have hlt1_dvd : lt1 ∣ ℓ₁ := Nat.div_dvd_of_dvd hq1_dvd
  have hlt2_dvd : lt2 ∣ ℓ₂ := Nat.div_dvd_of_dvd hp2_dvd
  have hlt1_mul : q₁ * lt1 = ℓ₁ := Nat.mul_div_cancel' hq1_dvd
  have hlt2_mul : p₂ * lt2 = ℓ₂ := Nat.mul_div_cancel' hp2_dvd
  have hcop_l2_n1 : Nat.Coprime ℓ₂ n₁' :=
    (hcop_ll_bϑn1.coprime_mul_left_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_d_X : Nat.Coprime d.natAbs X := by
    have h1 : Nat.Coprime d.natAbs lt1 :=
      hcop_d_all.coprime_dvd_right ((((dvd_mul_right lt1 lt2).trans (dvd_mul_right _ p₁)).trans
        (dvd_mul_right _ q₂)).trans (dvd_mul_right _ n₁'))
    have h2 : Nat.Coprime d.natAbs p₁ :=
      hcop_d_all.coprime_dvd_right (((dvd_mul_left p₁ (lt1 * lt2)).trans (dvd_mul_right _ q₂)).trans
        (dvd_mul_right _ n₁'))
    have h3 : Nat.Coprime d.natAbs n₁' := hcop_d_all.coprime_dvd_right (dvd_mul_left n₁' _)
    exact (h1.mul_right h2).mul_right h3
  have hc₀_dvd : c₀ ∣ b * q₁ * ℓ₂ := Nat.div_dvd_of_dvd (gcdInfty_dvd d.natAbs (b * q₁ * ℓ₂))
  have hmNum_eq : ∀ n₂' : ℕ, mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ = (X : ℤ) - ((step * n₂' : ℕ) : ℤ) :=
    fun _ => rfl
  refine Finset.sum_bij (fun p _ => mNat p₁ p₂ q₁ q₂ n₁' p.1 ℓ₁ ℓ₂ d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hp_prod, hcop_ll_n2, hval⟩ := Finset.mem_filter.mp hp
    obtain ⟨hn₂, hc⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨hn₂_dy, hcop_n2_all⟩ := Finset.mem_filter.mp hn₂
    obtain ⟨hc_lt, hcop_c⟩ := Finset.mem_filter.mp hc
    set m := mNat p₁ p₂ q₁ q₂ n₁' p.1 ℓ₁ ℓ₂ d
    have hmul : (m : ℤ) * d = (X : ℤ) - ((step * p.1 : ℕ) : ℤ) := by
      rw [← hmNum_eq p.1]; exact validM_mul_eq hval
    have hlin : (-d) * (m : ℤ) + (X : ℤ) = (step : ℤ) * (p.1 : ℤ) := by
      push_cast at hmul; linarith only [hmul]
    have hm_dy : m ∈ dyadic M := hval.2.2.2.1
    have hm_η : η ∣ m := hval.2.2.2.2.1
    have hm_c : m ≡ p.2 [MOD b * q₁ * p₂] := hval.2.2.2.2.2
    have hm_S : m ∈ S := by
      refine Finset.mem_filter.mpr ⟨hm_dy, ?_⟩
      have hdy := (mem_dyadic_iff (div_nonneg (by linarith only [hN]) hq1q2_posR.le)).mp hn₂_dy
      have hreal : (X : ℝ) - (m : ℝ) * (d : ℝ) = (step : ℝ) * (p.1 : ℝ) := by
        have h1 : (X : ℤ) - (m : ℤ) * d = (step : ℤ) * (p.1 : ℤ) := by linarith only [hlin]
        exact_mod_cast h1
      rw [hreal]
      have hlo : Y_lo < (step : ℝ) * (p.1 : ℝ) := by
        dsimp only [Y_lo]
        have h1 : N / (2 * ((q₁ * q₂ : ℕ) : ℝ)) = N / ((q₁ * q₂ : ℕ) : ℝ) / 2 := by ring
        rw [h1]
        exact mul_lt_mul_of_pos_left hdy.1 hstep_posR
      have hhi : (step : ℝ) * (p.1 : ℝ) ≤ Y_hi := by
        dsimp only [Y_hi]
        exact mul_le_mul_of_nonneg_left hdy.2 hstep_posR.le
      exact ⟨hlo, hhi⟩
    have hm_v : (m : ℤ) ≡ v [ZMOD (k : ℤ)] :=
      (hv m).mpr ⟨hm_η, ⟨(p.1 : ℤ), hlin⟩⟩
    have hm_cop_bqp : Nat.Coprime m (b * q₁ * p₂) := by
      have h1 : Nat.gcd m (b * q₁ * p₂) = Nat.gcd p.2 (b * q₁ * p₂) :=
        Nat.ModEq.gcd_eq hm_c
      exact h1.trans hcop_c
    have hcop_l1_n2 : Nat.Coprime ℓ₁ p.1 := hcop_ll_n2.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)
    have hcop_l2_n2 : Nat.Coprime ℓ₂ p.1 := hcop_ll_n2.coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
    have hcop_n1_n2 : Nat.Coprime n₁' p.1 := (hcop_n2_all.coprime_mul_left_right).symm
    have hcop_XY : Nat.Coprime X (step * p.1) := by
      have c1 : Nat.Coprime (lt1 * p₁) step :=
        (((hcop12.coprime_dvd_left hlt1_dvd).coprime_dvd_right hlt2_dvd).mul_right
          ((hcop12.coprime_dvd_left hlt1_dvd).coprime_dvd_right hq2_dvd)).mul_left
        (((hcop12.coprime_dvd_left hp1_dvd).coprime_dvd_right hlt2_dvd).mul_right
          ((hcop12.coprime_dvd_left hp1_dvd).coprime_dvd_right hq2_dvd))
      have c2 : Nat.Coprime (lt1 * p₁) p.1 :=
        (hcop_l1_n2.coprime_dvd_left hlt1_dvd).mul_left (hcop_l1_n2.coprime_dvd_left hp1_dvd)
      have c3 : Nat.Coprime n₁' step :=
        (hcop_l2_n1.symm.coprime_dvd_right hlt2_dvd).mul_right
          (hcop_l2_n1.symm.coprime_dvd_right hq2_dvd)
      exact (c1.mul_right c2).mul_left (c3.mul_right hcop_n1_n2)
    have hm_cop_X : Nat.Coprime m X := by
      refine Nat.coprime_of_dvd fun q hq hqm hqX => ?_
      have hqY : q ∣ step * p.1 := by
        have h1 : (q : ℤ) ∣ (X : ℤ) - (m : ℤ) * d :=
          dvd_sub (Int.natCast_dvd_natCast.mpr hqX)
            (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqm) d)
        have h2 : (X : ℤ) - (m : ℤ) * d = ((step * p.1 : ℕ) : ℤ) := by linarith only [hmul]
        exact Int.natCast_dvd_natCast.mp (h2 ▸ h1)
      exact hq.not_dvd_one (hcop_XY.gcd_eq_one ▸ Nat.dvd_gcd hqX hqY)
    have hm_cop_lt2 : Nat.Coprime m lt2 := by
      refine Nat.coprime_of_dvd fun q hq hqm hq2 => ?_
      have hqY : q ∣ step * p.1 := hq2.trans ((dvd_mul_right lt2 q₂).trans (dvd_mul_right step p.1))
      have hqX : q ∣ X := by
        have h1 : (q : ℤ) ∣ ((step * p.1 : ℕ) : ℤ) + (m : ℤ) * d :=
          dvd_add (Int.natCast_dvd_natCast.mpr hqY)
            (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqm) d)
        have h2 : ((step * p.1 : ℕ) : ℤ) + (m : ℤ) * d = (X : ℤ) := by linarith only [hmul]
        exact Int.natCast_dvd_natCast.mp (h2 ▸ h1)
      exact hq.not_dvd_one (hcop_XY.gcd_eq_one ▸ Nat.dvd_gcd hqX hqY)
    have hm_cop_γδ : Nat.Coprime m (γ * δ) := by
      have hmb : Nat.Coprime m b := hm_cop_bqp.coprime_mul_right_right.coprime_mul_right_right
      have hmq1 : Nat.Coprime m q₁ := hm_cop_bqp.coprime_mul_right_right.coprime_mul_left_right
      have hmp2 : Nat.Coprime m p₂ := hm_cop_bqp.coprime_mul_left_right
      have hmlt1 : Nat.Coprime m lt1 :=
        hm_cop_X.coprime_dvd_right ((dvd_mul_right lt1 p₁).trans (dvd_mul_right _ n₁'))
      have hmp1 : Nat.Coprime m p₁ :=
        hm_cop_X.coprime_dvd_right ((dvd_mul_left p₁ lt1).trans (dvd_mul_right _ n₁'))
      have hmn1 : Nat.Coprime m n₁' := hm_cop_X.coprime_dvd_right (dvd_mul_left n₁' _)
      have hml1 : Nat.Coprime m ℓ₁ := hlt1_mul ▸ hmq1.mul_right hmlt1
      have hml2 : Nat.Coprime m ℓ₂ := hlt2_mul ▸ hmp2.mul_right hm_cop_lt2
      exact (hmb.mul_right ((hmp1.mul_right hmp2).mul_right hmn1)).mul_right
        (hml1.mul_right hml2)
    have hdiv_eq : ((-d) * (m : ℤ) + (X : ℤ)) / (step : ℤ) = (p.1 : ℤ) := by
      rw [hlin, Int.mul_ediv_cancel_left _ (by omega : (step : ℤ) ≠ 0)]
    have hcop_n2_c₀ : Nat.Coprime (((-d) * (m : ℤ) + (X : ℤ)) / (step : ℤ)).natAbs c₀ := by
      rw [hdiv_eq, Int.natAbs_natCast]
      have h1 : Nat.Coprime p.1 b :=
        hcop_n2_all.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
      have h2 : Nat.Coprime p.1 q₁ :=
        hcop_n2_all.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right
      exact ((h1.mul_right h2).mul_right hcop_l2_n2.symm).coprime_dvd_right hc₀_dvd
    exact Finset.mem_filter.mpr ⟨hm_S, hm_v, hm_cop_γδ, hcop_n2_c₀⟩
  · intro a ha b' hb' heq
    obtain ⟨ha_prod, _, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb_prod, _, hvb⟩ := Finset.mem_filter.mp hb'
    obtain ⟨_, hca⟩ := Finset.mem_product.mp ha_prod
    obtain ⟨_, hcb⟩ := Finset.mem_product.mp hb_prod
    have hca_lt : a.2 < b * q₁ * p₂ := Finset.mem_range.mp (Finset.mem_filter.mp hca).1
    have hcb_lt : b'.2 < b * q₁ * p₂ := Finset.mem_range.mp (Finset.mem_filter.mp hcb).1
    have hma := validM_mul_eq hva
    have hmb := validM_mul_eq hvb
    rw [heq] at hma
    have hnum_eq : mNum p₁ p₂ q₁ q₂ n₁' a.1 ℓ₁ ℓ₂ = mNum p₁ p₂ q₁ q₂ n₁' b'.1 ℓ₁ ℓ₂ :=
      hma.symm.trans hmb
    rw [hmNum_eq, hmNum_eq] at hnum_eq
    have hstep_eq : step * a.1 = step * b'.1 := by
      have : ((step * a.1 : ℕ) : ℤ) = ((step * b'.1 : ℕ) : ℤ) := by linarith only [hnum_eq]
      exact_mod_cast this
    have hfst : a.1 = b'.1 := Nat.eq_of_mul_eq_mul_left hstep_pos hstep_eq
    have hmod_ab : a.2 ≡ b'.2 [MOD b * q₁ * p₂] := by
      have h1 : mNat p₁ p₂ q₁ q₂ n₁' a.1 ℓ₁ ℓ₂ d ≡ a.2 [MOD b * q₁ * p₂] := hva.2.2.2.2.2
      have h2 : mNat p₁ p₂ q₁ q₂ n₁' b'.1 ℓ₁ ℓ₂ d ≡ b'.2 [MOD b * q₁ * p₂] := hvb.2.2.2.2.2
      rw [heq] at h1
      exact h1.symm.trans h2
    have hsnd : a.2 = b'.2 := by
      change a.2 % (b * q₁ * p₂) = b'.2 % (b * q₁ * p₂) at hmod_ab
      rwa [Nat.mod_eq_of_lt hca_lt, Nat.mod_eq_of_lt hcb_lt] at hmod_ab
    exact Prod.ext hfst hsnd
  · intro m hm
    obtain ⟨hm_S, hm_v, hm_cop_γδ, hm_cop_c₀⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm_dy, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hm_S
    obtain ⟨hm_η, hm_step_dvd⟩ := (hv m).mp hm_v
    set y_int : ℤ := ((-d) * (m : ℤ) + (X : ℤ)) / (step : ℤ)
    have hy_mul : (step : ℤ) * y_int = (-d) * (m : ℤ) + (X : ℤ) :=
      Int.mul_ediv_cancel' hm_step_dvd
    have hy_real : (step : ℝ) * (y_int : ℝ) = (X : ℝ) - (m : ℝ) * (d : ℝ) := by
      have h1 : (step : ℤ) * y_int = (X : ℤ) - (m : ℤ) * d := by linarith only [hy_mul]
      exact_mod_cast h1
    have hy_lo : N / ((q₁ * q₂ : ℕ) : ℝ) / 2 < (y_int : ℝ) := by
      have h1 : Y_lo = (step : ℝ) * (N / ((q₁ * q₂ : ℕ) : ℝ) / 2) := by
        dsimp only [Y_lo]; ring
      rw [h1, ← hy_real] at hm_lo
      exact lt_of_mul_lt_mul_left hm_lo hstep_posR.le
    have hy_hi : (y_int : ℝ) ≤ N / ((q₁ * q₂ : ℕ) : ℝ) := by
      dsimp only [Y_hi] at hm_hi
      rw [← hy_real] at hm_hi
      exact le_of_mul_le_mul_left hm_hi hstep_posR
    have hy_posR : (0 : ℝ) < (y_int : ℝ) :=
      lt_trans (by positivity : (0 : ℝ) < N / ((q₁ * q₂ : ℕ) : ℝ) / 2) hy_lo
    have hy_pos : 0 < y_int := by exact_mod_cast hy_posR
    set n₂' : ℕ := y_int.toNat
    have hn₂_cast : (n₂' : ℤ) = y_int := Int.toNat_of_nonneg hy_pos.le
    have hn₂_abs : y_int.natAbs = n₂' := by omega
    have hn₂_dy : n₂' ∈ dyadic (N / ((q₁ * q₂ : ℕ) : ℝ)) := by
      rw [mem_dyadic_iff (div_nonneg (by linarith only [hN]) hq1q2_posR.le)]
      have hR : (n₂' : ℝ) = (y_int : ℝ) := by exact_mod_cast hn₂_cast
      rw [hR]; exact ⟨hy_lo, hy_hi⟩
    set c : ℕ := m % (b * q₁ * p₂)
    have hm_pos : 1 ≤ m := dyadic_pos hm_dy
    have hmNum_val : mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ = (m : ℤ) * d := by
      rw [hmNum_eq n₂']
      have h1 : ((step * n₂' : ℕ) : ℤ) = (step : ℤ) * y_int := by push_cast; rw [hn₂_cast]
      linarith only [h1, hy_mul]
    have hdiv_m : mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ / d = (m : ℤ) := by
      rw [hmNum_val, Int.mul_ediv_cancel _ hd_ne]
    have hmNat_eq : mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d = m := by
      unfold mNat; rw [hdiv_m]; omega
    have hcop_n2_d : Nat.Coprime n₂' d.natAbs := by
      refine Nat.coprime_of_dvd fun q hq hqn2 hqd => ?_
      have hqX : q ∣ X := by
        have h1 : (q : ℤ) ∣ ((step * n₂' : ℕ) : ℤ) + (m : ℤ) * d :=
          dvd_add (Int.natCast_dvd_natCast.mpr (hqn2.trans (dvd_mul_left n₂' step)))
            (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hqd) (m : ℤ))
        have h2 : ((step * n₂' : ℕ) : ℤ) + (m : ℤ) * d = (X : ℤ) := by
          have := hmNum_eq n₂'; linarith only [this, hmNum_val]
        exact Int.natCast_dvd_natCast.mp (h2 ▸ h1)
      exact hq.not_dvd_one (hcop_d_X.gcd_eq_one ▸ Nat.dvd_gcd hqd hqX)
    have hcop_n2_gi : Nat.Coprime n₂' (gcdInfty d.natAbs (b * q₁ * ℓ₂)) := by
      have hpos_bql : 1 ≤ b * q₁ * ℓ₂ := Nat.mul_pos (Nat.mul_pos hb hq1_pos) hℓ2_pos
      unfold gcdInfty
      rw [ite_eq_right (by omega : b * q₁ * ℓ₂ ≠ 0)]
      refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right _ ?_
      exact hcop_n2_d.coprime_dvd_right (Finset.mem_filter.mp hq).2
    have hcop_n2_bql2 : Nat.Coprime n₂' (b * q₁ * ℓ₂) := by
      rw [← gcdInfty_mul_div d.natAbs (b * q₁ * ℓ₂)]
      exact hcop_n2_gi.mul_right (hn₂_abs ▸ hm_cop_c₀)
    have hcop_n2_lt1n1 : Nat.Coprime n₂' (lt1 * n₁') := by
      refine Nat.coprime_of_dvd fun q hq hqn2 hq1 => ?_
      have hqX : q ∣ X := hq1.trans ⟨p₁, by dsimp only [X]; ring⟩
      have hqmd : (q : ℤ) ∣ (m : ℤ) * d := by
        have h1 : (q : ℤ) ∣ (X : ℤ) - ((step * n₂' : ℕ) : ℤ) :=
          dvd_sub (Int.natCast_dvd_natCast.mpr hqX)
            (Int.natCast_dvd_natCast.mpr (hqn2.trans (dvd_mul_left n₂' step)))
        have := hmNum_eq n₂'
        rwa [← this, hmNum_val] at h1
      have hqmd_nat : q ∣ m * d.natAbs := by
        have := Int.natCast_dvd.mp hqmd
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      rcases hq.dvd_mul.mp hqmd_nat with hqm | hqd
      · have hq_γδ : q ∣ γ * δ := by
          have hq_n1l1 : q ∣ n₁' * ℓ₁ := hq1.trans (mul_comm lt1 n₁' ▸ Nat.mul_dvd_mul_left n₁' hlt1_dvd)
          exact hq_n1l1.trans ⟨b * p₁ * p₂ * ℓ₂, by dsimp only [γ, δ]; ring⟩
        exact hq.not_dvd_one (hm_cop_γδ.gcd_eq_one ▸ Nat.dvd_gcd hqm hq_γδ)
      · exact hq.not_dvd_one (hcop_d_X.gcd_eq_one ▸ Nat.dvd_gcd hqd hqX)
    have hcop_n2_b : Nat.Coprime n₂' b := hcop_n2_bql2.coprime_mul_right_right.coprime_mul_right_right
    have hcop_n2_q1 : Nat.Coprime n₂' q₁ := hcop_n2_bql2.coprime_mul_right_right.coprime_mul_left_right
    have hcop_n2_l2 : Nat.Coprime n₂' ℓ₂ := hcop_n2_bql2.coprime_mul_left_right
    have hcop_n2_q2 : Nat.Coprime n₂' q₂ := hcop_n2_l2.coprime_dvd_right hq2_dvd
    have hcop_n2_lt1 : Nat.Coprime n₂' lt1 := hcop_n2_lt1n1.coprime_mul_right_right
    have hcop_n2_n1 : Nat.Coprime n₂' n₁' := hcop_n2_lt1n1.coprime_mul_left_right
    have hcop_n2_l1 : Nat.Coprime n₂' ℓ₁ := hlt1_mul ▸ hcop_n2_q1.mul_right hcop_n2_lt1
    have hcop_c : Nat.Coprime c (b * q₁ * p₂) := by
      have hm_bqp : Nat.Coprime m (b * q₁ * p₂) := by
        have h1 : Nat.Coprime m b := hm_cop_γδ.coprime_mul_right_right.coprime_mul_right_right
        have h2 : Nat.Coprime m q₁ :=
          hm_cop_γδ.coprime_mul_left_right.coprime_mul_right_right.coprime_dvd_right hq1_dvd
        have h3 : Nat.Coprime m p₂ :=
          hm_cop_γδ.coprime_mul_right_right.coprime_mul_left_right.coprime_mul_right_right.coprime_mul_left_right
        exact (h1.mul_right h2).mul_right h3
      have hmod : c ≡ m [MOD b * q₁ * p₂] := Nat.mod_modEq m (b * q₁ * p₂)
      exact (Nat.ModEq.gcd_eq hmod).trans hm_bqp
    refine ⟨(n₂', c), ?_, hmNat_eq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨hn₂_dy, ((hcop_n2_b.mul_right hcop_n2_q1).mul_right hcop_n2_q2).mul_right hcop_n2_n1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hbqp_pos), hcop_c⟩⟩,
      (hcop_n2_l1.symm.mul_left hcop_n2_l2.symm), ?_⟩
    refine ⟨hd_ne, ⟨(m : ℤ), by rw [hmNum_val, mul_comm]⟩, ?_, ?_, ?_, ?_⟩
    · rw [hdiv_m]; omega
    · rw [hdiv_m]; simpa using hm_dy
    · rw [hdiv_m]; simpa using hm_η
    · rw [hdiv_m]; simpa using (Nat.mod_modEq m (b * q₁ * p₂)).symm

-- Part 4: Kloosterman, Abel, and Parameter Bounds

private lemma total_variation_inv_le {b p₁ p₂ n₁' a₁ a₁' L_m R_m : ℕ}
    {M N A lam : ℝ} {ϑ : ℤ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hp1 : 1 ≤ p₁) (hp2 : 1 ≤ p₂)
    (hn₁ : n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)))
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A)
    (hLR : L_m ≤ R_m) (hL_dy : L_m ∈ dyadic M) (hR_dy : R_m ∈ dyadic M) :
    let γ : ℕ := b * (p₁ * p₂ * n₁')
    let φ : ℕ → ℝ := fun m => lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ)) / ((m : ℝ) * (γ : ℝ))
    ∑ m ∈ Finset.Ico L_m R_m, |φ m - φ (m + 1)| ≤
      4 * ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N) := by
  dsimp only
  set γ : ℕ := b * (p₁ * p₂ * n₁')
  set K : ℝ := lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ)) / (γ : ℝ)
  set φ : ℕ → ℝ := fun m => lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ)) / ((m : ℝ) * (γ : ℝ))
  have hφ_eq : ∀ m : ℕ, φ m = K / (m : ℝ) := fun m => by dsimp only [φ, K]; ring
  have hL_pos : 1 ≤ L_m := dyadic_pos hL_dy
  have hR_pos : 1 ≤ R_m := dyadic_pos hR_dy
  have hLR_pos : (0 : ℝ) < (L_m : ℝ) := by exact_mod_cast hL_pos
  have hRR_pos : (0 : ℝ) < (R_m : ℝ) := by exact_mod_cast hR_pos
  have hvar_le_K : ∑ m ∈ Finset.Ico L_m R_m, |φ m - φ (m + 1)| ≤ |K| / (L_m : ℝ) := by
    by_cases hK : 0 ≤ K
    · have hanti : ∀ m ∈ Finset.Ico L_m R_m, φ (m + 1) ≤ φ m := fun m hm => by
        rw [hφ_eq, hφ_eq]
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact div_le_div_of_nonneg_left hK hmpos hle
      rw [total_variation_antitone_le hLR φ hanti, hφ_eq, hφ_eq, abs_of_nonneg hK]
      have hnn : 0 ≤ K / (R_m : ℝ) := div_nonneg hK hRR_pos.le
      linarith only [hnn]
    · push Not at hK
      have hmono : ∀ m ∈ Finset.Ico L_m R_m, φ m ≤ φ (m + 1) := fun m hm => by
        rw [hφ_eq, hφ_eq]
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h1 : (-K) / ((m + 1 : ℕ) : ℝ) ≤ (-K) / (m : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hK]) hmpos hle
        have h2 : (-K) / ((m + 1 : ℕ) : ℝ) = -(K / ((m + 1 : ℕ) : ℝ)) := neg_div _ _
        have h3 : (-K) / (m : ℝ) = -(K / (m : ℝ)) := neg_div _ _
        linarith only [h1, h2, h3]
      rw [total_variation_monotone_le hLR φ hmono, hφ_eq, hφ_eq, abs_of_neg hK]
      have hnn : 0 ≤ (-K) / (R_m : ℝ) := div_nonneg (by linarith only [hK]) hRR_pos.le
      have hneg1 : (-K) / (L_m : ℝ) = -(K / (L_m : ℝ)) := neg_div _ _
      have hneg2 : (-K) / (R_m : ℝ) = -(K / (R_m : ℝ)) := neg_div _ _
      linarith only [hnn, hneg1, hneg2]
  have hγ_lo : (b : ℝ) * N / 2 < (γ : ℝ) := by
    have hgt := dyadic_gt_half hn₁
    have hp1p2_pos : (0 : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp1 hp2
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have h1 : N / 2 < ((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hgt hp1p2_pos
      have h3 : ((p₁ * p₂ : ℕ) : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ) / 2) = N / 2 := by
        field_simp [hp1p2_pos.ne']
      linarith only [h2, h3]
    have h4 := mul_lt_mul_of_pos_left h1 hb_pos
    have h5 : (γ : ℝ) = (b : ℝ) * (((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ)) := by
      dsimp only [γ]; push_cast; ring
    linarith only [h4, h5]
  have hL_lo : M / 2 < (L_m : ℝ) := dyadic_gt_half hL_dy
  have hden_lo : (b : ℝ) * M * N / 4 < (L_m : ℝ) * (γ : ℝ) := by
    have hbN_pos : 0 < (b : ℝ) * N / 2 := by positivity
    have hM2_pos : 0 < M / 2 := by positivity
    have hmul := mul_lt_mul'' hL_lo hγ_lo hM2_pos.le hbN_pos.le
    linarith only [hmul]
  have ha_diff : |(a₁ : ℝ) - (a₁' : ℝ)| ≤ A := by
    have h1 := dyadic_le (by linarith only [hA]) ha₁
    have h2 := dyadic_le (by linarith only [hA]) ha₁'
    have h3 : (0 : ℝ) ≤ (a₁ : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (a₁' : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    exact ⟨by linarith only [h2, h3], by linarith only [h1, h4]⟩
  have hnum_le : |lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ))| ≤ (ϑ.natAbs : ℝ) * A := by
    rw [abs_mul, abs_mul]
    have hϑ : |(ϑ : ℝ)| = (ϑ.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hϑ]
    calc |lam| * (ϑ.natAbs : ℝ) * |(a₁ : ℝ) - (a₁' : ℝ)|
        ≤ 1 * (ϑ.natAbs : ℝ) * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)) ha_diff
            (abs_nonneg _) (by positivity)
      _ = (ϑ.natAbs : ℝ) * A := by ring
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := lt_trans (by positivity) hγ_lo
  have hK_div : |K| / (L_m : ℝ) = |lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ))| / ((L_m : ℝ) * (γ : ℝ)) := by
    dsimp only [K]
    rw [abs_div, abs_of_pos hγ_pos, div_div, mul_comm (γ : ℝ) (L_m : ℝ)]
  have hbMN_pos : (0 : ℝ) < (b : ℝ) * M * N := by positivity
  calc ∑ m ∈ Finset.Ico L_m R_m, |φ m - φ (m + 1)|
      ≤ |K| / (L_m : ℝ) := hvar_le_K
    _ = |lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ))| / ((L_m : ℝ) * (γ : ℝ)) := hK_div
    _ ≤ ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N / 4) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_lo.le
    _ = 4 * ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N) := by ring

private lemma hck_sqf_vstar
    {b η L p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ : ℕ} {Lset : Finset ℕ} {ϑ d : ℤ}
    (hb : 1 ≤ b) (hA : IsAmpSet L Lset)
    (hcop_ηb : Nat.Coprime η b) (hcop_ηL : ∀ ℓ ∈ Lset, Nat.Coprime η ℓ)
    (hℓ1 : ℓ₁ ∈ Lset) (hℓ2 : ℓ₂ ∈ Lset)
    (hp1 : p₁ ∣ ℓ₁) (hq1 : q₁ ∣ ℓ₁) (hp2 : p₂ ∣ ℓ₂) (hq2 : q₂ ∣ ℓ₂)
    (hcop12 : Nat.Coprime ℓ₁ ℓ₂)
    (hcop_ll_bϑn1 : Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁'))
    (hn₁_pos : 1 ≤ n₁') :
    let step := (ℓ₂ / p₂) * q₂
    let k := η * step
    let γ := b * (p₁ * p₂ * n₁')
    let c₀ := (b * q₁ * ℓ₂) / gcdInfty d.natAbs (b * q₁ * ℓ₂)
    ∀ p ∈ c₀.primeFactors, p ∣ k → γ.factorization p ≤ 1 := by
  dsimp only
  intro p hp hpk
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpc₀ : p ∣ (b * q₁ * ℓ₂) / gcdInfty d.natAbs (b * q₁ * ℓ₂) := Nat.dvd_of_mem_primeFactors hp
  have hpbql : p ∣ b * q₁ * ℓ₂ :=
    hpc₀.trans (Nat.div_dvd_of_dvd (gcdInfty_dvd d.natAbs (b * q₁ * ℓ₂)))
  have hcop_η_bql : Nat.Coprime η (b * q₁ * ℓ₂) :=
    (hcop_ηb.mul_right ((hcop_ηL ℓ₁ hℓ1).coprime_dvd_right hq1)).mul_right (hcop_ηL ℓ₂ hℓ2)
  have hnot_η : ¬ p ∣ η := fun h =>
    hpp.not_dvd_one (hcop_η_bql.gcd_eq_one ▸ Nat.dvd_gcd h hpbql)
  have hp_step : p ∣ (ℓ₂ / p₂) * q₂ := (hpp.dvd_mul.mp hpk).resolve_left hnot_η
  have hp_ℓ2 : p ∣ ℓ₂ := by
    rcases hpp.dvd_mul.mp hp_step with h | h
    · exact h.trans (Nat.div_dvd_of_dvd hp2)
    · exact h.trans hq2
  have hℓ2_pos : 1 ≤ ℓ₂ := isAmpSet_pos hA hℓ2
  have hp1_pos : 1 ≤ p₁ := Nat.pos_of_dvd_of_pos hp1 (isAmpSet_pos hA hℓ1)
  have hp2_pos : 1 ≤ p₂ := Nat.pos_of_dvd_of_pos hp2 hℓ2_pos
  have hcop_ℓ2_b : Nat.Coprime ℓ₂ b :=
    (hcop_ll_bϑn1.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_ℓ2_n1 : Nat.Coprime ℓ₂ n₁' :=
    (hcop_ll_bϑn1.coprime_mul_left_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_ℓ2_p1 : Nat.Coprime ℓ₂ p₁ := hcop12.symm.coprime_dvd_right hp1
  have hnb : ¬ p ∣ b := fun h => hpp.not_dvd_one (hcop_ℓ2_b.gcd_eq_one ▸ Nat.dvd_gcd hp_ℓ2 h)
  have hnp1 : ¬ p ∣ p₁ := fun h => hpp.not_dvd_one (hcop_ℓ2_p1.gcd_eq_one ▸ Nat.dvd_gcd hp_ℓ2 h)
  have hnn1 : ¬ p ∣ n₁' := fun h => hpp.not_dvd_one (hcop_ℓ2_n1.gcd_eq_one ▸ Nat.dvd_gcd hp_ℓ2 h)
  rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnb,
    Nat.factorization_eq_zero_of_not_dvd hnp1,
    Nat.factorization_eq_zero_of_not_dvd hnn1]
  simp only [zero_add, add_zero]
  have hle_ℓ2 : p₂.factorization p ≤ ℓ₂.factorization p :=
    (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hp2 p
  rcases (hA.2 ℓ₂ hℓ2).2.2 with rfl | hℓ2p
  · exact absurd (Nat.dvd_one.mp hp_ℓ2) hpp.ne_one
  · have heq : p = ℓ₂ := (Nat.prime_dvd_prime_iff_eq hpp hℓ2p).mp hp_ℓ2
    subst heq
    rw [hpp.factorization_self] at hle_ℓ2
    exact hle_ℓ2

private lemma gcdInfty_eq_gcd_vstar
    {b η L p₁ p₂ q₂ n₁' ℓ₁ ℓ₂ : ℕ} {Lset : Finset ℕ} {ϑ : ℤ}
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hA : IsAmpSet L Lset)
    (hcop_ηb : Nat.Coprime η b)
    (hℓ1 : ℓ₁ ∈ Lset) (hℓ2 : ℓ₂ ∈ Lset)
    (hp1 : p₁ ∣ ℓ₁) (hp2 : p₂ ∣ ℓ₂) (hq2 : q₂ ∣ ℓ₂)
    (hcop12 : Nat.Coprime ℓ₁ ℓ₂)
    (hcop_ll_bϑn1 : Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁'))
    (hn₁_pos : 1 ≤ n₁') (hn₁_sqf : Squarefree n₁')
    (hcop_n1_p : Nat.Coprime n₁' (p₁ * p₂)) :
    let step := (ℓ₂ / p₂) * q₂
    let k := η * step
    let γ := b * (p₁ * p₂ * n₁')
    gcdInfty k γ = Nat.gcd k γ := by
  dsimp only
  have hℓ1_pos : 1 ≤ ℓ₁ := isAmpSet_pos hA hℓ1
  have hℓ2_pos : 1 ≤ ℓ₂ := isAmpSet_pos hA hℓ2
  have hp1_pos : 1 ≤ p₁ := Nat.pos_of_dvd_of_pos hp1 hℓ1_pos
  have hp2_pos : 1 ≤ p₂ := Nat.pos_of_dvd_of_pos hp2 hℓ2_pos
  have hq2_pos : 1 ≤ q₂ := Nat.pos_of_dvd_of_pos hq2 hℓ2_pos
  have hlt2_pos : 1 ≤ ℓ₂ / p₂ := Nat.div_pos (Nat.le_of_dvd hℓ2_pos hp2) hp2_pos
  have hk_pos : 1 ≤ η * ((ℓ₂ / p₂) * q₂) := Nat.mul_pos hη (Nat.mul_pos hlt2_pos hq2_pos)
  have hγ_pos : 1 ≤ b * (p₁ * p₂ * n₁') := Nat.mul_pos hb (Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hn₁_pos)
  apply gcdInfty_eq_gcd_of_factorization_le hk_pos hγ_pos
  intro p hp hpk
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hk_ge1 : 1 ≤ (η * ((ℓ₂ / p₂) * q₂)).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp (by omega) hpk
  have hcop_kb : Nat.Coprime (η * ((ℓ₂ / p₂) * q₂)) b := by
    have hcop_ℓ2_b : Nat.Coprime ℓ₂ b :=
      (hcop_ll_bϑn1.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
    exact hcop_ηb.mul_left ((hcop_ℓ2_b.coprime_dvd_left (Nat.div_dvd_of_dvd hp2)).mul_left
      (hcop_ℓ2_b.coprime_dvd_left hq2))
  have hnb : ¬ p ∣ b := fun h => hpp.not_dvd_one (hcop_kb.gcd_eq_one ▸ Nat.dvd_gcd hpk h)
  have hsqf_p1 : Squarefree p₁ := by
    rcases (hA.2 ℓ₁ hℓ1).2.2 with rfl | hℓ1p
    · rw [Nat.dvd_one.mp hp1]; exact squarefree_one
    · exact hℓ1p.squarefree.squarefree_of_dvd hp1
  have hsqf_p2 : Squarefree p₂ := by
    rcases (hA.2 ℓ₂ hℓ2).2.2 with rfl | hℓ2p
    · rw [Nat.dvd_one.mp hp2]; exact squarefree_one
    · exact hℓ2p.squarefree.squarefree_of_dvd hp2
  have hcop_p1p2 : Nat.Coprime p₁ p₂ := (hcop12.coprime_dvd_left hp1).coprime_dvd_right hp2
  have hsqf_prod : Squarefree (p₁ * p₂ * n₁') := by
    have h12 : Squarefree (p₁ * p₂) := (Nat.squarefree_mul hcop_p1p2).mpr ⟨hsqf_p1, hsqf_p2⟩
    exact (Nat.squarefree_mul hcop_n1_p.symm).mpr ⟨h12, hn₁_sqf⟩
  have hle1 : (p₁ * p₂ * n₁').factorization p ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow : p ^ 2 ∣ p₁ * p₂ * n₁' :=
      (hpp.pow_dvd_iff_le_factorization (by positivity)).mpr hgt
    exact hpp.not_isUnit (hsqf_prod p (by simpa [sq] using hpow))
  rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnb, zero_add]
  omega

private lemma sqrt_gamma1_mul_k_bound
    {b η L p₁ p₂ q₂ n₁' ℓ₁ ℓ₂ L_m R_m : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hN : 1 ≤ N)
    (hMLN : M ≤ 3 * (L : ℝ) * N) (hA : IsAmpSet L Lset)
    (hℓ1 : ℓ₁ ∈ Lset) (hℓ2 : ℓ₂ ∈ Lset)
    (hp1 : p₁ ∣ ℓ₁) (hp2 : p₂ ∣ ℓ₂) (hq2 : q₂ ∣ ℓ₂)
    (hcop12 : Nat.Coprime ℓ₁ ℓ₂)
    (hcop_ll_bϑn1 : Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁'))
    (hn₁ : n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)))
    (hlen : ((R_m + 1 - L_m : ℕ) : ℝ) ≤ M)
    (hgi_eq : gcdInfty (η * ((ℓ₂ / p₂) * q₂)) (b * (p₁ * p₂ * n₁')) =
      Nat.gcd (η * ((ℓ₂ / p₂) * q₂)) (b * (p₁ * p₂ * n₁'))) :
    let lt2 := ℓ₂ / p₂
    let k := η * (lt2 * q₂)
    let γ := b * (p₁ * p₂ * n₁')
    let γ₁ := γ / gcdInfty k γ
    Real.sqrt (γ₁ : ℝ) *
        (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1)) ≤
      8 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1) := by
  dsimp only
  set lt2 := ℓ₂ / p₂
  set k := η * (lt2 * q₂)
  set γ := b * (p₁ * p₂ * n₁')
  set h := Nat.gcd k γ
  set γ₁ := γ / gcdInfty k γ
  have hℓ1_pos : 1 ≤ ℓ₁ := isAmpSet_pos hA hℓ1
  have hℓ2_pos : 1 ≤ ℓ₂ := isAmpSet_pos hA hℓ2
  have hp1_pos : 1 ≤ p₁ := Nat.pos_of_dvd_of_pos hp1 hℓ1_pos
  have hp2_pos : 1 ≤ p₂ := Nat.pos_of_dvd_of_pos hp2 hℓ2_pos
  have hq2_pos : 1 ≤ q₂ := Nat.pos_of_dvd_of_pos hq2 hℓ2_pos
  have hlt2_pos : 1 ≤ lt2 := Nat.div_pos (Nat.le_of_dvd hℓ2_pos hp2) hp2_pos
  have hn₁_pos : 1 ≤ n₁' := dyadic_pos hn₁
  have hk_pos : 1 ≤ k := Nat.mul_pos hη (Nat.mul_pos hlt2_pos hq2_pos)
  have hγ_pos : 1 ≤ γ := Nat.mul_pos hb (Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hn₁_pos)
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd hγ_pos (gcdInfty_dvd k γ)) (gcdInfty_pos hγ_pos)
  have hcop_lt2_p2 : Nat.Coprime lt2 p₂ := by
    rcases (hA.2 ℓ₂ hℓ2).2.2 with rfl | hℓ2p
    · rw [Nat.dvd_one.mp hp2]; exact Nat.coprime_one_right _
    · rcases hℓ2p.eq_one_or_self_of_dvd p₂ hp2 with rfl | rfl
      · exact Nat.coprime_one_right _
      · dsimp only [lt2]; rw [Nat.div_self hℓ2p.pos]; exact Nat.coprime_one_left _
  have hcop_lt2_γ : Nat.Coprime lt2 γ := by
    have hlt2_dvd : lt2 ∣ ℓ₂ := Nat.div_dvd_of_dvd hp2
    have c1 : Nat.Coprime lt2 b :=
      ((hcop_ll_bϑn1.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left
        (dvd_mul_left ℓ₂ ℓ₁)).coprime_dvd_left hlt2_dvd
    have c2 : Nat.Coprime lt2 p₁ := (hcop12.symm.coprime_dvd_right hp1).coprime_dvd_left hlt2_dvd
    have c3 : Nat.Coprime lt2 n₁' :=
      ((hcop_ll_bϑn1.coprime_mul_left_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)).coprime_dvd_left hlt2_dvd
    exact c1.mul_right ((c2.mul_right hcop_lt2_p2).mul_right c3)
  have hh_le : h ≤ η * q₂ := by
    have heq : h = Nat.gcd (η * q₂) γ := by
      dsimp only [h, k]
      rw [show η * (lt2 * q₂) = lt2 * (η * q₂) by ring]
      exact hcop_lt2_γ.gcd_mul_left_cancel (η * q₂)
    rw [heq]
    exact Nat.le_of_dvd (Nat.mul_pos hη hq2_pos) (Nat.gcd_dvd_left _ _)
  have hγ₁_mul_h : h * γ₁ = γ := by
    dsimp only [γ₁]; rw [← hgi_eq]; exact gcdInfty_mul_div k γ
  have hsq_nat : γ * lt2 ^ 2 ≤ γ₁ * k ^ 2 := by
    have hh_pos : 1 ≤ h := Nat.gcd_pos_of_pos_right k hγ_pos
    have h1 : h ≤ η * η * q₂ * q₂ := by
      have hη2 : η ≤ η * η := Nat.le_mul_self η
      have hq22 : q₂ ≤ q₂ * q₂ := Nat.le_mul_self q₂
      calc h ≤ η * q₂ := hh_le
        _ ≤ (η * η) * (q₂ * q₂) := Nat.mul_le_mul hη2 hq22
        _ = η * η * q₂ * q₂ := by ring
    have h2 : h * (γ * lt2 ^ 2) ≤ (η * η * q₂ * q₂) * (γ * lt2 ^ 2) :=
      Nat.mul_le_mul_right _ h1
    have h3 : (η * η * q₂ * q₂) * (γ * lt2 ^ 2) = h * (γ₁ * k ^ 2) := by
      calc (η * η * q₂ * q₂) * (γ * lt2 ^ 2)
          = γ * (η * (lt2 * q₂)) ^ 2 := by ring
        _ = (h * γ₁) * k ^ 2 := by rw [hγ₁_mul_h]
        _ = h * (γ₁ * k ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left (h3 ▸ h2) hh_pos
  have hsqrt_comp : Real.sqrt (γ : ℝ) * (lt2 : ℝ) ≤ Real.sqrt (γ₁ : ℝ) * (k : ℝ) := by
    have hsqR : (Real.sqrt (γ : ℝ) * (lt2 : ℝ)) ^ 2 ≤ (Real.sqrt (γ₁ : ℝ) * (k : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast hsq_nat
    have hnn1 : 0 ≤ Real.sqrt (γ : ℝ) * (lt2 : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (γ₁ : ℝ) * (k : ℝ) := by positivity
    nlinarith only [hsqR, hnn1, hnn2]
  have hp1p2_posR : (0 : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp1_pos hp2_pos
  have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hγ_le_bN : (γ : ℝ) ≤ (b : ℝ) * N := by
    have hle := dyadic_le (div_nonneg (by linarith only [hN]) hp1p2_posR.le) hn₁
    have h1 : ((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ) ≤ N := by
      have h2 := mul_le_mul_of_nonneg_left hle hp1p2_posR.le
      have h3 : ((p₁ * p₂ : ℕ) : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ)) = N := by
        field_simp [hp1p2_posR.ne']
      linarith only [h2, h3]
    have h4 : (γ : ℝ) = (b : ℝ) * (((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ)) := by
      dsimp only [γ]; push_cast; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left h1 hb_posR.le
  have hγ_gt_half : (b : ℝ) * N / 2 < (γ : ℝ) := by
    have hgt := dyadic_gt_half hn₁
    have h1 : N / 2 < ((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hgt hp1p2_posR
      have h3 : ((p₁ * p₂ : ℕ) : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ) / 2) = N / 2 := by
        field_simp [hp1p2_posR.ne']
      linarith only [h2, h3]
    have h4 := mul_lt_mul_of_pos_left h1 hb_posR
    have h5 : (γ : ℝ) = (b : ℝ) * (((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ)) := by
      dsimp only [γ]; push_cast; ring
    linarith only [h4, h5]
  have hlt2_ge : (L : ℝ) / (p₂ : ℝ) ≤ (lt2 : ℝ) := by
    have hp2_posR : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2_pos
    rw [div_le_iff₀ hp2_posR]
    have h1 : L ≤ lt2 * p₂ := by
      have := (hA.2 ℓ₂ hℓ2).1
      have hmul : lt2 * p₂ = ℓ₂ := Nat.div_mul_cancel hp2
      omega
    exact_mod_cast h1
  have hdenom_lo : (L : ℝ) / (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N / 2) ≤ Real.sqrt (γ₁ : ℝ) * (k : ℝ) := by
    calc (L : ℝ) / (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N / 2)
        ≤ (lt2 : ℝ) * Real.sqrt (γ : ℝ) :=
          mul_le_mul hlt2_ge (Real.sqrt_le_sqrt hγ_gt_half.le) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = Real.sqrt (γ : ℝ) * (lt2 : ℝ) := mul_comm _ _
      _ ≤ Real.sqrt (γ₁ : ℝ) * (k : ℝ) := hsqrt_comp
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hA.1
  have hp2_posR : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2_pos
  have hterm1 : Real.sqrt (γ₁ : ℝ) * (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) ≤
      5 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) := by
    have hγ₁_posR : (0 : ℝ) < (γ₁ : ℝ) := by exact_mod_cast hγ₁_pos
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hsimp : Real.sqrt (γ₁ : ℝ) * (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) =
        ((R_m + 1 - L_m : ℕ) : ℝ) / (Real.sqrt (γ₁ : ℝ) * (k : ℝ)) := by
      have hne : Real.sqrt (γ₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hγ₁_posR).ne'
      field_simp [hne, hγ₁_posR.ne', hk_posR.ne']
      rw [Real.sq_sqrt hγ₁_posR.le, mul_comm]
    rw [hsimp]
    have hden_pos : 0 < (L : ℝ) / (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N / 2) := by positivity
    have hstep1 : ((R_m + 1 - L_m : ℕ) : ℝ) / (Real.sqrt (γ₁ : ℝ) * (k : ℝ)) ≤
        (3 * (L : ℝ) * N) / ((L : ℝ) / (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N / 2)) :=
      div_le_div₀ (by positivity) (hlen.trans hMLN) hden_pos hdenom_lo
    have hstep2 : (3 * (L : ℝ) * N) / ((L : ℝ) / (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N / 2)) ≤
        5 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) := by
      rw [div_le_iff₀ hden_pos]
      have hsq_bN : Real.sqrt ((b : ℝ) * N) * Real.sqrt ((b : ℝ) * N / 2) =
          (b : ℝ) * N / Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by positivity),
          show (b : ℝ) * N * ((b : ℝ) * N / 2) = ((b : ℝ) * N) ^ 2 / 2 by ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have h3sqrt2 : 3 * Real.sqrt 2 ≤ 5 := by
        have h1 : (3 * Real.sqrt 2) ^ 2 ≤ (5 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [h1, Real.sqrt_nonneg 2]
      have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hcalc : 5 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) *
          ((L : ℝ) / (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N / 2)) =
          (5 / Real.sqrt 2) * (b : ℝ) * (L : ℝ) * N := by
        have h1 : 5 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) *
            ((L : ℝ) / (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N / 2)) =
            5 * (L : ℝ) * (Real.sqrt ((b : ℝ) * N) * Real.sqrt ((b : ℝ) * N / 2)) := by
          field_simp [hp2_posR.ne']
        rw [h1, hsq_bN]; ring
      rw [hcalc]
      have h5ge3 : 3 ≤ 5 / Real.sqrt 2 := (le_div_iff₀ hsqrt2_pos).mpr h3sqrt2
      have h3le : 3 * (L : ℝ) * N ≤ (5 / Real.sqrt 2) * (L : ℝ) * N := by
        have hLN_nn : 0 ≤ (L : ℝ) * N := by positivity
        nlinarith only [h5ge3, hLN_nn]
      have hb_mul : (5 / Real.sqrt 2) * (L : ℝ) * N ≤ (5 / Real.sqrt 2) * (b : ℝ) * (L : ℝ) * N := by
        have hnn : 0 ≤ (5 / Real.sqrt 2) * (L : ℝ) * N := by positivity
        nlinarith only [hb_ge1, hnn]
      linarith only [h3le, hb_mul]
    exact hstep1.trans hstep2
  have hlog_ge1 : 1 ≤ Real.log (γ₁ : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hγ₁_pos : (1 : ℝ) ≤ (γ₁ : ℝ))
    linarith only [this]
  have hγ₁_le_γ : (γ₁ : ℝ) ≤ (γ : ℝ) := by
    exact_mod_cast Nat.div_le_self γ (gcdInfty k γ)
  have hterm2 : Real.sqrt (γ₁ : ℝ) * (3 * (Real.log (γ₁ : ℝ) + 1)) ≤
      3 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1) := by
    have hsqrt_le : Real.sqrt (γ₁ : ℝ) ≤ (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) := by
      have hp2_ge1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp2_pos
      have h1 : Real.sqrt (γ₁ : ℝ) ≤ Real.sqrt ((b : ℝ) * N) :=
        Real.sqrt_le_sqrt (hγ₁_le_γ.trans hγ_le_bN)
      nlinarith only [h1, hp2_ge1, Real.sqrt_nonneg ((b : ℝ) * N)]
    have hnn : 0 ≤ 3 * (Real.log (γ₁ : ℝ) + 1) := by linarith only [hlog_ge1]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le hnn
    linarith only [hmul]
  have hterm1' : Real.sqrt (γ₁ : ℝ) * (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) ≤
      5 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1) := by
    have hnn : 0 ≤ 5 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) := by positivity
    nlinarith only [hterm1, hlog_ge1, hnn]
  rw [mul_add]
  linarith only [hterm1', hterm2]

private lemma inner_m_sum_bound
    {b η L : ℕ} {M N A lam : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ a₁ a₁' : ℕ} {d : ℤ}
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A)
    (hMLN : M ≤ 3 * (L : ℝ) * N) (hlam : |lam| ≤ 1)
    (hAmp : IsAmpSet L Lset)
    (hcop_bϑ : Nat.Coprime b ϑ.natAbs)
    (hcop_ηb : Nat.Coprime η b)
    (hcop_ηL : ∀ ℓ ∈ Lset, Nat.Coprime η ℓ)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂)
    (hu : (ℓ₁, ℓ₂, d) ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁')
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) :
    let γ := b * (p₁ * p₂ * n₁')
    let δ := ℓ₁ * ℓ₂
    let c₀ := (b * q₁ * ℓ₂) / gcdInfty d.natAbs (b * q₁ * ℓ₂)
    let k := η * ((ℓ₂ / p₂) * q₂)
    let γ₁ := γ / gcdInfty k γ
    ‖∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d,
      vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' p.1 ℓ₁ ℓ₂ d)‖ ≤
    256 * (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
      ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
      ((Nat.divisors γ₁).card : ℝ) * (Real.log (γ₁ : ℝ) + 1) *
      ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N)) *
      Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) := by
  dsimp only
  set lt1 := ℓ₁ / q₁
  set lt2 := ℓ₂ / p₂
  set X := lt1 * p₁ * n₁'
  set step := lt2 * q₂
  set γ := b * (p₁ * p₂ * n₁')
  set δ := ℓ₁ * ℓ₂
  set c₀ := (b * q₁ * ℓ₂) / gcdInfty d.natAbs (b * q₁ * ℓ₂)
  set k := η * step
  set γ₁ := γ / gcdInfty k γ
  have hpos := quadSet_pos hAmp hpq
  have hp1_pos : 1 ≤ p₁ := hpos.1
  have hp2_pos : 1 ≤ p₂ := hpos.2.1
  have hq1_pos : 1 ≤ q₁ := hpos.2.2.1
  have hq2_pos : 1 ≤ q₂ := hpos.2.2.2
  have hu_mem := Finset.mem_filter.mp hu
  obtain ⟨hℓ1_mem, hℓ2_d⟩ := Finset.mem_product.mp hu_mem.1
  obtain ⟨hℓ2_mem, hd_mem⟩ := Finset.mem_product.mp hℓ2_d
  obtain ⟨hℓ1_L, hp1_dvd, hq1_dvd⟩ := Finset.mem_filter.mp hℓ1_mem
  obtain ⟨hℓ2_L, hp2_dvd, hq2_dvd⟩ := Finset.mem_filter.mp hℓ2_mem
  obtain ⟨hcop_ll_bϑn1, hcop12, hcop_d_all⟩ := hu_mem.2
  obtain ⟨hn₁_dy, hn₁_sqf, hn₁_cop⟩ := Finset.mem_filter.mp hn₁
  have hn₁_pos : 1 ≤ n₁' := dyadic_pos hn₁_dy
  have hℓ1_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ1_L
  have hℓ2_pos : 1 ≤ ℓ₂ := isAmpSet_pos hAmp hℓ2_L
  have hlt2_pos : 1 ≤ lt2 := Nat.div_pos (Nat.le_of_dvd hℓ2_pos hp2_dvd) hp2_pos
  have hstep_pos : 1 ≤ step := Nat.mul_pos hlt2_pos hq2_pos
  have hk_pos : 1 ≤ k := Nat.mul_pos hη hstep_pos
  have hγ_pos : 1 ≤ γ := Nat.mul_pos hb (Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hn₁_pos)
  have hδ_pos : 1 ≤ δ := Nat.mul_pos hℓ1_pos hℓ2_pos
  have hbql_pos : 1 ≤ b * q₁ * ℓ₂ := Nat.mul_pos (Nat.mul_pos hb hq1_pos) hℓ2_pos
  have hc₀_pos : 1 ≤ c₀ := Nat.div_pos (Nat.le_of_dvd hbql_pos (gcdInfty_dvd _ _)) (gcdInfty_pos hbql_pos)
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd hγ_pos (gcdInfty_dvd k γ)) (gcdInfty_pos hγ_pos)
  have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos)
  have hd_ne : d ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd_ne
  have hcop_ηs : Nat.Coprime η step :=
    ((hcop_ηL ℓ₂ hℓ2_L).coprime_dvd_right (Nat.div_dvd_of_dvd hp2_dvd)).mul_right
      ((hcop_ηL ℓ₂ hℓ2_L).coprime_dvd_right hq2_dvd)
  have hcop_ds : Nat.Coprime d.natAbs step := by
    have h1 : Nat.Coprime d.natAbs lt2 :=
      hcop_d_all.coprime_dvd_right ((((dvd_mul_left lt2 lt1).trans (dvd_mul_right _ p₁)).trans
        (dvd_mul_right _ q₂)).trans (dvd_mul_right _ n₁'))
    have h2 : Nat.Coprime d.natAbs q₂ :=
      hcop_d_all.coprime_dvd_right ((dvd_mul_left q₂ _).trans (dvd_mul_right _ n₁'))
    exact h1.mul_right h2
  obtain ⟨v, hv⟩ := exists_crt_linear_modEq (X := X) hstep_pos hcop_ηs hcop_ds
  have hbij := inner_sum_bij_m hb hN hAmp hpq hu hv
    (vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam)
  dsimp only at hbij
  rw [hbij]
  set Y_lo := (step : ℝ) * (N / (2 * ((q₁ * q₂ : ℕ) : ℝ)))
  set Y_hi := (step : ℝ) * (N / ((q₁ * q₂ : ℕ) : ℝ))
  set S := (dyadic M).filter (fun m : ℕ =>
    Y_lo < (X : ℝ) - (m : ℝ) * (d : ℝ) ∧ (X : ℝ) - (m : ℝ) * (d : ℝ) ≤ Y_hi)
  by_cases hS : S.Nonempty
  · obtain ⟨hSeq, hLR, hL_dy, hR_dy, hlen⟩ :=
      convex_filter_dyadic_eq_Icc (by linarith only [hM]) hS
    set L_m := S.min' hS
    set R_m := S.max' hS
    have hSeq' : S = Finset.Icc L_m R_m := hSeq
    rw [hSeq']
    set α : ℤ := ϑ * ((a₁ : ℤ) - (a₁' : ℤ))
    set φ : ℕ → ℝ := fun m => lam * (ϑ : ℝ) * ((a₁ : ℝ) - (a₁' : ℝ)) / ((m : ℝ) * (γ : ℝ))
    set V : ℝ := 4 * ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)
    have hV_nn : 0 ≤ V := by positivity
    have hvar : ∑ m ∈ Finset.Ico L_m R_m, |φ m - φ (m + 1)| ≤ V :=
      total_variation_inv_le hb hM hN hA_ge1 hlam hp1_pos hp2_pos hn₁_dy ha₁ ha₁' hLR hL_dy hR_dy
    have hd_cop : Nat.Coprime (-d).natAbs (c₀ * step) := by
      rw [Int.natAbs_neg]
      exact (coprime_div_gcdInfty hd_pos hbql_pos).mul_right hcop_ds
    have hstep_cong : ∀ m : ℕ, (m : ℤ) ≡ v [ZMOD (k : ℤ)] → (step : ℤ) ∣ (-d) * (m : ℤ) + (X : ℤ) :=
      fun m hm => ((hv m).mp hm).2
    have hck : ∀ p ∈ c₀.primeFactors, p ∣ k → γ.factorization p ≤ 1 :=
      hck_sqf_vstar hb hAmp hcop_ηb hcop_ηL hℓ1_L hℓ2_L hp1_dvd hq1_dvd hp2_dvd hq2_dvd
        hcop12 hcop_ll_bϑn1 hn₁_pos
    have hkl := incomplete_kloosterman_ap_div_coprime_phase L_m R_m k step γ δ c₀
      hk_pos hstep_pos (dvd_mul_left step η) hγ_pos hδ_pos hc₀_pos v α (-d) (X : ℤ)
      hd_cop hstep_cong hck φ V hV_nn hvar
    dsimp only at hkl
    have hcop_n1_p : Nat.Coprime n₁' (p₁ * p₂) := by
      have h1 : Nat.Coprime n₁' p₁ := hn₁_cop.coprime_mul_right_right.coprime_mul_left_right
      have h2 : Nat.Coprime n₁' p₂ := hn₁_cop.coprime_mul_left_right
      exact h1.mul_right h2
    have hgi_eq : gcdInfty k γ = Nat.gcd k γ :=
      gcdInfty_eq_gcd_vstar hb hη hAmp hcop_ηb hℓ1_L hℓ2_L hp1_dvd hp2_dvd hq2_dvd
        hcop12 hcop_ll_bϑn1 hn₁_pos hn₁_sqf hcop_n1_p
    have hratio1 : ((gcdInfty k γ : ℕ) : ℝ) / ((Nat.gcd k γ : ℕ) : ℝ) = 1 := by
      rw [hgi_eq]
      exact div_self (by exact_mod_cast (Nat.gcd_pos_of_pos_right k hγ_pos).ne')
    have hcop_ϑ_γ : Nat.Coprime ϑ.natAbs γ := by
      have hq_cop : Nat.Coprime (b * ϑ.natAbs) (p₁ * p₂ * q₁ * q₂) := (Finset.mem_filter.mp hpq).2.2.1
      have h1 : Nat.Coprime ϑ.natAbs (p₁ * p₂) :=
        (Nat.Coprime.coprime_dvd_left (dvd_mul_left ϑ.natAbs b) hq_cop).coprime_dvd_right
          ((dvd_mul_right (p₁ * p₂) q₁).trans (dvd_mul_right _ q₂))
      have h2 : Nat.Coprime ϑ.natAbs n₁' :=
        (hn₁_cop.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right).symm
      exact hcop_bϑ.symm.mul_right (h1.mul_right h2)
    have hgcd_le : Nat.gcd α.natAbs γ₁ ≤ Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ := by
      have hcop_ϑ_γ1 : Nat.Coprime ϑ.natAbs γ₁ :=
        hcop_ϑ_γ.coprime_dvd_right (Nat.div_dvd_of_dvd (gcdInfty_dvd k γ))
      have h1 : Nat.gcd α.natAbs γ₁ = Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ₁ := by
        dsimp only [α]; rw [Int.natAbs_mul]; exact hcop_ϑ_γ1.gcd_mul_left_cancel _
      rw [h1]
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hγ_pos)
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd (gcdInfty_dvd k γ))))
    have hsqrt_split : Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) ≤
        Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) * Real.sqrt (γ₁ : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le)) (Real.sqrt_nonneg _)
    have habel : 1 + 2 * Real.pi * V ≤ 32 * (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hX_nn : 0 ≤ ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N) := by positivity
      have hV_eq : V = 4 * (((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) := by dsimp only [V]; ring
      rw [hV_eq]
      nlinarith only [hpi4, hX_nn]
    have hmain_k := sqrt_gamma1_mul_k_bound hb hη hN hMLN hAmp hℓ1_L hℓ2_L
      hp1_dvd hp2_dvd hq2_dvd hcop12 hcop_ll_bϑn1 hn₁_dy hlen hgi_eq
    dsimp only at hmain_k
    rw [hratio1, mul_one] at hkl
    have hkl' :
        ‖∑ m ∈ (Finset.Icc L_m R_m).filter (fun m : ℕ =>
            (m : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime m (γ * δ) ∧
            Nat.Coprime (((-d) * (m : ℤ) + (X : ℤ)) / (step : ℤ)).natAbs c₀),
          vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam m‖ ≤
        (1 + 2 * Real.pi * V) * (((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
          ((Nat.divisors γ₁).card : ℝ) *
          Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
          (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) +
           3 * (Real.log (γ₁ : ℝ) + 1))) := hkl
    have hbody_le :
        Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
          (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1)) ≤
        Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) *
          (8 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1)) := by
      calc _ ≤ (Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) * Real.sqrt (γ₁ : ℝ)) *
              (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hsqrt_split (by positivity)
        _ = Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) *
              (Real.sqrt (γ₁ : ℝ) *
                (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1))) := by ring
        _ ≤ Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) *
              (8 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hmain_k (Real.sqrt_nonneg _)
    calc _ ≤ (1 + 2 * Real.pi * V) * (((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
              ((Nat.divisors γ₁).card : ℝ) *
              (Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) *
                (8 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1)))) := by
            refine hkl'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hassoc : ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
                ((Nat.divisors γ₁).card : ℝ) *
                Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
                (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1)) =
              (((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
                ((Nat.divisors γ₁).card : ℝ)) *
              (Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
                (((R_m + 1 - L_m : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1))) := by
              ring
            rw [hassoc]
            exact mul_le_mul_of_nonneg_left hbody_le
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      _ ≤ (32 * (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N))) *
            (((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
              ((Nat.divisors γ₁).card : ℝ) *
              (Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) *
                (8 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1)))) := by
            have hlog1_nn : 0 ≤ Real.log (γ₁ : ℝ) + 1 := by linarith only [hlog_nn]
            have hfac_nn : 0 ≤ ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
                ((Nat.divisors γ₁).card : ℝ) *
                (Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) *
                  (8 * (p₂ : ℝ) * Real.sqrt ((b : ℝ) * N) * (Real.log (γ₁ : ℝ) + 1))) :=
              mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                  (Real.sqrt_nonneg _)) hlog1_nn))
            exact mul_le_mul_of_nonneg_right habel hfac_nn
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity

-- Part 5: Summing Over (a1, a1'), Divisor/Log Factor, and Main Theorem

private lemma sum_a1_a1'_sqrt_gcd_le (A : ℝ) (hA : 0 ≤ A) (γ : ℕ) (hγ : 1 ≤ γ) (ν : ℕ → ℂ) :
    ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
      ‖ν a₁‖ * ‖ν a₁'‖ * Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) ≤
    2 * (l2Norm (dyadic A) ν) ^ 2 * ((Nat.divisors γ).card : ℝ) * A := by
  have hsqrt_le : ∀ g : ℕ, Real.sqrt (g : ℝ) ≤ (g : ℝ) := fun g => by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      rw [Real.sqrt_le_left (by linarith only [hg1])]
      nlinarith only [hg1]
  have h1 :
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
        ‖ν a₁‖ * ‖ν a₁'‖ * Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) ≤
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if a₁' ≠ a₁ then
          ((‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2) * (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ)
        else 0 := by
    refine Finset.sum_le_sum fun a₁ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun a₁' _ => ?_
    split_ifs
    · have ham : ‖ν a₁‖ * ‖ν a₁'‖ ≤ (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 := by
        nlinarith only [sq_nonneg (‖ν a₁‖ - ‖ν a₁'‖)]
      exact mul_le_mul ham (hsqrt_le _) (Real.sqrt_nonneg _) (by positivity)
    · exact le_rfl
  have hsplit :
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        (if a₁' ≠ a₁ then
          ((‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2) * (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ)
        else 0) =
      ∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2 *
        ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁), (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) := by
    have hadd :
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          (if a₁' ≠ a₁ then
            ((‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2) * (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ)
          else 0) =
        (∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if a₁' ≠ a₁ then (‖ν a₁‖ ^ 2 / 2) * (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) else 0) +
        (∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if a₁' ≠ a₁ then (‖ν a₁'‖ ^ 2 / 2) * (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
      split_ifs <;> ring
    rw [hadd]
    have hsym :
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          (if a₁' ≠ a₁ then (‖ν a₁'‖ ^ 2 / 2) * (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) else 0) =
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          (if a₁' ≠ a₁ then (‖ν a₁‖ ^ 2 / 2) * (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
      have hne_iff : (a₁ ≠ a₁') ↔ (a₁' ≠ a₁) := ne_comm
      have habs : ((a₁' : ℤ) - (a₁ : ℤ)).natAbs = ((a₁ : ℤ) - (a₁' : ℤ)).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      by_cases h : a₁' ≠ a₁
      · rw [ite_eq_left h.symm, ite_eq_left h, habs]
      · rw [ite_eq_right (fun hn => h hn.symm), ite_eq_right h]
    rw [hsym, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a₁' _ => ?_
    split_ifs <;> ring
  have hinner : ∀ a₁ ∈ dyadic A,
      ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁), (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) ≤
        2 * ((Nat.divisors γ).card : ℝ) * A := by
    intro a₁ ha₁
    set f : ℕ → ℤ := fun a₁' => (a₁ : ℤ) - (a₁' : ℤ)
    have hsub : ((dyadic A).filter (· ≠ a₁)).image f ⊆
        (Finset.Icc (-(⌊A⌋₊ : ℤ)) (⌊A⌋₊ : ℤ)).filter (· ≠ 0) := by
      intro z hz
      obtain ⟨a₁', ha₁', rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha₁'_dy, hne⟩ := Finset.mem_filter.mp ha₁'
      have h1 : 1 ≤ a₁ := dyadic_pos ha₁
      have h2 : a₁ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₁).2
      have h3 : 1 ≤ a₁' := dyadic_pos ha₁'_dy
      have h4 : a₁' ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₁'_dy).2
      dsimp only [f]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hinj : Set.InjOn f ((dyadic A).filter (· ≠ a₁)) := fun x _ y _ h => by
      dsimp only [f] at h; omega
    calc ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁), (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ)
        = ∑ z ∈ ((dyadic A).filter (· ≠ a₁)).image f, (Nat.gcd z.natAbs γ : ℝ) :=
            (Finset.sum_image (f := fun z : ℤ => (Nat.gcd z.natAbs γ : ℝ)) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ z ∈ (Finset.Icc (-(⌊A⌋₊ : ℤ)) (⌊A⌋₊ : ℤ)).filter (· ≠ 0), (Nat.gcd z.natAbs γ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ 2 * ((Nat.divisors γ).card : ℝ) * (⌊A⌋₊ : ℝ) := sum_gcd_signed_le γ hγ ⌊A⌋₊
      _ ≤ 2 * ((Nat.divisors γ).card : ℝ) * A :=
            mul_le_mul_of_nonneg_left (Nat.floor_le hA) (by positivity)
  calc _ ≤ ∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2 *
            ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁), (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) :=
          h1.trans (le_of_eq hsplit)
    _ ≤ ∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2 * (2 * ((Nat.divisors γ).card : ℝ) * A) :=
          Finset.sum_le_sum fun a₁ ha₁ => mul_le_mul_of_nonneg_left (hinner a₁ ha₁) (sq_nonneg _)
    _ = (∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2) * (2 * ((Nat.divisors γ).card : ℝ) * A) :=
          (Finset.sum_mul _ _ _).symm
    _ = 2 * (l2Norm (dyadic A) ν) ^ 2 * ((Nat.divisors γ).card : ℝ) * A := by
          rw [← l2Norm_sq]; ring

private lemma divisor_log_factor_bound {ε C_d : ℝ} (hε : 0 < ε) (hC_d : 0 < C_d)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 8))
    {c₀ δ γ₁ γ : ℕ} {Z : ℝ}
    (hc₀ : 1 ≤ c₀) (hδ : 1 ≤ δ) (hγ₁ : 1 ≤ γ₁) (hγ : 1 ≤ γ)
    (hZ : 1 ≤ Z)
    (hc₀_le : (c₀ : ℝ) ≤ Z ^ 2) (hδ_le : (δ : ℝ) ≤ Z ^ 2)
    (hγ₁_le : (γ₁ : ℝ) ≤ Z) (hγ_le : (γ : ℝ) ≤ Z) :
    ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
      ((Nat.divisors γ₁).card : ℝ) * ((Nat.divisors γ).card : ℝ) *
      (Real.log (γ₁ : ℝ) + 1) ≤
    C_d ^ 4 * (1 + 4 / ε) * Z ^ ε := by
  have hZ_pos : 0 < Z := by linarith only [hZ]
  have hZsq : (Z ^ 2) ^ (ε / 8) = Z ^ (ε / 4) := by
    rw [← Real.rpow_natCast Z 2, ← Real.rpow_mul hZ_pos.le]
    congr 1; ring
  have h1 : ((Nat.divisors c₀).card : ℝ) ≤ C_d * Z ^ (ε / 4) := by
    calc ((Nat.divisors c₀).card : ℝ)
        ≤ C_d * (c₀ : ℝ) ^ (ε / 8) := hdiv c₀ hc₀
      _ ≤ C_d * (Z ^ 2) ^ (ε / 8) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hc₀_le (by linarith only [hε])) hC_d.le
      _ = C_d * Z ^ (ε / 4) := by rw [hZsq]
  have h2 : ((Nat.divisors δ).card : ℝ) ≤ C_d * Z ^ (ε / 4) := by
    calc ((Nat.divisors δ).card : ℝ)
        ≤ C_d * (δ : ℝ) ^ (ε / 8) := hdiv δ hδ
      _ ≤ C_d * (Z ^ 2) ^ (ε / 8) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hδ_le (by linarith only [hε])) hC_d.le
      _ = C_d * Z ^ (ε / 4) := by rw [hZsq]
  have h3 : ((Nat.divisors γ₁).card : ℝ) ≤ C_d * Z ^ (ε / 8) := by
    calc ((Nat.divisors γ₁).card : ℝ)
        ≤ C_d * (γ₁ : ℝ) ^ (ε / 8) := hdiv γ₁ hγ₁
      _ ≤ C_d * Z ^ (ε / 8) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hγ₁_le (by linarith only [hε])) hC_d.le
  have h4 : ((Nat.divisors γ).card : ℝ) ≤ C_d * Z ^ (ε / 8) := by
    calc ((Nat.divisors γ).card : ℝ)
        ≤ C_d * (γ : ℝ) ^ (ε / 8) := hdiv γ hγ
      _ ≤ C_d * Z ^ (ε / 8) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hγ_le (by linarith only [hε])) hC_d.le
  have h5 : Real.log (γ₁ : ℝ) + 1 ≤ (1 + 4 / ε) * Z ^ (ε / 4) := by
    have hlog := log_add_one_le_rpow (ε' := ε / 4) (by linarith only [hε])
      (by exact_mod_cast hγ₁ : (1 : ℝ) ≤ (γ₁ : ℝ))
    have hinv : 1 + 1 / (ε / 4) = 1 + 4 / ε := by ring
    rw [hinv] at hlog
    calc Real.log (γ₁ : ℝ) + 1
        ≤ (1 + 4 / ε) * (γ₁ : ℝ) ^ (ε / 4) := hlog
      _ ≤ (1 + 4 / ε) * Z ^ (ε / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hγ₁_le (by linarith only [hε])) (by positivity)
  have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hγ₁ : (1 : ℝ) ≤ (γ₁ : ℝ))
    linarith only [this]
  have hprod12 : ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) ≤
      (C_d * Z ^ (ε / 4)) * (C_d * Z ^ (ε / 4)) :=
    mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have hprod123 : ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
      ((Nat.divisors γ₁).card : ℝ) ≤
      ((C_d * Z ^ (ε / 4)) * (C_d * Z ^ (ε / 4))) * (C_d * Z ^ (ε / 8)) :=
    mul_le_mul hprod12 h3 (Nat.cast_nonneg _) (by positivity)
  have hprod1234 : ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
      ((Nat.divisors γ₁).card : ℝ) * ((Nat.divisors γ).card : ℝ) ≤
      (((C_d * Z ^ (ε / 4)) * (C_d * Z ^ (ε / 4))) * (C_d * Z ^ (ε / 8))) * (C_d * Z ^ (ε / 8)) :=
    mul_le_mul hprod123 h4 (Nat.cast_nonneg _) (by positivity)
  have hprod_all := mul_le_mul hprod1234 h5 hlog_nn (by positivity)
  have hexp : Z ^ (ε / 4) * Z ^ (ε / 4) * Z ^ (ε / 8) * Z ^ (ε / 8) * Z ^ (ε / 4) = Z ^ ε := by
    rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
    congr 1; ring
  calc _ ≤ (((C_d * Z ^ (ε / 4)) * (C_d * Z ^ (ε / 4))) * (C_d * Z ^ (ε / 8))) *
            (C_d * Z ^ (ε / 8)) * ((1 + 4 / ε) * Z ^ (ε / 4)) := hprod_all
    _ = C_d ^ 4 * (1 + 4 / ε) * (Z ^ (ε / 4) * Z ^ (ε / 4) * Z ^ (ε / 8) * Z ^ (ε / 8) * Z ^ (ε / 4)) := by
          ring
    _ = C_d ^ 4 * (1 + 4 / ε) * Z ^ ε := by rw [hexp]

theorem sumVStar_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ)
        (p₁ p₂ q₁ q₂ : ℕ),
        1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
        IsAmpSet L Lset →
        Nat.Coprime b ϑ.natAbs →
        Nat.Coprime η b →
        (∀ ℓ ∈ Lset, Nat.Coprime η ℓ) →
        (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ →
        ‖sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
          C * ((2 * (b : ℝ) * (L : ℝ) * N * M * A) ^ ε) *
            (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
            (l2Norm (dyadic A) ν) ^ 2 *
            (Real.sqrt (b : ℝ) * (L : ℝ) ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * (L : ℝ) * N / M) * A ^ 2) /
              ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
  obtain ⟨C_d, hC_d, hdiv⟩ := divisor_bound (ε / 8) (by linarith only [hε])
  refine ⟨16384 * C_d ^ 4 * (1 + 4 / ε), by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂
    hb hη hM hN hA_ge1 hϑ hlam hAmp hcop_bϑ hcop_ηb hcop_ηL hpq
  have hpos := quadSet_pos hAmp hpq
  have hp1_pos : 1 ≤ p₁ := hpos.1
  have hp2_pos : 1 ≤ p₂ := hpos.2.1
  have hq1_pos : 1 ≤ q₁ := hpos.2.2.1
  have hq2_pos : 1 ≤ q₂ := hpos.2.2.2
  have hL_pos : 1 ≤ L := hAmp.1
  set Z : ℝ := 2 * (b : ℝ) * (L : ℝ) * N * M * A
  have hZ_ge1 : 1 ≤ Z := by
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    have h1 : (1 : ℝ) ≤ (b : ℝ) * (L : ℝ) := one_le_mul_of_one_le_of_one_le hbR hLR
    have h2 : (1 : ℝ) ≤ (b : ℝ) * (L : ℝ) * N := one_le_mul_of_one_le_of_one_le h1 hN
    have h3 : (1 : ℝ) ≤ (b : ℝ) * (L : ℝ) * N * M := one_le_mul_of_one_le_of_one_le h2 hM
    have h4 : (1 : ℝ) ≤ (b : ℝ) * (L : ℝ) * N * M * A := one_le_mul_of_one_le_of_one_le h3 hA_ge1
    dsimp only [Z]; linarith only [h4]
  set D : ℕ := dMax L M N / (q₁ * p₂)
  by_cases hD0 : D = 0
  · have hrange0 : dRange D = ∅ := by
      rw [hD0]; unfold dRange; ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
        Nat.cast_zero, neg_zero]
      omega
    have hzero : sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ = 0 := by
      rw [sumVStar_eq_reindexed]
      have houter0 : ∀ n₁', outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' = ∅ := by
        intro n₁'; unfold outerUSet
        change ((Lset.filter (fun ℓ₁ => p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁) ×ˢ
          Lset.filter (fun ℓ₂ => p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂) ×ˢ dRange D).filter _) = ∅
        rw [hrange0]; simp
      simp [houter0]
    rw [hzero, norm_zero]
    positivity
  · have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hMLN : M ≤ 3 * (L : ℝ) * N := by
      have h1 : q₁ * p₂ ≤ dMax L M N := by
        have hmul : q₁ * p₂ * D ≤ dMax L M N := Nat.mul_div_le (dMax L M N) (q₁ * p₂)
        have hle : q₁ * p₂ ≤ q₁ * p₂ * D := Nat.le_mul_of_pos_right _ hD_pos
        omega
      have h2 : 1 ≤ dMax L M N := (Nat.mul_pos hq1_pos hp2_pos).trans_le h1
      have h3 : (1 : ℝ) ≤ (dMax L M N : ℝ) := by exact_mod_cast h2
      have h4 : (dMax L M N : ℝ) ≤ 3 * (L : ℝ) * N / M := Nat.floor_le (by positivity)
      have h5 : 1 ≤ 3 * (L : ℝ) * N / M := h3.trans h4
      have hM_pos : 0 < M := by linarith only [hM]
      have h6 := (le_div_iff₀ hM_pos).mp h5
      linarith only [h6]
    set B_unif : ℝ :=
      512 * C_d ^ 4 * (1 + 4 / ε) * (Z ^ ε) *
        (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
        (l2Norm (dyadic A) ν) ^ 2 * A * ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N))
    have hB_nn : 0 ≤ B_unif := by positivity
    have hinner_u : ∀ n₁' ∈ n1Set b N ϑ p₁ p₂,
        ∀ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁',
        ‖∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
          ν a₁ * starRingEnd ℂ (ν a₁') *
            ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' u.1 u.2.1 u.2.2,
              vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' p.1 u.1 u.2.1 u.2.2)‖ ≤
        B_unif := by
      intro n₁' hn₁ u hu
      rcases u with ⟨ℓ₁, ℓ₂, d⟩
      set γ := b * (p₁ * p₂ * n₁')
      set δ := ℓ₁ * ℓ₂
      set c₀ := (b * q₁ * ℓ₂) / gcdInfty d.natAbs (b * q₁ * ℓ₂)
      set k := η * ((ℓ₂ / p₂) * q₂)
      set γ₁ := γ / gcdInfty k γ
      have hu_mem := Finset.mem_filter.mp hu
      obtain ⟨hℓ1_mem, hℓ2_d⟩ := Finset.mem_product.mp hu_mem.1
      obtain ⟨hℓ2_mem, _⟩ := Finset.mem_product.mp hℓ2_d
      obtain ⟨hℓ1_L, _, hq1_dvd⟩ := Finset.mem_filter.mp hℓ1_mem
      obtain ⟨hℓ2_L, _, _⟩ := Finset.mem_filter.mp hℓ2_mem
      have hn₁_dy : n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)) := (Finset.mem_filter.mp hn₁).1
      have hn₁_pos : 1 ≤ n₁' := dyadic_pos hn₁_dy
      have hℓ1_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ1_L
      have hℓ2_pos : 1 ≤ ℓ₂ := isAmpSet_pos hAmp hℓ2_L
      have hγ_pos : 1 ≤ γ := Nat.mul_pos hb (Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hn₁_pos)
      have hδ_pos : 1 ≤ δ := Nat.mul_pos hℓ1_pos hℓ2_pos
      have hbql_pos : 1 ≤ b * q₁ * ℓ₂ := Nat.mul_pos (Nat.mul_pos hb hq1_pos) hℓ2_pos
      have hc₀_pos : 1 ≤ c₀ := Nat.div_pos (Nat.le_of_dvd hbql_pos (gcdInfty_dvd _ _)) (gcdInfty_pos hbql_pos)
      have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd hγ_pos (gcdInfty_dvd k γ)) (gcdInfty_pos hγ_pos)
      have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hγ₁_pos : (1 : ℝ) ≤ (γ₁ : ℝ)); linarith only [this]
      have hγ_le_Z : (γ : ℝ) ≤ Z := by
        have hp1p2_pos : (0 : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp1_pos hp2_pos
        have hle := dyadic_le (div_nonneg (by linarith only [hN]) hp1p2_pos.le) hn₁_dy
        have h1 : ((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ) ≤ N := by
          have h2 := mul_le_mul_of_nonneg_left hle hp1p2_pos.le
          have h3 : ((p₁ * p₂ : ℕ) : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ)) = N := by
            field_simp [hp1p2_pos.ne']
          linarith only [h2, h3]
        have hγ_le_bN : (γ : ℝ) ≤ (b : ℝ) * N := by
          have h4 : (γ : ℝ) = (b : ℝ) * (((p₁ * p₂ : ℕ) : ℝ) * (n₁' : ℝ)) := by
            dsimp only [γ]; push_cast; ring
          rw [h4]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        have h2LMA : (1 : ℝ) ≤ 2 * (L : ℝ) * M * A := by
          have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
          have h1' := one_le_mul_of_one_le_of_one_le hLR hM
          have h2' := one_le_mul_of_one_le_of_one_le h1' hA_ge1
          linarith only [h2']
        have hZeq : Z = ((b : ℝ) * N) * (2 * (L : ℝ) * M * A) := by dsimp only [Z]; ring
        rw [hZeq]
        have hbN_nn : 0 ≤ (b : ℝ) * N := by positivity
        nlinarith only [hγ_le_bN, h2LMA, hbN_nn]
      have hγ₁_le_Z : (γ₁ : ℝ) ≤ Z :=
        (by exact_mod_cast Nat.div_le_self γ (gcdInfty k γ) : (γ₁ : ℝ) ≤ (γ : ℝ)).trans hγ_le_Z
      have h2bL_le_Z : 2 * (b : ℝ) * (L : ℝ) ≤ Z := by
        have hNMA : 1 ≤ N * M * A :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hM) hA_ge1
        have hZeq : Z = (2 * (b : ℝ) * (L : ℝ)) * (N * M * A) := by dsimp only [Z]; ring
        rw [hZeq]
        have hnn : 0 ≤ 2 * (b : ℝ) * (L : ℝ) := by positivity
        nlinarith only [hNMA, hnn]
      have hδ_le_Z2 : (δ : ℝ) ≤ Z ^ 2 := by
        have h1 : ℓ₁ ≤ 2 * L := (hAmp.2 ℓ₁ hℓ1_L).2.1
        have h2 : ℓ₂ ≤ 2 * L := (hAmp.2 ℓ₂ hℓ2_L).2.1
        have h3 : (δ : ℝ) ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) := by
          have : δ ≤ (2 * L) * (2 * L) := Nat.mul_le_mul h1 h2
          exact_mod_cast this
        have h4 : 2 * (L : ℝ) ≤ 2 * (b : ℝ) * (L : ℝ) := by
          have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          nlinarith only [hbR, (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]
        have h5 : 2 * (L : ℝ) ≤ Z := h4.trans h2bL_le_Z
        nlinarith only [h3, h5, (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]
      have hc₀_le_Z2 : (c₀ : ℝ) ≤ Z ^ 2 := by
        have h1 : c₀ ≤ b * q₁ * ℓ₂ := Nat.div_le_self _ _
        have hq1_le : q₁ ≤ 2 * L := (Nat.le_of_dvd hℓ1_pos hq1_dvd).trans (hAmp.2 ℓ₁ hℓ1_L).2.1
        have hℓ2_le : ℓ₂ ≤ 2 * L := (hAmp.2 ℓ₂ hℓ2_L).2.1
        have h2 : c₀ ≤ b * (2 * L) * (2 * L) :=
          h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left b hq1_le) hℓ2_le)
        have h3 : (c₀ : ℝ) ≤ (b : ℝ) * (2 * (L : ℝ)) * (2 * (L : ℝ)) := by exact_mod_cast h2
        have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have h4 : (b : ℝ) * (2 * (L : ℝ)) * (2 * (L : ℝ)) ≤ (2 * (b : ℝ) * (L : ℝ)) ^ 2 := by
          have hL2 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
          have hb_le : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith only [hbR]
          nlinarith only [hb_le, hL2]
        have h5 : (2 * (b : ℝ) * (L : ℝ)) ^ 2 ≤ Z ^ 2 := by
          have hnn : 0 ≤ 2 * (b : ℝ) * (L : ℝ) := by positivity
          nlinarith only [h2bL_le_Z, hnn]
        linarith only [h3, h4, h5]
      have htri :
          ‖∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
            ν a₁ * starRingEnd ℂ (ν a₁') *
              ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d,
                vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' p.1 ℓ₁ ℓ₂ d)‖ ≤
          (256 * (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
            ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
            ((Nat.divisors γ₁).card : ℝ) * (Real.log (γ₁ : ℝ) + 1) *
            ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N))) *
          ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
            ‖ν a₁‖ * ‖ν a₁'‖ * Real.sqrt (Nat.gcd ((a₁ : ℤ) - (a₁' : ℤ)).natAbs γ : ℝ) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ ha₁ => ?_)
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁' ha₁' => ?_)
        have ha₁'_dy : a₁' ∈ dyadic A := (Finset.mem_filter.mp ha₁').1
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have him := inner_m_sum_bound hb hη hM hN hA_ge1 hMLN hlam hAmp hcop_bϑ hcop_ηb
          hcop_ηL hpq hn₁ hu ha₁ ha₁'_dy
        dsimp only at him
        have hmul := mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ ‖ν a₁‖ * ‖ν a₁'‖)
        calc _ ≤ _ := hmul
          _ = _ := by ring
      have ha_sum := sum_a1_a1'_sqrt_gcd_le A (by linarith only [hA_ge1]) γ hγ_pos ν
      have hdl := divisor_log_factor_bound hε hC_d hdiv hc₀_pos hδ_pos hγ₁_pos hγ_pos hZ_ge1
        hc₀_le_Z2 hδ_le_Z2 hγ₁_le_Z hγ_le_Z
      calc _ ≤ (256 * (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
                ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
                ((Nat.divisors γ₁).card : ℝ) * (Real.log (γ₁ : ℝ) + 1) *
                ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N))) *
              (2 * (l2Norm (dyadic A) ν) ^ 2 * ((Nat.divisors γ).card : ℝ) * A) :=
            htri.trans (mul_le_mul_of_nonneg_left ha_sum (by positivity))
        _ = (512 * (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
              (l2Norm (dyadic A) ν) ^ 2 * A * ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N))) *
            (((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
              ((Nat.divisors γ₁).card : ℝ) * ((Nat.divisors γ).card : ℝ) *
              (Real.log (γ₁ : ℝ) + 1)) := by ring
        _ ≤ (512 * (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
              (l2Norm (dyadic A) ν) ^ 2 * A * ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N))) *
            (C_d ^ 4 * (1 + 4 / ε) * Z ^ ε) :=
            mul_le_mul_of_nonneg_left hdl (by positivity)
        _ = B_unif := by dsimp only [B_unif]; ring
    -- Cardinality bounds for outer sums
    have hq_mem := Finset.mem_filter.mp hpq
    obtain ⟨hp1_u, hp2_q⟩ := Finset.mem_product.mp hq_mem.1
    obtain ⟨hp2_u, hq1_q2⟩ := Finset.mem_product.mp hp2_q
    obtain ⟨hq1_u, hq2_u⟩ := Finset.mem_product.mp hq1_q2
    obtain ⟨_, _, hpq1, hpq2⟩ := hq_mem.2
    have hcard_L1 : ((Lset.filter (fun ℓ₁ => p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁)).card : ℝ) ≤
        4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ) :=
      card_Lset_dvd_le_vstar hAmp hp1_u hq1_u hpq1
    have hcard_L2 : ((Lset.filter (fun ℓ₂ => p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂)).card : ℝ) ≤
        4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ) :=
      card_Lset_dvd_le_vstar hAmp hp2_u hq2_u hpq2
    have hcard_D : ((dRange D).card : ℝ) ≤ 2 * (3 * (L : ℝ) * N / M) / ((q₁ : ℝ) * (p₂ : ℝ)) := by
      have h1 := card_dRange_le D
      have hqp_posR : (0 : ℝ) < (q₁ : ℝ) * (p₂ : ℝ) := by positivity
      have h2 : (D : ℝ) ≤ (3 * (L : ℝ) * N / M) / ((q₁ : ℝ) * (p₂ : ℝ)) := by
        rw [le_div_iff₀ hqp_posR]
        have hnat : (D : ℝ) * ((q₁ : ℝ) * (p₂ : ℝ)) ≤ (dMax L M N : ℝ) := by
          have : D * (q₁ * p₂) ≤ dMax L M N := by
            rw [mul_comm]; exact Nat.mul_div_le (dMax L M N) (q₁ * p₂)
          exact_mod_cast this
        exact hnat.trans (Nat.floor_le (by positivity))
      have h3 : 2 * ((3 * (L : ℝ) * N / M) / ((q₁ : ℝ) * (p₂ : ℝ))) =
          2 * (3 * (L : ℝ) * N / M) / ((q₁ : ℝ) * (p₂ : ℝ)) := by ring
      linarith only [h1, h2, h3]
    have hcard_outer : ∀ n₁' : ℕ, ((outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁').card : ℝ) ≤
        32 * (L : ℝ) ^ 2 * (3 * (L : ℝ) * N / M) /
          ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
      intro n₁'
      have hsub_card : (outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁').card ≤
          (Lset.filter (fun ℓ₁ => p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁)).card *
          ((Lset.filter (fun ℓ₂ => p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂)).card * (dRange D).card) := by
        calc (outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁').card
            ≤ (Lset.filter (fun ℓ₁ => p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁) ×ˢ
               Lset.filter (fun ℓ₂ => p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂) ×ˢ dRange D).card :=
              Finset.card_filter_le _ _
          _ = _ := by rw [Finset.card_product, Finset.card_product]
      have hsub_cardR : ((outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁').card : ℝ) ≤
          ((Lset.filter (fun ℓ₁ => p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁)).card : ℝ) *
          (((Lset.filter (fun ℓ₂ => p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂)).card : ℝ) * ((dRange D).card : ℝ)) := by
        exact_mod_cast hsub_card
      have hmul23 : ((Lset.filter (fun ℓ₂ => p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂)).card : ℝ) * ((dRange D).card : ℝ) ≤
          (4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ)) * (2 * (3 * (L : ℝ) * N / M) / ((q₁ : ℝ) * (p₂ : ℝ))) :=
        mul_le_mul hcard_L2 hcard_D (Nat.cast_nonneg _) (by positivity)
      have hmul123 := mul_le_mul hcard_L1 hmul23 (by positivity) (by positivity)
      calc _ ≤ (4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ)) *
              ((4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ)) * (2 * (3 * (L : ℝ) * N / M) / ((q₁ : ℝ) * (p₂ : ℝ)))) :=
            hsub_cardR.trans hmul123
        _ = 32 * (L : ℝ) ^ 2 * (3 * (L : ℝ) * N / M) /
              ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by ring
    have hcard_n1 : ((n1Set b N ϑ p₁ p₂).card : ℝ) ≤ N / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      have hsub : (n1Set b N ϑ p₁ p₂).card ≤ (dyadic (N / ((p₁ * p₂ : ℕ) : ℝ))).card :=
        Finset.card_filter_le _ _
      have hR : ((n1Set b N ϑ p₁ p₂).card : ℝ) ≤ ((dyadic (N / ((p₁ * p₂ : ℕ) : ℝ))).card : ℝ) := by
        exact_mod_cast hsub
      have hdy := dyadic_card_le (by positivity : 0 ≤ N / ((p₁ * p₂ : ℕ) : ℝ))
      have hcast : N / ((p₁ * p₂ : ℕ) : ℝ) = N / ((p₁ : ℝ) * (p₂ : ℝ)) := by push_cast; rfl
      exact hR.trans (hcast ▸ hdy)
    have hcard_A : ((dyadic A).card : ℝ) ≤ A := dyadic_card_le (by linarith only [hA_ge1])
    set U_card : ℝ := 32 * (L : ℝ) ^ 2 * (3 * (L : ℝ) * N / M) /
      ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))
    have hU_nn : 0 ≤ U_card := by positivity
    rw [sumVStar_eq_reindexed, norm_mul, Complex.norm_natCast]
    have hsum_le :
        ‖∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
          ∑ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁',
          ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
            ν a₁ * starRingEnd ℂ (ν a₁') *
              ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' u.1 u.2.1 u.2.2,
                vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' p.1 u.1 u.2.1 u.2.2)‖ ≤
        (N / ((p₁ : ℝ) * (p₂ : ℝ))) * (U_card * B_unif) := by
      calc _ ≤ ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
                ‖∑ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁',
                  ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
                    ν a₁ * starRingEnd ℂ (ν a₁') *
                      ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' u.1 u.2.1 u.2.2,
                        vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' p.1 u.1 u.2.1 u.2.2)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
              ∑ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁', B_unif := by
              refine Finset.sum_le_sum fun n₁' hn₁ => (norm_sum_le _ _).trans ?_
              exact Finset.sum_le_sum fun u hu => hinner_u n₁' hn₁ u hu
        _ = ∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ((outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁').card : ℝ) * B_unif := by
              refine Finset.sum_congr rfl fun n₁' _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _n₁' ∈ n1Set b N ϑ p₁ p₂, U_card * B_unif :=
              Finset.sum_le_sum fun n₁' _ => mul_le_mul_of_nonneg_right (hcard_outer n₁') hB_nn
        _ = ((n1Set b N ϑ p₁ p₂).card : ℝ) * (U_card * B_unif) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N / ((p₁ : ℝ) * (p₂ : ℝ))) * (U_card * B_unif) :=
              mul_le_mul_of_nonneg_right hcard_n1 (mul_nonneg hU_nn hB_nn)
    have htotal :
        ((dyadic A).card : ℝ) *
          ‖∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
            ∑ u ∈ outerUSet b L M N Lset ϑ p₁ p₂ q₁ q₂ n₁',
            ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ (dyadic A).filter (· ≠ a₁),
              ν a₁ * starRingEnd ℂ (ν a₁') *
                ∑ p ∈ innerPairSet b η M N p₁ p₂ q₁ q₂ n₁' u.1 u.2.1 u.2.2,
                  vstarPhase b p₁ p₂ n₁' a₁ a₁' ϑ lam (mNat p₁ p₂ q₁ q₂ n₁' p.1 u.1 u.2.1 u.2.2)‖ ≤
        A * ((N / ((p₁ : ℝ) * (p₂ : ℝ))) * (U_card * B_unif)) :=
      mul_le_mul hcard_A hsum_le (norm_nonneg _) (by linarith only [hA_ge1])
    have hp1_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_pos
    have hp2_ne : (p₂ : ℝ) ≠ 0 := by positivity
    have hN32 : N * Real.sqrt ((b : ℝ) * N) = Real.sqrt (b : ℝ) * N ^ ((3 : ℝ) / 2) := by
      have hN_pos : 0 < N := by linarith only [hN]
      rw [Real.sqrt_mul (Nat.cast_nonneg b), Real.sqrt_eq_rpow N]
      calc N * (Real.sqrt (b : ℝ) * N ^ (1 / 2 : ℝ))
          = Real.sqrt (b : ℝ) * (N ^ (1 : ℝ) * N ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = Real.sqrt (b : ℝ) * N ^ (1 + 1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]
        _ = Real.sqrt (b : ℝ) * N ^ ((3 : ℝ) / 2) := by norm_num
    have hcancel_p : (N / ((p₁ : ℝ) * (p₂ : ℝ))) * ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N)) ≤
        Real.sqrt (b : ℝ) * N ^ ((3 : ℝ) / 2) := by
      have heq : (N / ((p₁ : ℝ) * (p₂ : ℝ))) * ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N)) =
          (Real.sqrt (b : ℝ) * N ^ ((3 : ℝ) / 2)) / (p₁ : ℝ) := by
        rw [← hN32]; field_simp [hp2_ne]
      rw [heq]
      exact div_le_self (by positivity) hp1_ge1
    have hrearr :
        A * ((N / ((p₁ : ℝ) * (p₂ : ℝ))) * (U_card * B_unif)) =
        (16384 * C_d ^ 4 * (1 + 4 / ε) * (Z ^ ε) *
          (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          ((L : ℝ) ^ 2 * (3 * (L : ℝ) * N / M) * A ^ 2) /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))) *
        ((N / ((p₁ : ℝ) * (p₂ : ℝ))) * ((p₂ : ℝ) * Real.sqrt ((b : ℝ) * N))) := by
      dsimp only [U_card, B_unif]; ring
    have hfinal :
        (16384 * C_d ^ 4 * (1 + 4 / ε) * (Z ^ ε) *
          (1 + ((ϑ.natAbs : ℝ) * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          ((L : ℝ) ^ 2 * (3 * (L : ℝ) * N / M) * A ^ 2) /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))) *
        (Real.sqrt (b : ℝ) * N ^ ((3 : ℝ) / 2)) =
        16384 * C_d ^ 4 * (1 + 4 / ε) * (Z ^ ε) *
          (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (Real.sqrt (b : ℝ) * (L : ℝ) ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * (L : ℝ) * N / M) * A ^ 2) /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
      ring
    calc _ ≤ A * ((N / ((p₁ : ℝ) * (p₂ : ℝ))) * (U_card * B_unif)) := htotal
      _ = _ := hrearr
      _ ≤ _ := mul_le_mul_of_nonneg_left hcancel_p (by positivity)
      _ = _ := hfinal

end BettinChandee
