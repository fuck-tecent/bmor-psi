import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs

open Finset BigOperators

namespace BettinChandee

private lemma ite_sum_zero {ι : Type*} (s : Finset ι) (P : Prop) [Decidable P] (f : ι → ℂ) :
    (if P then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if P then f x else 0 := by
  split_ifs <;> simp

private lemma log_add_one_le_rpow {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    Real.log x + 1 ≤ (1 / η + 1) * x ^ η := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos η)
  rw [Real.log_rpow hx_pos] at h1
  have hlog : Real.log x ≤ (1 / η) * x ^ η := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hη]
    linarith only [h1]
  have hge1 : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  linarith only [hlog, hge1]

private lemma gcd_mul_left_le {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Nat.gcd (a * b) c ≤ a * Nat.gcd b c := by
  have hdvd : Nat.gcd (a * b) c ∣ a * Nat.gcd b c := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left c a))
  exact Nat.le_of_dvd (Nat.mul_pos ha (Nat.gcd_pos_of_pos_right b hc)) hdvd

private lemma coprime_mul_eq_iff {b m ℓ₁ ℓ₂ n₁ n₂ : ℕ} (heq : ℓ₁ * n₁ = ℓ₂ * n₂) :
    Nat.Coprime m (b * ℓ₁ * n₁) ↔
      Nat.Coprime m b ∧ Nat.Coprime ℓ₁ m ∧ Nat.Coprime ℓ₂ m ∧
        Nat.Coprime n₁ m ∧ Nat.Coprime n₂ m := by
  have hassoc1 : b * ℓ₁ * n₁ = b * (ℓ₁ * n₁) := by ring
  rw [hassoc1, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨hmb, h1⟩
    have h2 : Nat.Coprime m (ℓ₂ * n₂) := heq ▸ h1
    rw [Nat.coprime_mul_iff_right] at h1 h2
    exact ⟨hmb, h1.1.symm, h2.1.symm, h1.2.symm, h2.2.symm⟩
  · rintro ⟨hmb, hℓ₁, _, hn₁, _⟩
    exact ⟨hmb, (Nat.coprime_mul_iff_right).mpr ⟨hℓ₁.symm, hn₁.symm⟩⟩

private lemma card_filter_mul_eq_le_one (S : Finset ℕ) (t c : ℕ) (hc : 1 ≤ c) :
    (S.filter (fun x => t = c * x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact Nat.eq_of_mul_eq_mul_left hc (hx'.symm.trans hy')

private lemma card_filter_mul_right_eq_le_one (S : Finset ℕ) (t c : ℕ) (hc : 1 ≤ c) :
    (S.filter (fun x => t = x * c)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact Nat.eq_of_mul_eq_mul_right hc (hx'.symm.trans hy')

private lemma invVal_div_sub_eq_int {m d c : ℕ} (hd : 1 ≤ d) (hc : 1 ≤ c)
    (hcop : Nat.Coprime m (d * c)) :
    ∃ z : ℤ, (invVal m d : ℝ) / (d : ℝ) -
      ((c : ℝ) * (invVal m (d * c) : ℝ)) / ((d * c : ℕ) : ℝ) = (z : ℝ) := by
  have hcop_d : Nat.Coprime m d := hcop.coprime_dvd_right (dvd_mul_right d c)
  have h1 : m * invVal m (d * c) ≡ 1 [MOD d] :=
    (invVal_mul_modEq (Nat.mul_pos hd hc) hcop).of_dvd (dvd_mul_right d c)
  have h2 : m * invVal m d ≡ 1 [MOD d] := invVal_mul_modEq hd hcop_d
  have hmod : invVal m (d * c) ≡ invVal m d [MOD d] :=
    Nat.ModEq.cancel_left_of_coprime hcop_d.symm (h1.trans h2.symm)
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hmod
  refine ⟨z, ?_⟩
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  have hzR : (invVal m d : ℝ) - (invVal m (d * c) : ℝ) = (d : ℝ) * (z : ℝ) := by
    exact_mod_cast hz
  push_cast
  field_simp [hd0, hc0]
  linarith only [hzR]

private lemma eC_phaseDiff_eq_kloosterman_mul_smooth
    {b m ℓ₁ ℓ₂ n₁ n₂ a₁ a₂ : ℕ} {ϑ : ℤ} {lam : ℝ}
    (hb : 1 ≤ b) (hm : 1 ≤ m) (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (heq : ℓ₁ * n₁ = ℓ₂ * n₂) (hcop : Nat.Coprime m (b * ℓ₁ * n₁)) :
    eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam) =
      eC (((ϑ * ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)) *
            (invVal m (b * ℓ₁ * n₁) : ℤ) : ℤ) : ℝ) / ((b * ℓ₁ * n₁ : ℕ) : ℝ)) *
      eC ((lam * (ϑ : ℝ) *
            ((a₁ : ℝ) / ((b * n₁ : ℕ) : ℝ) - (a₂ : ℝ) / ((b * n₂ : ℕ) : ℝ))) / (m : ℝ)) := by
  have hγ1 : b * ℓ₁ * n₁ = (b * n₁) * ℓ₁ := by ring
  have hγ2 : b * ℓ₁ * n₁ = (b * n₂) * ℓ₂ := by
    calc b * ℓ₁ * n₁ = b * (ℓ₁ * n₁) := by ring
      _ = b * (ℓ₂ * n₂) := by rw [heq]
      _ = (b * n₂) * ℓ₂ := by ring
  obtain ⟨z₁, hz₁⟩ := invVal_div_sub_eq_int (Nat.mul_pos hb hn₁) hℓ₁ (hγ1 ▸ hcop)
  obtain ⟨z₂, hz₂⟩ := invVal_div_sub_eq_int (Nat.mul_pos hb hn₂) hℓ₂ (hγ2 ▸ hcop)
  rw [← hγ1] at hz₁
  rw [← hγ2] at hz₂
  rw [← eC_add]
  apply eC_eq_of_int_sub (k := ϑ * (a₁ : ℤ) * z₁ - ϑ * (a₂ : ℤ) * z₂)
  unfold phaseDiff phaseBC
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hbn1 : ((b * n₁ : ℕ) : ℝ) ≠ 0 := by positivity
  have hbn2 : ((b * n₂ : ℕ) : ℝ) ≠ 0 := by positivity
  have hsmooth :
      lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b * n₁ : ℕ) : ℝ)) -
        lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b * n₂ : ℕ) : ℝ)) =
      (lam * (ϑ : ℝ) * ((a₁ : ℝ) / ((b * n₁ : ℕ) : ℝ) - (a₂ : ℝ) / ((b * n₂ : ℕ) : ℝ))) /
        (m : ℝ) := by
    field_simp [hm0, hbn1, hbn2]
  have hk1 := congrArg (fun t => (ϑ : ℝ) * (a₁ : ℝ) * t) hz₁
  have hk2 := congrArg (fun t => (ϑ : ℝ) * (a₂ : ℝ) * t) hz₂
  push_cast
  have hdiff :
      ((ϑ : ℝ) * (a₁ : ℝ) * (invVal m (b * n₁) : ℝ) / ((b : ℝ) * (n₁ : ℝ)) -
        (ϑ : ℝ) * (a₂ : ℝ) * (invVal m (b * n₂) : ℝ) / ((b : ℝ) * (n₂ : ℝ))) -
        (ϑ : ℝ) * ((a₁ : ℝ) * (ℓ₁ : ℝ) - (a₂ : ℝ) * (ℓ₂ : ℝ)) *
          (invVal m (b * ℓ₁ * n₁) : ℝ) / ((b : ℝ) * (ℓ₁ : ℝ) * (n₁ : ℝ)) =
      (ϑ : ℝ) * (a₁ : ℝ) *
        ((invVal m (b * n₁) : ℝ) / ((b * n₁ : ℕ) : ℝ) -
          (ℓ₁ : ℝ) * (invVal m (b * ℓ₁ * n₁) : ℝ) / ((b * ℓ₁ * n₁ : ℕ) : ℝ)) -
      (ϑ : ℝ) * (a₂ : ℝ) *
        ((invVal m (b * n₂) : ℝ) / ((b * n₂ : ℕ) : ℝ) -
          (ℓ₂ : ℝ) * (invVal m (b * ℓ₁ * n₁) : ℝ) / ((b * ℓ₁ * n₁ : ℕ) : ℝ)) := by
    push_cast; ring
  have hsmooth' :
      lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b : ℝ) * (n₁ : ℝ))) -
        lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b : ℝ) * (n₂ : ℝ))) =
      lam * (ϑ : ℝ) * ((a₁ : ℝ) / ((b : ℝ) * (n₁ : ℝ)) - (a₂ : ℝ) / ((b : ℝ) * (n₂ : ℝ))) /
        (m : ℝ) := by
    simpa [Nat.cast_mul] using hsmooth
  linarith only [hk1, hk2, hdiff, hsmooth']

private noncomputable def mPhaseSum (b : ℕ) (M : ℝ) (ℓ₁ n₁ n₂ a₁ a₂ : ℕ) (ϑ : ℤ) (lam : ℝ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * ℓ₁ * n₁)),
    eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

private lemma norm_mPhaseSum_symm {b ℓ₁ ℓ₂ n₁ n₂ a₁ a₂ : ℕ} {M : ℝ} {ϑ : ℤ} {lam : ℝ}
    (heq : ℓ₁ * n₁ = ℓ₂ * n₂) :
    ‖mPhaseSum b M ℓ₂ n₂ n₁ a₂ a₁ ϑ lam‖ = ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖ := by
  have hconj : mPhaseSum b M ℓ₂ n₂ n₁ a₂ a₁ ϑ lam =
      starRingEnd ℂ (mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam) := by
    unfold mPhaseSum
    have hmod : b * ℓ₂ * n₂ = b * ℓ₁ * n₁ := by
      calc b * ℓ₂ * n₂ = b * (ℓ₂ * n₂) := by ring
        _ = b * (ℓ₁ * n₁) := by rw [heq]
        _ = b * ℓ₁ * n₁ := by ring
    rw [hmod, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [star_eC]
    congr 1
    unfold phaseDiff
    ring
  rw [hconj, Complex.norm_conj]

private lemma norm_mPhaseSum_trivial {b ℓ₁ n₁ n₂ a₁ a₂ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ϑ : ℤ} {lam : ℝ} :
    ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖ ≤ M := by
  unfold mPhaseSum
  calc
    ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * ℓ₁ * n₁)),
        eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)‖
      ≤ ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * ℓ₁ * n₁)),
          ‖eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)‖ := norm_sum_le _ _
    _ = (((dyadic M).filter (fun m => Nat.Coprime m (b * ℓ₁ * n₁))).card : ℝ) := by
        simp [norm_eC]
    _ ≤ ((dyadic M).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    _ ≤ M := dyadic_card_le hM

private lemma total_variation_div_nat {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) (C : ℝ) :
    ∑ m ∈ Finset.Ico L R, |C / (m : ℝ) - C / ((m + 1 : ℕ) : ℝ)| ≤ |C| / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (hL.trans hLR)
  by_cases hC : 0 ≤ C
  · have hanti : ∀ n ∈ Finset.Ico L R, C / ((n + 1 : ℕ) : ℝ) ≤ C / (n : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := hL.trans (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact div_le_div_of_nonneg_left hC hn_pos hle
    rw [total_variation_antitone_le hLR (fun m => C / (m : ℝ)) hanti, abs_of_nonneg hC]
    have hnn : 0 ≤ C / (R : ℝ) := div_nonneg hC hR_pos.le
    linarith only [hnn]
  · push Not at hC
    have hmono : ∀ n ∈ Finset.Ico L R, C / (n : ℝ) ≤ C / ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := hL.trans (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have h1 : (-C) / ((n + 1 : ℕ) : ℝ) ≤ (-C) / (n : ℝ) :=
        div_le_div_of_nonneg_left (by linarith only [hC]) hn_pos hle
      simp only [neg_div] at h1
      linarith only [h1]
    rw [total_variation_monotone_le hLR (fun m => C / (m : ℝ)) hmono, abs_of_neg hC]
    have hnp : C / (R : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hC.le hR_pos.le
    rw [neg_div]
    linarith only [hnp]

private lemma norm_mPhaseSum_kloosterman
    {b ℓ₁ ℓ₂ n₁ n₂ a₁ a₂ : ℕ} {M N A : ℝ} {ϑ : ℤ} {lam : ℝ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂)
    (hn₁ : n₁ ∈ dyadic N) (hn₂ : n₂ ∈ dyadic N)
    (ha₁ : a₁ ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A)
    (heq : ℓ₁ * n₁ = ℓ₂ * n₂)
    (hcop_bϑ : Nat.Coprime b ϑ.natAbs)
    (hcop_ℓ₁ϑ : Nat.Coprime ℓ₁ ϑ.natAbs)
    (hcop_n₁ϑ : Nat.Coprime n₁ ϑ.natAbs) :
    ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖ ≤
      32 * (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
        (((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
          (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ)) +
         3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
          (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ)) := by
  set γ : ℕ := b * ℓ₁ * n₁
  have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁
  have hn₂_pos : 1 ≤ n₂ := dyadic_pos hn₂
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hb hℓ₁) hn₁_pos
  set Lm : ℕ := ⌊M / 2⌋₊ + 1
  set Rm : ℕ := ⌊M⌋₊
  have hLm_pos : 1 ≤ Lm := by omega
  have hLm_le_Rm : Lm ≤ Rm := by
    have hfl : ⌊M / 2⌋₊ * 2 ≤ ⌊M⌋₊ := by
      have h1 : ((⌊M / 2⌋₊ * 2 : ℕ) : ℝ) ≤ M := by
        push_cast
        have := Nat.floor_le (by positivity : (0 : ℝ) ≤ M / 2)
        linarith only [this]
      exact (Nat.le_floor_iff (by linarith only [hM])).mpr h1
    have hRm1 : 1 ≤ ⌊M⌋₊ := (Nat.le_floor_iff (by linarith only [hM])).mpr (by exact_mod_cast hM)
    omega
  set Cφ : ℝ := lam * (ϑ : ℝ) * ((a₁ : ℝ) / ((b * n₁ : ℕ) : ℝ) - (a₂ : ℝ) / ((b * n₂ : ℕ) : ℝ))
  set φ : ℕ → ℝ := fun m => Cφ / (m : ℝ)
  set V : ℝ := 4 * ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)
  have hV_nn : 0 ≤ V := by positivity
  have hvar : ∑ m ∈ Finset.Ico Lm Rm, |φ m - φ (m + 1)| ≤ V := by
    have htv := total_variation_div_nat hLm_pos hLm_le_Rm Cφ
    have hLm_gt : M / 2 < (Lm : ℝ) := by
      have := Nat.lt_floor_add_one (M / 2)
      push_cast [Lm]
      linarith only [this]
    have hLm_posR : (0 : ℝ) < (Lm : ℝ) := by exact_mod_cast hLm_pos
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hM_pos : (0 : ℝ) < M := by linarith only [hM]
    have hN_pos : (0 : ℝ) < N := by linarith only [hN]
    have hA_nn : 0 ≤ A := by linarith only [hA]
    have h1 : (a₁ : ℝ) / ((b * n₁ : ℕ) : ℝ) ≤ 2 * A / ((b : ℝ) * N) := by
      have ha1_le : (a₁ : ℝ) ≤ A := dyadic_le hA_nn ha₁
      have hn1_gt : N / 2 < (n₁ : ℝ) := dyadic_gt_half hn₁
      have hden : (b : ℝ) * N / 2 < ((b * n₁ : ℕ) : ℝ) := by
        push_cast; nlinarith only [hb_pos, hn1_gt]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [ha1_le, hden, hA_nn, hb_pos, hN_pos]
    have h2 : (a₂ : ℝ) / ((b * n₂ : ℕ) : ℝ) ≤ 2 * A / ((b : ℝ) * N) := by
      have ha2_le : (a₂ : ℝ) ≤ A := dyadic_le hA_nn ha₂
      have hn2_gt : N / 2 < (n₂ : ℝ) := dyadic_gt_half hn₂
      have hden : (b : ℝ) * N / 2 < ((b * n₂ : ℕ) : ℝ) := by
        push_cast; nlinarith only [hb_pos, hn2_gt]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [ha2_le, hden, hA_nn, hb_pos, hN_pos]
    have hdiff_abs : |(a₁ : ℝ) / ((b * n₁ : ℕ) : ℝ) - (a₂ : ℝ) / ((b * n₂ : ℕ) : ℝ)| ≤
        2 * A / ((b : ℝ) * N) := by
      have hnn1 : 0 ≤ (a₁ : ℝ) / ((b * n₁ : ℕ) : ℝ) := by positivity
      have hnn2 : 0 ≤ (a₂ : ℝ) / ((b * n₂ : ℕ) : ℝ) := by positivity
      rw [abs_le]
      constructor <;> linarith only [h1, h2, hnn1, hnn2]
    have hCφ_abs : |Cφ| ≤ (Int.natAbs ϑ : ℝ) * (2 * A / ((b : ℝ) * N)) := by
      dsimp only [Cφ]
      rw [abs_mul, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h3 : |lam| * (Int.natAbs ϑ : ℝ) ≤ (Int.natAbs ϑ : ℝ) := by
        have hnn : (0 : ℝ) ≤ (Int.natAbs ϑ : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlam, hnn]
      exact mul_le_mul h3 hdiff_abs (abs_nonneg _) (Nat.cast_nonneg _)
    have hdiv_le : |Cφ| / (Lm : ℝ) ≤ V := by
      dsimp only [V]
      calc |Cφ| / (Lm : ℝ)
          ≤ ((Int.natAbs ϑ : ℝ) * (2 * A / ((b : ℝ) * N))) / (M / 2) :=
            div_le_div₀ (by positivity) hCφ_abs (by positivity) hLm_gt.le
        _ = 4 * ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N) := by
            field_simp [hb_pos.ne', hM_pos.ne', hN_pos.ne']
            ring
    exact htv.trans hdiv_le
  set α : ℤ := ϑ * ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ))
  have hsum_eq :
      mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam =
        ∑ m ∈ (Finset.Icc Lm Rm).filter (fun x : ℕ =>
          (x : ℤ) ≡ (0 : ℤ) [ZMOD ((1 : ℕ) : ℤ)] ∧ Nat.Coprime x (γ * 1)),
        eC (((α * (invVal m γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) * eC (φ m) := by
    unfold mPhaseSum
    have hset : (dyadic M).filter (fun m => Nat.Coprime m γ) =
        (Finset.Icc Lm Rm).filter (fun x : ℕ =>
          (x : ℤ) ≡ (0 : ℤ) [ZMOD ((1 : ℕ) : ℤ)] ∧ Nat.Coprime x (γ * 1)) := by
      ext m
      simp only [dyadic, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, mul_one,
        Nat.cast_one, Int.modEq_one, true_and, Lm, Rm]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hmI, _, hcopm⟩ := Finset.mem_filter.mp hm
    rw [mul_one] at hcopm
    have hm_pos : 1 ≤ m := hLm_pos.trans (Finset.mem_Icc.mp hmI).1
    exact eC_phaseDiff_eq_kloosterman_mul_smooth hb hm_pos hℓ₁ hℓ₂ hn₁_pos hn₂_pos heq hcopm
  rw [hsum_eq]
  have hkl := incomplete_kloosterman_ap_phase Lm Rm 1 γ 1 le_rfl hγ_pos le_rfl 0 α φ V hV_nn hvar
  dsimp only at hkl
  have hgcd1 : Nat.gcd 1 γ = 1 := Nat.gcd_one_left γ
  have hgi1 : gcdInfty 1 γ = 1 := gcdInfty_eq_one_of_coprime hγ_pos (Nat.coprime_one_left γ)
  have hdiv1 : (Nat.divisors 1).card = 1 := by simp
  rw [hgcd1, hgi1, Nat.div_one, hdiv1] at hkl
  simp only [Nat.cast_one, div_one, one_mul, mul_one] at hkl
  have hcop_ϑγ : Nat.Coprime ϑ.natAbs γ := ((hcop_bϑ.mul_left hcop_ℓ₁ϑ).mul_left hcop_n₁ϑ).symm
  have hgcd_α : Nat.gcd α.natAbs γ =
      Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs γ := by
    dsimp only [α]
    rw [Int.natAbs_mul]
    exact hcop_ϑγ.gcd_mul_left_cancel _
  rw [hgcd_α] at hkl
  have hlen : ((Rm + 1 - Lm : ℕ) : ℝ) ≤ M := by
    have hnat : Rm + 1 - Lm ≤ ⌊M⌋₊ := by dsimp only [Lm, Rm]; omega
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by linarith only [hM]))
  have hpref : 1 + 2 * Real.pi * V ≤
      32 * (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) := by
    dsimp only [V]
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hq_nn : 0 ≤ ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N) := by positivity
    have h1 : 2 * Real.pi * (4 * ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) =
        8 * Real.pi * (((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) := by ring
    rw [h1]
    nlinarith only [hpi_lt, hq_nn]
  have hlog_nn : 0 ≤ Real.log (γ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ_pos)
  have hinner_le :
      ((Nat.divisors γ).card : ℝ) *
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs γ : ℝ) *
          (((Rm + 1 - Lm : ℕ) : ℝ) / (γ : ℝ)) +
        3 * ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ) ≤
      ((Nat.divisors γ).card : ℝ) *
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs γ : ℝ) *
          (M / (γ : ℝ)) +
        3 * ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ) := by
    gcongr
  have hpi_nn : 0 ≤ 1 + 2 * Real.pi * V := by positivity
  simp only [Nat.cast_one, mul_one]
  exact hkl.trans (mul_le_mul hpref hinner_le (by positivity) (by positivity))

private lemma sumDb_eq_sum_pairs (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) :
    let Lset' := Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))
    let Nset' := (dyadic N).filter (fun n => Nat.Coprime n (b * ϑ.natAbs))
    let I := Lset' ×ˢ Nset' ×ˢ dyadic A
    sumDb b M N A Lset ϑ lam β ν =
      ∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          β u.2.1 * ν u.2.2 * starRingEnd ℂ (β v.2.1 * ν v.2.2) *
            mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam
        else 0 := by
  dsimp only
  set Lset' := Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))
  set Nset' := (dyadic N).filter (fun n => Nat.Coprime n (b * ϑ.natAbs))
  set I := Lset' ×ˢ Nset' ×ˢ dyadic A
  unfold sumDb
  rw [Finset.sum_filter]
  have hstep_m : ∀ m : ℕ,
      (if Nat.Coprime m b then
        ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
        ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
        ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
          ℓ₁ * n₁ = ℓ₂ * n₂),
        ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
          β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
      else 0) =
      ∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 ∧ Nat.Coprime m (b * u.1 * u.2.1) then
          β u.2.1 * ν u.2.2 * starRingEnd ℂ (β v.2.1 * ν v.2.2) *
            eC (phaseDiff b m u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam)
        else 0 := by
    intro m
    have hfL : Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)) =
        Lset'.filter (fun ℓ => Nat.Coprime ℓ m) := by
      ext ℓ; simp only [Lset', Finset.mem_filter, Nat.coprime_mul_iff_right]; tauto
    have hfN : (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)) =
        Nset'.filter (fun n => Nat.Coprime n m) := by
      ext n; simp only [Nset', Finset.mem_filter, Nat.coprime_mul_iff_right]; tauto
    have hfN2 : ∀ ℓ₁ ℓ₂ n₁ : ℕ,
        (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧ ℓ₁ * n₁ = ℓ₂ * n₂) =
        Nset'.filter (fun n₂ => Nat.Coprime n₂ m ∧ ℓ₁ * n₁ = ℓ₂ * n₂) := by
      intro ℓ₁ ℓ₂ n₁; ext n₂
      simp only [Nset', Finset.mem_filter, Nat.coprime_mul_iff_right]; tauto
    simp_rw [hfL, hfN, hfN2]
    let F : ℕ → ℕ → ℕ → ℕ → ℂ := fun n₁ n₂ a₁ a₂ =>
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
    have hpush :
        (if Nat.Coprime m b then
          ∑ ℓ₁ ∈ Lset'.filter (fun ℓ => Nat.Coprime ℓ m),
          ∑ ℓ₂ ∈ Lset'.filter (fun ℓ => Nat.Coprime ℓ m),
          ∑ n₁ ∈ Nset'.filter (fun n => Nat.Coprime n m),
          ∑ n₂ ∈ Nset'.filter (fun n₂ => Nat.Coprime n₂ m ∧ ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A, F n₁ n₂ a₁ a₂
        else 0) =
        ∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset', ∑ n₁ ∈ Nset', ∑ n₂ ∈ Nset',
        ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
          if ℓ₁ * n₁ = ℓ₂ * n₂ ∧ Nat.Coprime m (b * ℓ₁ * n₁) then F n₁ n₂ a₁ a₂ else 0 := by
      simp_rw [Finset.sum_filter, ite_sum_zero]
      refine Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ =>
        Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ =>
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      by_cases heq : ℓ₁ * n₁ = ℓ₂ * n₂
      · have hiff := coprime_mul_eq_iff (b := b) (m := m) heq
        split_ifs <;> first | rfl | tauto
      · split_ifs <;> first | rfl | tauto
    rw [hpush]
    dsimp only [I]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    trans (∑ ℓ₂ ∈ Lset', ∑ a₁ ∈ dyadic A, ∑ n₂ ∈ Nset', ∑ a₂ ∈ dyadic A,
        if ℓ₁ * n₁ = ℓ₂ * n₂ ∧ Nat.Coprime m (b * ℓ₁ * n₁) then F n₁ n₂ a₁ a₂ else 0)
    · refine Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  simp_rw [hstep_m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases heq : u.1 * u.2.1 = v.1 * v.2.1
  · rw [ite_eq_left heq]
    have hsimp : ∑ m ∈ dyadic M,
        (if u.1 * u.2.1 = v.1 * v.2.1 ∧ Nat.Coprime m (b * u.1 * u.2.1) then
          β u.2.1 * ν u.2.2 * starRingEnd ℂ (β v.2.1 * ν v.2.2) *
            eC (phaseDiff b m u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam)
        else 0) =
      ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * u.1 * u.2.1)),
        β u.2.1 * ν u.2.2 * starRingEnd ℂ (β v.2.1 * ν v.2.2) *
          eC (phaseDiff b m u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by simp [heq]
    rw [hsimp, ← Finset.mul_sum]
    rfl
  · rw [ite_eq_right heq]
    exact Finset.sum_eq_zero fun m _ => by simp [heq]

private lemma norm_sumDb_le_weighted_inner (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (lam : ℝ) (β ν : ℕ → ℂ) :
    let Lset' := Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))
    let Nset' := (dyadic N).filter (fun n => Nat.Coprime n (b * ϑ.natAbs))
    ‖sumDb b M N A Lset ϑ lam β ν‖ ≤
      ∑ n₁ ∈ Nset', ∑ a₁ ∈ dyadic A, ‖β n₁‖ ^ 2 * ‖ν a₁‖ ^ 2 *
        (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
          ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₂ ∈ dyadic A, ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) := by
  dsimp only
  set Lset' := Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))
  set Nset' := (dyadic N).filter (fun n => Nat.Coprime n (b * ϑ.natAbs))
  set I := Lset' ×ˢ Nset' ×ˢ dyadic A
  rw [sumDb_eq_sum_pairs]
  have h1 :
      ‖∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          β u.2.1 * ν u.2.2 * starRingEnd ℂ (β v.2.1 * ν v.2.2) *
            mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam
        else 0‖ ≤
      ∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          ((‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 + ‖β v.2.1‖ ^ 2 * ‖ν v.2.2‖ ^ 2) / 2) *
            ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
        else 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with heq
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_mul]
      have ham : ‖β u.2.1‖ * ‖ν u.2.2‖ * (‖β v.2.1‖ * ‖ν v.2.2‖) ≤
          (‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 + ‖β v.2.1‖ ^ 2 * ‖ν v.2.2‖ ^ 2) / 2 := by
        have hsq := sq_nonneg (‖β u.2.1‖ * ‖ν u.2.2‖ - ‖β v.2.1‖ * ‖ν v.2.2‖)
        linarith only [hsq]
      exact mul_le_mul_of_nonneg_right ham (norm_nonneg _)
    · simp
  have hsymm :
      (∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          (‖β v.2.1‖ ^ 2 * ‖ν v.2.2‖ ^ 2 / 2) *
            ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
        else 0) =
      ∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          (‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 / 2) *
            ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases heq : u.1 * u.2.1 = v.1 * v.2.1
    · rw [ite_eq_left heq.symm, ite_eq_left heq, norm_mPhaseSum_symm heq]
    · rw [ite_eq_right (fun h => heq h.symm), ite_eq_right heq]
  have hcombine :
      (∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          ((‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 + ‖β v.2.1‖ ^ 2 * ‖ν v.2.2‖ ^ 2) / 2) *
            ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
        else 0) =
      ∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          ‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 *
            ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
        else 0 := by
    have hsplit :
        (∑ u ∈ I, ∑ v ∈ I,
          if u.1 * u.2.1 = v.1 * v.2.1 then
            ((‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 + ‖β v.2.1‖ ^ 2 * ‖ν v.2.2‖ ^ 2) / 2) *
              ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
          else 0) =
        (∑ u ∈ I, ∑ v ∈ I,
          if u.1 * u.2.1 = v.1 * v.2.1 then
            (‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 / 2) *
              ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
          else 0) +
        (∑ u ∈ I, ∑ v ∈ I,
          if u.1 * u.2.1 = v.1 * v.2.1 then
            (‖β v.2.1‖ ^ 2 * ‖ν v.2.2‖ ^ 2 / 2) *
              ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
          else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [hsplit, hsymm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hunpack :
      (∑ u ∈ I, ∑ v ∈ I,
        if u.1 * u.2.1 = v.1 * v.2.1 then
          ‖β u.2.1‖ ^ 2 * ‖ν u.2.2‖ ^ 2 *
            ‖mPhaseSum b M u.1 u.2.1 v.2.1 u.2.2 v.2.2 ϑ lam‖
        else 0) =
      ∑ n₁ ∈ Nset', ∑ a₁ ∈ dyadic A, ‖β n₁‖ ^ 2 * ‖ν a₁‖ ^ 2 *
        (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
          ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₂ ∈ dyadic A, ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) := by
    dsimp only [I]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [Finset.sum_filter (s := Nset') (p := fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    split_ifs with heq
    · rw [Finset.mul_sum]
    · rw [mul_zero]
      exact Finset.sum_eq_zero fun _ _ => rfl
  exact h1.trans (by rw [hcombine, hunpack])

private lemma gcd_sum_case1 {b L n₁ a₁ : ℕ} {N A : ℝ} {Lset : Finset ℕ}
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hA : 1 ≤ A) (hAmp : IsAmpSet L Lset)
    (hn₁ : n₁ ∈ dyadic N) (ha₁ : a₁ ∈ dyadic A) :
    ∑ ℓ₁ ∈ Lset,
      ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₁),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₁ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
      8 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
        (L : ℝ) * A / ((b : ℝ) * N) := by
  have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁
  have hbn₁_pos : 1 ≤ b * n₁ := Nat.mul_pos hb hn₁_pos
  have hA_nn : 0 ≤ A := by linarith only [hA]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hN_pos : (0 : ℝ) < N := by linarith only [hN]
  have hden_le : (1 : ℝ) / ((b * n₁ : ℕ) : ℝ) ≤ 2 / ((b : ℝ) * N) := by
    have hn1_gt : N / 2 < (n₁ : ℝ) := dyadic_gt_half hn₁
    have hgt : (b : ℝ) * N / 2 < ((b * n₁ : ℕ) : ℝ) := by
      push_cast; nlinarith only [hb_pos, hn1_gt]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hgt]
  have hinner : ∀ ℓ₁ ∈ Lset,
      ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₁),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₁ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
      4 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N) := by
    intro ℓ₁ hℓ₁
    have hℓ₁_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ₁
    have hℓ₁R : (ℓ₁ : ℝ) ≠ 0 := by positivity
    have hcancel : ∀ a₂ : ℕ,
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₁ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) =
        (Nat.gcd ((a₁ : ℤ) - (a₂ : ℤ)).natAbs (b * n₁) : ℝ) * (1 / ((b * n₁ : ℕ) : ℝ)) := by
      intro a₂
      have hsub : ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₁ : ℤ)).natAbs =
          ℓ₁ * ((a₁ : ℤ) - (a₂ : ℤ)).natAbs := by
        rw [show (a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₁ : ℤ) = (ℓ₁ : ℤ) * ((a₁ : ℤ) - (a₂ : ℤ)) by ring,
          Int.natAbs_mul, Int.natAbs_natCast]
      have hmod : b * ℓ₁ * n₁ = ℓ₁ * (b * n₁) := by ring
      rw [hsub, hmod, Nat.gcd_mul_left]
      push_cast
      field_simp [hℓ₁R]
    simp_rw [hcancel, ← Finset.sum_mul]
    set S := (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₁)
    set g : ℕ → ℤ := fun a₂ => (a₁ : ℤ) - (a₂ : ℤ)
    set Cset := (Finset.Icc (-(⌊A⌋₊ : ℤ)) (⌊A⌋₊ : ℤ)).filter (· ≠ 0)
    have hsub_img : S.image g ⊆ Cset := by
      intro c hc
      obtain ⟨a₂, ha₂S, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha₂, hne⟩ := Finset.mem_filter.mp ha₂S
      have h1 : a₁ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₁).2
      have h2 : a₂ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [g]; omega, by dsimp only [g]; omega⟩, ?_⟩
      intro h0
      have heq : a₁ = a₂ := by dsimp only [g] at h0; omega
      exact hne (by rw [heq])
    have hinj : Set.InjOn g S := fun x _ y _ h => by dsimp only [g] at h; omega
    have hsum_gcd : ∑ a₂ ∈ S, (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ) ≤
        2 * ((Nat.divisors (b * n₁)).card : ℝ) * A := by
      calc ∑ a₂ ∈ S, (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ)
          = ∑ c ∈ S.image g, (Nat.gcd c.natAbs (b * n₁) : ℝ) :=
            (Finset.sum_image (f := fun c : ℤ => (Nat.gcd c.natAbs (b * n₁) : ℝ))
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ c ∈ Cset, (Nat.gcd c.natAbs (b * n₁) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => Nat.cast_nonneg _
        _ ≤ 2 * ((Nat.divisors (b * n₁)).card : ℝ) * (⌊A⌋₊ : ℝ) :=
            sum_gcd_signed_le (b * n₁) hbn₁_pos ⌊A⌋₊
        _ ≤ 2 * ((Nat.divisors (b * n₁)).card : ℝ) * A :=
            mul_le_mul_of_nonneg_left (Nat.floor_le hA_nn) (by positivity)
    calc (∑ a₂ ∈ S, (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ)) * (1 / ((b * n₁ : ℕ) : ℝ))
        ≤ (2 * ((Nat.divisors (b * n₁)).card : ℝ) * A) * (2 / ((b : ℝ) * N)) :=
          mul_le_mul hsum_gcd hden_le (by positivity) (by positivity)
      _ = 4 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N) := by ring
  have hdiv_ge1 : (1 : ℝ) ≤ ((Nat.divisors n₁).card : ℝ) := by
    have : 1 ∈ n₁.divisors := Nat.mem_divisors.mpr ⟨one_dvd n₁, by omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  calc ∑ ℓ₁ ∈ Lset,
        ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₁),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₁ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
            ((b * ℓ₁ * n₁ : ℕ) : ℝ)
      ≤ ∑ _ℓ₁ ∈ Lset, (4 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N)) :=
        Finset.sum_le_sum hinner
    _ = (Lset.card : ℝ) * (4 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (L : ℝ)) * (4 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast isAmpSet_card_le hAmp) (by positivity)
    _ = 1 * (8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A / ((b : ℝ) * N)) := by ring
    _ ≤ ((Nat.divisors n₁).card : ℝ) *
          (8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A / ((b : ℝ) * N)) :=
        mul_le_mul_of_nonneg_right hdiv_ge1 (by positivity)
    _ = 8 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
          (L : ℝ) * A / ((b : ℝ) * N) := by ring

private lemma gcd_sum_case2 {b L n₁ a₁ : ℕ} {N A : ℝ} {Lset : Finset ℕ}
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hA : 1 ≤ A) (hAmp : IsAmpSet L Lset)
    (hn₁ : n₁ ∈ dyadic N) (ha₁ : a₁ ∈ dyadic A) :
    ∑ ℓ₁ ∈ Lset,
      ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
      ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ℓ₁ ∣ a₂),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
      16 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
        (L : ℝ) * A / ((b : ℝ) * N) := by
  have hL_pos : 1 ≤ L := hAmp.1
  have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁
  have hbn₁_pos : 1 ≤ b * n₁ := Nat.mul_pos hb hn₁_pos
  have hA_nn : 0 ≤ A := by linarith only [hA]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hN_pos : (0 : ℝ) < N := by linarith only [hN]
  have hden_le : (1 : ℝ) / ((b * n₁ : ℕ) : ℝ) ≤ 2 / ((b : ℝ) * N) := by
    have hn1_gt : N / 2 < (n₁ : ℝ) := dyadic_gt_half hn₁
    have hgt : (b : ℝ) * N / 2 < ((b * n₁ : ℕ) : ℝ) := by
      push_cast; nlinarith only [hb_pos, hn1_gt]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hgt]
  have hinner : ∀ ℓ₁ ∈ Lset, ∀ ℓ₂ ∈ Lset,
      ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ℓ₁ ∣ a₂),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
      8 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
    have hℓ₁_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ₁
    have hℓ₂_pos : 1 ≤ ℓ₂ := isAmpSet_pos hAmp hℓ₂
    have hℓ₁_lo : L ≤ ℓ₁ := (hAmp.2 ℓ₁ hℓ₁).1
    have hℓ₂_hi : ℓ₂ ≤ 2 * L := (hAmp.2 ℓ₂ hℓ₂).2.1
    have hℓ₁R : (ℓ₁ : ℝ) ≠ 0 := by positivity
    set S := (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ℓ₁ ∣ a₂)
    set g : ℕ → ℤ := fun a₂ => (a₁ : ℤ) - ((a₂ / ℓ₁ : ℕ) : ℤ) * (ℓ₂ : ℤ)
    have hrew : ∀ a₂ ∈ S,
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) =
        (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ) * (1 / ((b * n₁ : ℕ) : ℝ)) := by
      intro a₂ ha₂S
      have hdvd : ℓ₁ ∣ a₂ := (Finset.mem_filter.mp ha₂S).2.2
      have hmul : ℓ₁ * (a₂ / ℓ₁) = a₂ := Nat.mul_div_cancel' hdvd
      have hsub : ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs =
          ℓ₁ * (g a₂).natAbs := by
        have hfact : (a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ) = (ℓ₁ : ℤ) * g a₂ := by
          dsimp only [g]
          have hmulZ : (a₂ : ℤ) = (ℓ₁ : ℤ) * ((a₂ / ℓ₁ : ℕ) : ℤ) := by exact_mod_cast hmul.symm
          rw [hmulZ]; ring
        rw [hfact, Int.natAbs_mul, Int.natAbs_natCast]
      have hmod : b * ℓ₁ * n₁ = ℓ₁ * (b * n₁) := by ring
      rw [hsub, hmod, Nat.gcd_mul_left]
      push_cast
      field_simp [hℓ₁R]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    set Cset := (Finset.Icc (-((2 * ⌊A⌋₊ : ℕ) : ℤ)) ((2 * ⌊A⌋₊ : ℕ) : ℤ)).filter (· ≠ 0)
    have hsub_img : S.image g ⊆ Cset := by
      intro c hc
      obtain ⟨a₂, ha₂S, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha₂, hne, hdvd⟩ := Finset.mem_filter.mp ha₂S
      have hmul : ℓ₁ * (a₂ / ℓ₁) = a₂ := Nat.mul_div_cancel' hdvd
      have ha1_le : a₁ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₁).2
      have ha2_le : a₂ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₂).2
      have hkℓ₂ : (a₂ / ℓ₁) * ℓ₂ ≤ 2 * ⌊A⌋₊ := by
        have hstep : L * ((a₂ / ℓ₁) * ℓ₂) ≤ L * (2 * ⌊A⌋₊) := by
          calc L * ((a₂ / ℓ₁) * ℓ₂)
              = ((a₂ / ℓ₁) * L) * ℓ₂ := by ring
            _ ≤ ((a₂ / ℓ₁) * ℓ₁) * (2 * L) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hℓ₁_lo) hℓ₂_hi
            _ = a₂ * (2 * L) := by rw [mul_comm (a₂ / ℓ₁) ℓ₁, hmul]
            _ ≤ ⌊A⌋₊ * (2 * L) := Nat.mul_le_mul_right _ ha2_le
            _ = L * (2 * ⌊A⌋₊) := by ring
        exact Nat.le_of_mul_le_mul_left hstep hL_pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have : (((a₂ / ℓ₁) * ℓ₂ : ℕ) : ℤ) ≤ ((2 * ⌊A⌋₊ : ℕ) : ℤ) := by exact_mod_cast hkℓ₂
        push_cast at this ⊢; dsimp only [g]; omega
      · have : (a₁ : ℤ) ≤ ((2 * ⌊A⌋₊ : ℕ) : ℤ) := by exact_mod_cast (by omega : a₁ ≤ 2 * ⌊A⌋₊)
        have hnn : (0 : ℤ) ≤ ((a₂ / ℓ₁ : ℕ) : ℤ) * (ℓ₂ : ℤ) := by positivity
        dsimp only [g]; linarith only [this, hnn]
      · intro h0
        apply hne
        have heq_z : (a₁ : ℤ) = ((a₂ / ℓ₁ : ℕ) : ℤ) * (ℓ₂ : ℤ) := by
          dsimp only [g] at h0; linarith only [h0]
        have heq_n : a₁ = (a₂ / ℓ₁) * ℓ₂ := by exact_mod_cast heq_z
        calc a₁ * ℓ₁ = (a₂ / ℓ₁) * ℓ₂ * ℓ₁ := by rw [heq_n]
          _ = (ℓ₁ * (a₂ / ℓ₁)) * ℓ₂ := by ring
          _ = a₂ * ℓ₂ := by rw [hmul]
    have hinj : Set.InjOn g S := by
      intro x hx y hy h
      dsimp only [g] at h
      have hdx : ℓ₁ ∣ x := (Finset.mem_filter.mp hx).2.2
      have hdy : ℓ₁ ∣ y := (Finset.mem_filter.mp hy).2.2
      have hq : ((x / ℓ₁ : ℕ) : ℤ) * (ℓ₂ : ℤ) = ((y / ℓ₁ : ℕ) : ℤ) * (ℓ₂ : ℤ) := by
        linarith only [h]
      have hq_nat : x / ℓ₁ = y / ℓ₁ :=
        Nat.eq_of_mul_eq_mul_right hℓ₂_pos (by exact_mod_cast hq)
      calc x = ℓ₁ * (x / ℓ₁) := (Nat.mul_div_cancel' hdx).symm
        _ = ℓ₁ * (y / ℓ₁) := by rw [hq_nat]
        _ = y := Nat.mul_div_cancel' hdy
    have hsum_gcd : ∑ a₂ ∈ S, (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ) ≤
        4 * ((Nat.divisors (b * n₁)).card : ℝ) * A := by
      calc ∑ a₂ ∈ S, (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ)
          = ∑ c ∈ S.image g, (Nat.gcd c.natAbs (b * n₁) : ℝ) :=
            (Finset.sum_image (f := fun c : ℤ => (Nat.gcd c.natAbs (b * n₁) : ℝ))
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ c ∈ Cset, (Nat.gcd c.natAbs (b * n₁) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => Nat.cast_nonneg _
        _ ≤ 2 * ((Nat.divisors (b * n₁)).card : ℝ) * ((2 * ⌊A⌋₊ : ℕ) : ℝ) :=
            sum_gcd_signed_le (b * n₁) hbn₁_pos (2 * ⌊A⌋₊)
        _ = 4 * ((Nat.divisors (b * n₁)).card : ℝ) * (⌊A⌋₊ : ℝ) := by push_cast; ring
        _ ≤ 4 * ((Nat.divisors (b * n₁)).card : ℝ) * A :=
            mul_le_mul_of_nonneg_left (Nat.floor_le hA_nn) (by positivity)
    calc (∑ a₂ ∈ S, (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ)) * (1 / ((b * n₁ : ℕ) : ℝ))
        ≤ (4 * ((Nat.divisors (b * n₁)).card : ℝ) * A) * (2 / ((b : ℝ) * N)) :=
          mul_le_mul hsum_gcd hden_le (by positivity) (by positivity)
      _ = 8 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N) := by ring
  calc ∑ ℓ₁ ∈ Lset,
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
        ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ℓ₁ ∣ a₂),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
            ((b * ℓ₁ * n₁ : ℕ) : ℝ)
      ≤ ∑ ℓ₁ ∈ Lset, ∑ _ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
          (8 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N)) :=
        Finset.sum_le_sum fun ℓ₁ hℓ₁ =>
          Finset.sum_le_sum fun ℓ₂ hℓ₂ => hinner ℓ₁ hℓ₁ ℓ₂ (Finset.mem_filter.mp hℓ₂).1
    _ ≤ ∑ _ℓ₁ ∈ Lset,
          (((Nat.divisors n₁).card : ℝ) *
            (8 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N))) := by
        refine Finset.sum_le_sum fun ℓ₁ hℓ₁ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hsub : Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁) ⊆ n₁.divisors := by
          intro ℓ₂ hℓ₂
          obtain ⟨hℓ₂L, hdvd, hne⟩ := Finset.mem_filter.mp hℓ₂
          have hcop : Nat.Coprime ℓ₂ ℓ₁ :=
            ((isAmpSet_eq_or_coprime hAmp hℓ₁ hℓ₂L).resolve_left hne.symm).symm
          exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hdvd, by omega⟩
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ = (Lset.card : ℝ) * (((Nat.divisors n₁).card : ℝ) *
          (8 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (L : ℝ)) * (((Nat.divisors n₁).card : ℝ) *
          (8 * ((Nat.divisors (b * n₁)).card : ℝ) * A / ((b : ℝ) * N))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast isAmpSet_card_le hAmp) (by positivity)
    _ = 16 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
          (L : ℝ) * A / ((b : ℝ) * N) := by ring

private lemma gcd_sum_case3_dvd {b L n₁ a₁ ℓ₂ : ℕ} {A : ℝ} {Lset : Finset ℕ}
    (hb : 1 ≤ b) (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A) (hAmp : IsAmpSet L Lset)
    (ha₁ : a₁ ∈ dyadic A) (hℓ₂ : ℓ₂ ∈ Lset) (hdvd : ℓ₂ ∣ a₁) :
    ∑ ℓ₁ ∈ Lset, ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
      (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) ≤
      16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A := by
  have hL_pos : 1 ≤ L := hAmp.1
  have hbn₁_pos : 1 ≤ b * n₁ := Nat.mul_pos hb hn₁
  have hℓ₂_pos : 1 ≤ ℓ₂ := isAmpSet_pos hAmp hℓ₂
  have hℓ₂_lo : L ≤ ℓ₂ := (hAmp.2 ℓ₂ hℓ₂).1
  have hℓ₂_hi : ℓ₂ ≤ 2 * L := (hAmp.2 ℓ₂ hℓ₂).2.1
  have hA_nn : 0 ≤ A := by linarith only [hA]
  have hq_mul : ℓ₂ * (a₁ / ℓ₂) = a₁ := Nat.mul_div_cancel' hdvd
  have hinner : ∀ ℓ₁ ∈ Lset,
      ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) ≤
      8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A := by
    intro ℓ₁ hℓ₁
    have hℓ₁_hi : ℓ₁ ≤ 2 * L := (hAmp.2 ℓ₁ hℓ₁).2.1
    set S := (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂)
    set g : ℕ → ℤ := fun a₂ => ((a₁ / ℓ₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ)
    have hterm_le : ∀ a₂ ∈ S,
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) ≤
        (ℓ₂ : ℝ) * (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ) := by
      intro a₂ _
      have hfact : (a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ) = (ℓ₂ : ℤ) * g a₂ := by
        dsimp only [g]
        have ha1Z : (a₁ : ℤ) = (ℓ₂ : ℤ) * ((a₁ / ℓ₂ : ℕ) : ℤ) := by exact_mod_cast hq_mul.symm
        rw [ha1Z]; ring
      rw [hfact, Int.natAbs_mul, Int.natAbs_natCast]
      exact_mod_cast gcd_mul_left_le hℓ₂_pos hbn₁_pos
    set Cset := (Finset.Icc (-((2 * ⌊A⌋₊ : ℕ) : ℤ)) ((2 * ⌊A⌋₊ : ℕ) : ℤ)).filter (· ≠ 0)
    have hsub_img : S.image g ⊆ Cset := by
      intro c hc
      obtain ⟨a₂, ha₂S, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha₂, hne⟩ := Finset.mem_filter.mp ha₂S
      have ha1_le : a₁ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₁).2
      have ha2_le : a₂ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₂).2
      have hqℓ₁ : (a₁ / ℓ₂) * ℓ₁ ≤ 2 * ⌊A⌋₊ := by
        have hstep : L * ((a₁ / ℓ₂) * ℓ₁) ≤ L * (2 * ⌊A⌋₊) := by
          calc L * ((a₁ / ℓ₂) * ℓ₁)
              = ((a₁ / ℓ₂) * L) * ℓ₁ := by ring
            _ ≤ ((a₁ / ℓ₂) * ℓ₂) * (2 * L) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hℓ₂_lo) hℓ₁_hi
            _ = a₁ * (2 * L) := by rw [mul_comm (a₁ / ℓ₂) ℓ₂, hq_mul]
            _ ≤ ⌊A⌋₊ * (2 * L) := Nat.mul_le_mul_right _ ha1_le
            _ = L * (2 * ⌊A⌋₊) := by ring
        exact Nat.le_of_mul_le_mul_left hstep hL_pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have hnn : (0 : ℤ) ≤ ((a₁ / ℓ₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) := by positivity
        have : (a₂ : ℤ) ≤ ((2 * ⌊A⌋₊ : ℕ) : ℤ) := by exact_mod_cast (by omega : a₂ ≤ 2 * ⌊A⌋₊)
        dsimp only [g]; linarith only [hnn, this]
      · have : (((a₁ / ℓ₂) * ℓ₁ : ℕ) : ℤ) ≤ ((2 * ⌊A⌋₊ : ℕ) : ℤ) := by exact_mod_cast hqℓ₁
        push_cast at this ⊢; dsimp only [g]; omega
      · intro h0
        apply hne
        have heq_n : (a₁ / ℓ₂) * ℓ₁ = a₂ := by
          dsimp only [g] at h0
          exact_mod_cast (by linarith only [h0] : ((a₁ / ℓ₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) = (a₂ : ℤ))
        calc a₁ * ℓ₁ = (ℓ₂ * (a₁ / ℓ₂)) * ℓ₁ := by rw [hq_mul]
          _ = ((a₁ / ℓ₂) * ℓ₁) * ℓ₂ := by ring
          _ = a₂ * ℓ₂ := by rw [heq_n]
    have hinj : Set.InjOn g S := fun x _ y _ h => by dsimp only [g] at h; omega
    calc ∑ a₂ ∈ S, (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ)
        ≤ ∑ a₂ ∈ S, (ℓ₂ : ℝ) * (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ) := Finset.sum_le_sum hterm_le
      _ = (ℓ₂ : ℝ) * ∑ a₂ ∈ S, (Nat.gcd (g a₂).natAbs (b * n₁) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (ℓ₂ : ℝ) * ∑ c ∈ S.image g, (Nat.gcd c.natAbs (b * n₁) : ℝ) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ (ℓ₂ : ℝ) * ∑ c ∈ Cset, (Nat.gcd c.natAbs (b * n₁) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => Nat.cast_nonneg _)
            (Nat.cast_nonneg _)
      _ ≤ (ℓ₂ : ℝ) * (2 * ((Nat.divisors (b * n₁)).card : ℝ) * ((2 * ⌊A⌋₊ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_gcd_signed_le (b * n₁) hbn₁_pos (2 * ⌊A⌋₊)) (Nat.cast_nonneg _)
      _ = (ℓ₂ : ℝ) * (4 * ((Nat.divisors (b * n₁)).card : ℝ) * (⌊A⌋₊ : ℝ)) := by push_cast; ring
      _ ≤ (2 * (L : ℝ)) * (4 * ((Nat.divisors (b * n₁)).card : ℝ) * A) :=
          mul_le_mul (by exact_mod_cast hℓ₂_hi)
            (mul_le_mul_of_nonneg_left (Nat.floor_le hA_nn) (by positivity))
            (by positivity) (by positivity)
      _ = 8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A := by ring
  calc ∑ ℓ₁ ∈ Lset, ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ)
      ≤ ∑ _ℓ₁ ∈ Lset, (8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A) :=
        Finset.sum_le_sum hinner
    _ = (Lset.card : ℝ) * (8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (L : ℝ)) * (8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast isAmpSet_card_le hAmp) (by positivity)
    _ = 16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A := by ring

private lemma gcd_sum_case3_not_dvd {b L n₁ a₁ ℓ₂ : ℕ} {A : ℝ} {Lset : Finset ℕ}
    (hb : 1 ≤ b) (hn₁ : 1 ≤ n₁) (hA : 1 ≤ A) (hAmp : IsAmpSet L Lset)
    (ha₁ : a₁ ∈ dyadic A) (hℓ₂ : ℓ₂ ∈ Lset) (hndvd : ¬ (ℓ₂ ∣ a₁)) :
    ∑ ℓ₁ ∈ Lset, ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
      (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) ≤
      16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A := by
  have hL_pos : 1 ≤ L := hAmp.1
  have hbn₁_pos : 1 ≤ b * n₁ := Nat.mul_pos hb hn₁
  have hℓ₂_pos : 1 ≤ ℓ₂ := isAmpSet_pos hAmp hℓ₂
  have hℓ₂_lo : L ≤ ℓ₂ := (hAmp.2 ℓ₂ hℓ₂).1
  have hℓ₂_hi : ℓ₂ ≤ 2 * L := (hAmp.2 ℓ₂ hℓ₂).2.1
  have hA_nn : 0 ≤ A := by linarith only [hA]
  have hℓ₂_prime : ℓ₂.Prime := by
    rcases (hAmp.2 ℓ₂ hℓ₂).2.2 with rfl | hp
    · exact absurd (one_dvd a₁) hndvd
    · exact hp
  have hcop_ℓ₂a₁ : Nat.Coprime ℓ₂ a₁ := hℓ₂_prime.coprime_iff_not_dvd.mpr hndvd
  set P := (Lset ×ˢ dyadic A).filter (fun p => a₁ * p.1 ≠ p.2 * ℓ₂)
  set g : ℕ × ℕ → ℤ := fun p => (a₁ : ℤ) * (p.1 : ℤ) - (p.2 : ℤ) * (ℓ₂ : ℤ)
  set X0 : ℕ := 2 * L * ⌊A⌋₊
  set Cset := (Finset.Icc (-(X0 : ℤ)) (X0 : ℤ)).filter (· ≠ 0)
  have hpack :
      ∑ ℓ₁ ∈ Lset, ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) =
      ∑ p ∈ P, (Nat.gcd (g p).natAbs (b * n₁) : ℝ) := by
    dsimp only [P, g]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.sum_filter]
  rw [hpack]
  have hmaps : ∀ p ∈ P, g p ∈ Cset := by
    intro p hp
    obtain ⟨hp12, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hℓ₁, ha₂⟩ := Finset.mem_product.mp hp12
    have ha1_le : a₁ ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₁).2
    have ha2_le : p.2 ≤ ⌊A⌋₊ := (Finset.mem_Ioc.mp ha₂).2
    have hℓ₁_hi : p.1 ≤ 2 * L := (hAmp.2 p.1 hℓ₁).2.1
    have h1 : a₁ * p.1 ≤ X0 := by
      calc a₁ * p.1 ≤ ⌊A⌋₊ * (2 * L) := Nat.mul_le_mul ha1_le hℓ₁_hi
        _ = X0 := by dsimp only [X0]; ring
    have h2 : p.2 * ℓ₂ ≤ X0 := by
      calc p.2 * ℓ₂ ≤ ⌊A⌋₊ * (2 * L) := Nat.mul_le_mul ha2_le hℓ₂_hi
        _ = X0 := by dsimp only [X0]; ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have : ((p.2 * ℓ₂ : ℕ) : ℤ) ≤ (X0 : ℤ) := by exact_mod_cast h2
      push_cast at this; dsimp only [g]; omega
    · have : ((a₁ * p.1 : ℕ) : ℤ) ≤ (X0 : ℤ) := by exact_mod_cast h1
      push_cast at this; dsimp only [g]; omega
    · intro h0
      apply hne
      dsimp only [g] at h0
      exact_mod_cast (by linarith only [h0] : (a₁ : ℤ) * (p.1 : ℤ) = (p.2 : ℤ) * (ℓ₂ : ℤ))
  have hfiber : ∀ c ∈ Cset, (P.filter (fun p => g p = c)).card ≤ 2 := by
    intro c _
    set F := P.filter (fun p => g p = c)
    have hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
      intro p hp q hq heq1
      have hgp : g p = c := (Finset.mem_filter.mp hp).2
      have hgq : g q = c := (Finset.mem_filter.mp hq).2
      dsimp only [g] at hgp hgq
      have h2z : (p.2 : ℤ) * (ℓ₂ : ℤ) = (q.2 : ℤ) * (ℓ₂ : ℤ) := by
        rw [heq1] at hgp; linarith only [hgp, hgq]
      have h2n : p.2 = q.2 := Nat.eq_of_mul_eq_mul_right hℓ₂_pos (by exact_mod_cast h2z)
      exact Prod.ext heq1 h2n
    rw [← Finset.card_image_of_injOn hinj]
    set R := F.image Prod.fst
    by_cases hne : R.Nonempty
    · set m₀ := R.min' hne
      have hm₀_mem : m₀ ∈ R := Finset.min'_mem R hne
      obtain ⟨p₀, hp₀F, hp₀1⟩ := Finset.mem_image.mp hm₀_mem
      have hm₀_Lset : m₀ ∈ Lset :=
        hp₀1 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀F).1).1).1
      have hm₀_lo : L ≤ m₀ := (hAmp.2 m₀ hm₀_Lset).1
      have hsub : R ⊆ {m₀, m₀ + ℓ₂} := by
        intro x hx
        obtain ⟨q, hqF, hq1⟩ := Finset.mem_image.mp hx
        have hx_Lset : x ∈ Lset :=
          hq1 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqF).1).1).1
        have hx_hi : x ≤ 2 * L := (hAmp.2 x hx_Lset).2.1
        have hm₀_le : m₀ ≤ x := Finset.min'_le R x hx
        have hgp₀ : g p₀ = c := (Finset.mem_filter.mp hp₀F).2
        have hgq : g q = c := (Finset.mem_filter.mp hqF).2
        dsimp only [g] at hgp₀ hgq
        rw [hp₀1] at hgp₀
        rw [hq1] at hgq
        have hdiff_z : (a₁ : ℤ) * ((x - m₀ : ℕ) : ℤ) = (ℓ₂ : ℤ) * ((q.2 : ℤ) - (p₀.2 : ℤ)) := by
          rw [Nat.cast_sub hm₀_le]; linarith only [hgp₀, hgq]
        have hdvd_z : (ℓ₂ : ℤ) ∣ ((a₁ * (x - m₀) : ℕ) : ℤ) :=
          ⟨(q.2 : ℤ) - (p₀.2 : ℤ), by push_cast; exact hdiff_z⟩
        have hdvd_n : ℓ₂ ∣ a₁ * (x - m₀) := Int.natCast_dvd_natCast.mp hdvd_z
        have hdvd_sub : ℓ₂ ∣ x - m₀ := hcop_ℓ₂a₁.dvd_of_dvd_mul_left hdvd_n
        obtain ⟨t, ht⟩ := hdvd_sub
        have ht_le : t ≤ 1 := by
          by_contra hgt; push Not at hgt
          have h2L : 2 * L ≤ ℓ₂ * t := by
            calc 2 * L = L * 2 := by ring
              _ ≤ ℓ₂ * t := Nat.mul_le_mul hℓ₂_lo hgt
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · left; omega
        · right; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hL_le_sq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    nlinarith only [hL1]
  calc ∑ p ∈ P, (Nat.gcd (g p).natAbs (b * n₁) : ℝ)
      = ∑ c ∈ Cset, ∑ p ∈ P.filter (fun p => g p = c), (Nat.gcd (g p).natAbs (b * n₁) : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ c ∈ Cset, ((P.filter (fun p => g p = c)).card : ℝ) * (Nat.gcd c.natAbs (b * n₁) : ℝ) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcongr : ∑ p ∈ P.filter (fun p => g p = c), (Nat.gcd (g p).natAbs (b * n₁) : ℝ) =
            ∑ _p ∈ P.filter (fun p => g p = c), (Nat.gcd c.natAbs (b * n₁) : ℝ) :=
          Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ Cset, 2 * (Nat.gcd c.natAbs (b * n₁) : ℝ) :=
        Finset.sum_le_sum fun c hc =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber c hc) (Nat.cast_nonneg _)
    _ = 2 * ∑ c ∈ Cset, (Nat.gcd c.natAbs (b * n₁) : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (2 * ((Nat.divisors (b * n₁)).card : ℝ) * (X0 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_gcd_signed_le (b * n₁) hbn₁_pos X0) (by norm_num)
    _ = 8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * (⌊A⌋₊ : ℝ) := by
        dsimp only [X0]; push_cast; ring
    _ ≤ 8 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hA_nn) (by positivity)
    _ ≤ 16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A := by
        have hfac : 0 ≤ ((Nat.divisors (b * n₁)).card : ℝ) * A := by positivity
        nlinarith only [hL_le_sq, hfac, hL_pos]

private lemma gcd_sum_case3 {b L n₁ a₁ : ℕ} {N A : ℝ} {Lset : Finset ℕ}
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hA : 1 ≤ A) (hAmp : IsAmpSet L Lset)
    (hn₁ : n₁ ∈ dyadic N) (ha₁ : a₁ ∈ dyadic A) :
    ∑ ℓ₁ ∈ Lset,
      ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
      ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
      32 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
        (L : ℝ) * A / ((b : ℝ) * N) := by
  have hL_pos : 1 ≤ L := hAmp.1
  have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hN_pos : (0 : ℝ) < N := by linarith only [hN]
  have hstep1 :
      ∑ ℓ₁ ∈ Lset,
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
        ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
            ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
      (2 / ((b : ℝ) * (L : ℝ) * N)) *
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ n₁),
        ∑ ℓ₁ ∈ Lset,
        ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ₁ hℓ₁ => ?_
    rw [Finset.mul_sum]
    have hℓ₁_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ₁
    have hℓ₁_lo : L ≤ ℓ₁ := (hAmp.2 ℓ₁ hℓ₁).1
    have hden_le : (1 : ℝ) / ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤ 2 / ((b : ℝ) * (L : ℝ) * N) := by
      have hn1_gt : N / 2 < (n₁ : ℝ) := dyadic_gt_half hn₁
      have hℓ₁R : (L : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast hℓ₁_lo
      have hgt : (b : ℝ) * (L : ℝ) * N / 2 < ((b * ℓ₁ * n₁ : ℕ) : ℝ) := by
        push_cast
        have h1 : (b : ℝ) * (L : ℝ) ≤ (b : ℝ) * (ℓ₁ : ℝ) :=
          mul_le_mul_of_nonneg_left hℓ₁R hb_pos.le
        have h2 : (b : ℝ) * (L : ℝ) * (N / 2) < (b : ℝ) * (ℓ₁ : ℝ) * (n₁ : ℝ) :=
          (mul_lt_mul_of_pos_left hn1_gt (by positivity)).trans_le
            (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
        linarith only [h2]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hgt]
    have hsub_ℓ₂ : Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁) ⊆
        Lset.filter (fun ℓ₂ => ℓ₂ ∣ n₁) := by
      intro ℓ₂ hℓ₂
      obtain ⟨hℓ₂L, hdvd, hne⟩ := Finset.mem_filter.mp hℓ₂
      have hcop : Nat.Coprime ℓ₂ ℓ₁ :=
        ((isAmpSet_eq_or_coprime hAmp hℓ₁ hℓ₂L).resolve_left hne.symm).symm
      exact Finset.mem_filter.mpr ⟨hℓ₂L, hcop.dvd_of_dvd_mul_left hdvd⟩
    calc ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
          ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)),
            (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
              ((b * ℓ₁ * n₁ : ℕ) : ℝ)
        ≤ ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
          (2 / ((b : ℝ) * (L : ℝ) * N)) *
            ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
              (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) := by
          refine Finset.sum_le_sum fun ℓ₂ hℓ₂ => ?_
          obtain ⟨hℓ₂L, _, hne⟩ := Finset.mem_filter.mp hℓ₂
          have hcop12 : Nat.Coprime ℓ₁ ℓ₂ :=
            (isAmpSet_eq_or_coprime hAmp hℓ₁ hℓ₂L).resolve_left hne.symm
          have hsub_a₂ : (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)) ⊆
              (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂) := fun a₂ ha₂ =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₂).1, (Finset.mem_filter.mp ha₂).2.1⟩
          calc ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)),
                (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
                  ((b * ℓ₁ * n₁ : ℕ) : ℝ)
              ≤ ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)),
                  (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) *
                    (2 / ((b : ℝ) * (L : ℝ) * N)) := by
                refine Finset.sum_le_sum fun a₂ ha₂ => ?_
                have hndvd : ¬ (ℓ₁ ∣ a₂) := (Finset.mem_filter.mp ha₂).2.2
                have hp1 : ℓ₁.Prime := by
                  rcases (hAmp.2 ℓ₁ hℓ₁).2.2 with rfl | hp
                  · exact absurd (one_dvd a₂) hndvd
                  · exact hp
                have hcop_prod : Nat.Coprime ℓ₁ (a₂ * ℓ₂) :=
                  (hp1.coprime_iff_not_dvd.mpr hndvd).mul_right hcop12
                have hndvd_diff : ¬ (ℓ₁ ∣ ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs) := by
                  intro hd
                  have hdz : (ℓ₁ : ℤ) ∣ (a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ) :=
                    Int.natCast_dvd.mpr hd
                  have hd2 : (ℓ₁ : ℤ) ∣ (a₂ : ℤ) * (ℓ₂ : ℤ) := by
                    have hsubz : (a₂ : ℤ) * (ℓ₂ : ℤ) =
                        (a₁ : ℤ) * (ℓ₁ : ℤ) - ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)) := by ring
                    rw [hsubz]
                    exact dvd_sub (dvd_mul_left (ℓ₁ : ℤ) (a₁ : ℤ)) hdz
                  exact hp1.coprime_iff_not_dvd.mp hcop_prod (Int.natCast_dvd_natCast.mp hd2)
                have hcop_diff : Nat.Coprime ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs ℓ₁ :=
                  (hp1.coprime_iff_not_dvd.mpr hndvd_diff).symm
                have hgcd_eq :
                    Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) =
                    Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) := by
                  rw [show b * ℓ₁ * n₁ = ℓ₁ * (b * n₁) by ring,
                    Nat.gcd_comm _ (ℓ₁ * (b * n₁)), hcop_diff.symm.gcd_mul_left_cancel _,
                    Nat.gcd_comm]
                rw [hgcd_eq, div_eq_mul_one_div]
                exact mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
            _ = (2 / ((b : ℝ) * (L : ℝ) * N)) *
                  ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)),
                    (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) := by
                rw [← Finset.sum_mul, mul_comm]
            _ ≤ (2 / ((b : ℝ) * (L : ℝ) * N)) *
                  ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                    (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub_a₂ fun _ _ _ => Nat.cast_nonneg _)
                  (by positivity)
      _ ≤ ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ n₁),
            (2 / ((b : ℝ) * (L : ℝ) * N)) *
              ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_ℓ₂ fun _ _ _ => by
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hstep2 :
      ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ n₁),
        ∑ ℓ₁ ∈ Lset, ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * n₁) : ℝ) ≤
      ((Nat.divisors n₁).card : ℝ) *
        (16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A) := by
    have hsub : Lset.filter (fun ℓ₂ => ℓ₂ ∣ n₁) ⊆ n₁.divisors := fun ℓ₂ hℓ₂ =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hℓ₂).2, by omega⟩
    calc _ ≤ ∑ _ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ n₁),
              (16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A) := by
            refine Finset.sum_le_sum fun ℓ₂ hℓ₂ => ?_
            have hℓ₂L := (Finset.mem_filter.mp hℓ₂).1
            by_cases hd : ℓ₂ ∣ a₁
            · exact gcd_sum_case3_dvd hb hn₁_pos hA hAmp ha₁ hℓ₂L hd
            · exact gcd_sum_case3_not_dvd hb hn₁_pos hA hAmp ha₁ hℓ₂L hd
      _ = ((Lset.filter (fun ℓ₂ => ℓ₂ ∣ n₁)).card : ℝ) *
            (16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Nat.divisors n₁).card : ℝ) *
            (16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  calc _ ≤ (2 / ((b : ℝ) * (L : ℝ) * N)) *
            (((Nat.divisors n₁).card : ℝ) *
              (16 * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) ^ 2 * A)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = 32 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
          (L : ℝ) * A / ((b : ℝ) * N) := by
        field_simp [hb_pos.ne', hL_posR.ne', hN_pos.ne']; ring

private lemma gcd_sum_total {b L n₁ a₁ : ℕ} {N A : ℝ} {Lset : Finset ℕ}
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hA : 1 ≤ A) (hAmp : IsAmpSet L Lset)
    (hn₁ : n₁ ∈ dyadic N) (ha₁ : a₁ ∈ dyadic A) :
    ∑ ℓ₁ ∈ Lset,
      ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
      ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
        (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
          ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
      56 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
        (L : ℝ) * A / ((b : ℝ) * N) := by
  have hsplit :
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
        ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
            ((b * ℓ₁ * n₁ : ℕ) : ℝ)) =
      (∑ ℓ₁ ∈ Lset, ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₁),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₁ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
            ((b * ℓ₁ * n₁ : ℕ) : ℝ)) +
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
        ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ℓ₁ ∣ a₂),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
            ((b * ℓ₁ * n₁ : ℕ) : ℝ)) +
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁),
        ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)),
          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
            ((b * ℓ₁ * n₁ : ℕ) : ℝ)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ => ?_
    have hpart_ℓ₂ : Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁) =
        {ℓ₁} ∪ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁) := by
      ext ℓ₂
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hL, hd⟩
        by_cases heq : ℓ₂ = ℓ₁
        · exact Or.inl heq
        · exact Or.inr ⟨hL, hd, heq⟩
      · rintro (rfl | ⟨hL, hd, _⟩)
        · exact ⟨hℓ₁, dvd_mul_right ℓ₂ n₁⟩
        · exact ⟨hL, hd⟩
    have hdisj_ℓ₂ : Disjoint ({ℓ₁} : Finset ℕ) (Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁ ∧ ℓ₂ ≠ ℓ₁)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.2 (Finset.mem_singleton.mp hx1)
    rw [hpart_ℓ₂, Finset.sum_union hdisj_ℓ₂, Finset.sum_singleton, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    have hpart_a₂ : (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂) =
        (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ℓ₁ ∣ a₂) ∪
        (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂)) := by
      ext a₂; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj_a₂ : Disjoint
        ((dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ℓ₁ ∣ a₂))
        ((dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂ ∧ ¬ (ℓ₁ ∣ a₂))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.2 (Finset.mem_filter.mp hx1).2.2
    rw [hpart_a₂, Finset.sum_union hdisj_a₂]
  have hc1 := gcd_sum_case1 hb hN hA hAmp hn₁ ha₁
  have hc2 := gcd_sum_case2 hb hN hA hAmp hn₁ ha₁
  have hc3 := gcd_sum_case3 hb hN hA hAmp hn₁ ha₁
  have hadd :
      8 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A / ((b : ℝ) * N) +
      16 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A / ((b : ℝ) * N) +
      32 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A / ((b : ℝ) * N) =
      56 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) * (L : ℝ) * A / ((b : ℝ) * N) := by
    ring
  linarith only [hsplit, hc1, hc2, hc3, hadd]

theorem sumDb_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
        1 ≤ b → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
        IsAmpSet L Lset →
        Nat.Coprime b ϑ.natAbs →
        IsSquarefreeSupport b ϑ β →
        ‖sumDb b M N A Lset ϑ lam β ν‖ ≤
          C * ((2 * (b : ℝ) * (L : ℝ) * N * M * A) ^ ε) *
            (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
            (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
            (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N) + A * M / ((b : ℝ) * N) + M) := by
  set η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨Cdiv0, hCdiv0_pos, hdiv⟩ := divisor_bound η hη
  set Cdiv : ℝ := max 1 Cdiv0
  have hCdiv_ge1 : 1 ≤ Cdiv := le_max_left _ _
  have hCdiv_pos : 0 < Cdiv := by linarith only [hCdiv_ge1]
  have hdiv' : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cdiv * (n : ℝ) ^ η := fun n hn =>
    (hdiv n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  set Clog : ℝ := 1 / η + 1
  have hClog_ge1 : 1 ≤ Clog := by
    have h1 : 0 < 1 / η := by positivity
    dsimp only [Clog]; linarith only [h1]
  set C : ℝ := 1792 * Cdiv ^ 3 * Clog
  refine ⟨C, by positivity, ?_⟩
  intro b L M N A Lset ϑ lam β ν hb hM hN hA _hϑ hlam hAmp hcop_bϑ _hsupp
  have hL_pos : 1 ≤ L := hAmp.1
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hM_nn : 0 ≤ M := by linarith only [hM]
  have hN_nn : 0 ≤ N := by linarith only [hN]
  have hA_nn : 0 ≤ A := by linarith only [hA]
  set X : ℝ := 2 * (b : ℝ) * (L : ℝ) * N * M * A
  have hX_ge1 : 1 ≤ X := by
    have h1 : 1 ≤ (b : ℝ) * (L : ℝ) := one_le_mul_of_one_le_of_one_le hbR hLR
    have h2 : 1 ≤ (b : ℝ) * (L : ℝ) * N := one_le_mul_of_one_le_of_one_le h1 hN
    have h3 : 1 ≤ (b : ℝ) * (L : ℝ) * N * M := one_le_mul_of_one_le_of_one_le h2 hM
    have h4 : 1 ≤ (b : ℝ) * (L : ℝ) * N * M * A := one_le_mul_of_one_le_of_one_le h3 hA
    dsimp only [X]; linarith only [h4]
  have hX_pos : 0 < X := by linarith only [hX_ge1]
  have hX_pow4 : (X ^ η) ^ 4 = X ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    congr 1; dsimp only [η]; ring
  have hX_le1 : X ^ η ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [η]; linarith only [hε])
  have hX_le3 : (X ^ η) ^ 3 ≤ X ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [η]; linarith only [hε])
  have htau_X : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → ((Nat.divisors n).card : ℝ) ≤ Cdiv * X ^ η := by
    intro n hn hle
    exact (hdiv' n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) hle hη.le) hCdiv_pos.le)
  set Pfac : ℝ := 1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)
  have hPfac_ge1 : 1 ≤ Pfac := by
    dsimp only [Pfac]; have : 0 ≤ ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N) := by positivity
    linarith only [this]
  set Lset' := Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))
  set Nset' := (dyadic N).filter (fun n => Nat.Coprime n (b * ϑ.natAbs))
  set B : ℝ := C * (X ^ ε) * Pfac * (L : ℝ) *
    (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N) + A * M / ((b : ℝ) * N) + M)
  have hinner_B : ∀ n₁ ∈ Nset', ∀ a₁ ∈ dyadic A,
      (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
        ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
        ∑ a₂ ∈ dyadic A, ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) ≤ B := by
    intro n₁ hn₁' a₁ ha₁
    obtain ⟨hn₁, hcop_n₁⟩ := Finset.mem_filter.mp hn₁'
    have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁
    have ha₁_pos : 1 ≤ a₁ := dyadic_pos ha₁
    have hn₁_le : (n₁ : ℝ) ≤ N := dyadic_le hN_nn hn₁
    have ha₁_le : (a₁ : ℝ) ≤ A := dyadic_le hA_nn ha₁
    have hsplit_eq :
        (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
          ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₂ ∈ dyadic A, ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) =
        (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
          ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂),
            ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) +
        (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
          ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
            ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ =>
        Finset.sum_congr rfl fun n₂ _ => ?_
      have hu : dyadic A = (dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂) ∪
          (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂) := by
        ext a₂; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      have hd : Disjoint ((dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂))
          ((dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂)) := by
        rw [Finset.disjoint_left]
        intro a₂ h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      conv_lhs => rw [hu]
      exact Finset.sum_union hd
    have hSeq :
        (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
          ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂),
            ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) ≤
        2 * Cdiv * (X ^ ε) * Pfac * (L : ℝ) * M := by
      have hℓ₁_bound : ∀ ℓ₁ ∈ Lset',
          (∑ ℓ₂ ∈ Lset',
            ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
            ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂),
              ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) ≤
          Cdiv * (X ^ η) * M := by
        intro ℓ₁ hℓ₁'
        have hℓ₁ : ℓ₁ ∈ Lset := (Finset.mem_filter.mp hℓ₁').1
        have hℓ₁_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ₁
        have hℓ₁_le : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hAmp.2 ℓ₁ hℓ₁).2.1
        have ha₁ℓ₁_le : ((a₁ * ℓ₁ : ℕ) : ℝ) ≤ X := by
          push_cast
          have h1 : (a₁ : ℝ) * (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) * A := by
            have := mul_le_mul ha₁_le hℓ₁_le (Nat.cast_nonneg ℓ₁) hA_nn
            linarith only [this]
          have h2 : 1 ≤ (b : ℝ) * N * M :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbR hN) hM
          have h3 : (2 * (L : ℝ) * A) * 1 ≤ (2 * (L : ℝ) * A) * ((b : ℝ) * N * M) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          dsimp only [X]; linarith only [h1, h3]
        have hsub : Lset'.filter (fun ℓ₂ => ℓ₂ ∣ a₁ * ℓ₁) ⊆ (a₁ * ℓ₁).divisors := fun ℓ₂ hℓ₂ =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hℓ₂).2, by positivity⟩
        calc ∑ ℓ₂ ∈ Lset',
              ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
              ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂),
                ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖
            ≤ ∑ ℓ₂ ∈ Lset', if ℓ₂ ∣ a₁ * ℓ₁ then M else 0 := by
              refine Finset.sum_le_sum fun ℓ₂ hℓ₂' => ?_
              have hℓ₂_pos : 1 ≤ ℓ₂ := isAmpSet_pos hAmp (Finset.mem_filter.mp hℓ₂').1
              by_cases hd : ℓ₂ ∣ a₁ * ℓ₁
              · rw [ite_eq_left hd]
                calc _ ≤ ∑ _n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
                          ∑ _a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂), M :=
                        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                          norm_mPhaseSum_trivial hM_nn
                  _ = ((Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂)).card : ℝ) *
                        (((dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂)).card : ℝ) * M := by
                      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
                  _ ≤ 1 * 1 * M :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul
                          (by exact_mod_cast card_filter_mul_eq_le_one Nset' (ℓ₁ * n₁) ℓ₂ hℓ₂_pos)
                          (by exact_mod_cast card_filter_mul_right_eq_le_one (dyadic A) (a₁ * ℓ₁) ℓ₂ hℓ₂_pos)
                          (Nat.cast_nonneg _) zero_le_one) hM_nn
                  _ = M := by ring
              · rw [ite_eq_right hd]
                have hempty : (dyadic A).filter (fun a₂ => a₁ * ℓ₁ = a₂ * ℓ₂) = ∅ :=
                  Finset.filter_eq_empty_iff.mpr fun a₂ _ heq => hd ⟨a₂, by rw [heq, mul_comm]⟩
                simp [hempty]
          _ = ((Lset'.filter (fun ℓ₂ => ℓ₂ ∣ a₁ * ℓ₁)).card : ℝ) * M := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Nat.divisors (a₁ * ℓ₁)).card : ℝ) * M :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hM_nn
          _ ≤ Cdiv * (X ^ η) * M :=
              mul_le_mul_of_nonneg_right (htau_X (a₁ * ℓ₁) (Nat.mul_pos ha₁_pos hℓ₁_pos) ha₁ℓ₁_le) hM_nn
      have hL'_card : (Lset'.card : ℝ) ≤ 2 * (L : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (isAmpSet_card_le hAmp)
      calc _ ≤ ∑ _ℓ₁ ∈ Lset', (Cdiv * (X ^ η) * M) := Finset.sum_le_sum hℓ₁_bound
        _ = (Lset'.card : ℝ) * (Cdiv * (X ^ η) * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (L : ℝ)) * (Cdiv * (X ^ η) * M) :=
            mul_le_mul_of_nonneg_right hL'_card (by positivity)
        _ = (2 * Cdiv * (L : ℝ) * M) * (X ^ η * 1) := by ring
        _ ≤ (2 * Cdiv * (L : ℝ) * M) * (X ^ ε * Pfac) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hX_le1 hPfac_ge1 zero_le_one (by positivity)) (by positivity)
        _ = 2 * Cdiv * (X ^ ε) * Pfac * (L : ℝ) * M := by ring
    have hSneq :
        (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
          ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
          ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
            ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) ≤
        32 * Pfac *
          (12 * Cdiv ^ 3 * Clog * (X ^ ε) * (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) +
           56 * Cdiv ^ 3 * (X ^ ε) * (L : ℝ) * (A * M / ((b : ℝ) * N))) := by
      have hstep_kl :
          (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
            ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
            ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
              ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) ≤
          32 * Pfac *
            ((∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
              ∑ _a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                  (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ)) +
             (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
              ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
                  (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                  (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ)))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ₁ hℓ₁' => ?_
        obtain ⟨hℓ₁, hcop_ℓ₁⟩ := Finset.mem_filter.mp hℓ₁'
        have hℓ₁_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ₁
        rw [← Finset.sum_add_distrib, Finset.mul_sum,
          Finset.sum_filter (s := Lset') (p := fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁)]
        refine Finset.sum_le_sum fun ℓ₂ hℓ₂' => ?_
        have hℓ₂_pos : 1 ≤ ℓ₂ := isAmpSet_pos hAmp (Finset.mem_filter.mp hℓ₂').1
        by_cases hd : ℓ₂ ∣ ℓ₁ * n₁
        · rw [ite_eq_left hd, ← Finset.sum_add_distrib, Finset.mul_sum]
          have hbound_n₂ : ∀ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
              (∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) ≤
              ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                32 * Pfac *
                  (3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                    (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ) +
                   ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
                    (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                    (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ))) := by
            intro n₂ hn₂f
            obtain ⟨hn₂', heq⟩ := Finset.mem_filter.mp hn₂f
            refine Finset.sum_le_sum fun a₂ ha₂f => ?_
            have hkl := norm_mPhaseSum_kloosterman hb hM hN hA hlam hℓ₁_pos hℓ₂_pos
              hn₁ (Finset.mem_filter.mp hn₂').1 ha₁ (Finset.mem_filter.mp ha₂f).1 heq
              hcop_bϑ hcop_ℓ₁.coprime_mul_left_right hcop_n₁.coprime_mul_left_right
            exact hkl.trans (le_of_eq (by ring))
          have hcard1 : ((Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂)).card : ℝ) ≤ 1 := by
            exact_mod_cast card_filter_mul_eq_le_one Nset' (ℓ₁ * n₁) ℓ₂ hℓ₂_pos
          have hrhs_nn : 0 ≤ ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
              32 * Pfac *
                (3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                  (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ) +
                 ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
                  (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                  (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ))) := by
            refine Finset.sum_nonneg fun a₂ _ => ?_
            have hγ_pos : 1 ≤ b * ℓ₁ * n₁ := Nat.mul_pos (Nat.mul_pos hb hℓ₁_pos) hn₁_pos
            have hlog_nn : 0 ≤ Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hγ_pos)
            positivity
          calc _ ≤ ((Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂)).card : ℝ) *
                    (∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                      32 * Pfac *
                        (3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                          (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ) +
                         ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
                          (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                          (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ)))) := by
                  rw [← nsmul_eq_mul, ← Finset.sum_const]
                  exact Finset.sum_le_sum hbound_n₂
            _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hcard1 hrhs_nn
            _ = _ := one_mul _
        · rw [ite_eq_right hd]
          have hempty : Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun n₂ _ heq => hd ⟨n₂, heq⟩
          simp [hempty]
      have hγ_le_X : ∀ ℓ₁ ∈ Lset', ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤ X := by
        intro ℓ₁ hℓ₁'
        have hℓ₁_le : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by
          exact_mod_cast (hAmp.2 ℓ₁ (Finset.mem_filter.mp hℓ₁').1).2.1
        push_cast
        have h1 : (b : ℝ) * (ℓ₁ : ℝ) * (n₁ : ℝ) ≤ 2 * (b : ℝ) * (L : ℝ) * N := by
          have h1a : (b : ℝ) * (ℓ₁ : ℝ) ≤ (b : ℝ) * (2 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hℓ₁_le (by positivity)
          have h1b := mul_le_mul h1a hn₁_le (Nat.cast_nonneg n₁) (by positivity)
          linarith only [h1b]
        have hMA : 1 ≤ M * A := one_le_mul_of_one_le_of_one_le hM hA
        have h2 : (2 * (b : ℝ) * (L : ℝ) * N) * 1 ≤ (2 * (b : ℝ) * (L : ℝ) * N) * (M * A) :=
          mul_le_mul_of_nonneg_left hMA (by positivity)
        dsimp only [X]; linarith only [h1, h2]
      have hSerr :
          (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
            ∑ _a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
              3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ)) ≤
          12 * Cdiv ^ 3 * Clog * (X ^ ε) * (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) := by
        have hℓ₁_err : ∀ ℓ₁ ∈ Lset',
            (∑ ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
              ∑ _a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                  (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ)) ≤
            6 * Cdiv ^ 3 * Clog * (X ^ ε) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) := by
          intro ℓ₁ hℓ₁'
          have hℓ₁ : ℓ₁ ∈ Lset := (Finset.mem_filter.mp hℓ₁').1
          have hℓ₁_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp hℓ₁
          have hℓ₁_le : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hAmp.2 ℓ₁ hℓ₁).2.1
          have hγ_pos : 1 ≤ b * ℓ₁ * n₁ := Nat.mul_pos (Nat.mul_pos hb hℓ₁_pos) hn₁_pos
          have hγ_le := hγ_le_X ℓ₁ hℓ₁'
          have hτγ : ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ≤ Cdiv * X ^ η :=
            htau_X (b * ℓ₁ * n₁) hγ_pos hγ_le
          have hlogγ : Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1 ≤ Clog * X ^ η := by
            have h1 := log_add_one_le_rpow hη (by exact_mod_cast hγ_pos : (1 : ℝ) ≤ ((b * ℓ₁ * n₁ : ℕ) : ℝ))
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hγ_le hη.le) (by positivity))
          have hsqrtγ : Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
              2 * Real.sqrt ((b : ℝ) * (L : ℝ) * N) := by
            have hle4 : ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤ 4 * ((b : ℝ) * (L : ℝ) * N) := by
              push_cast
              have h1a : (b : ℝ) * (ℓ₁ : ℝ) ≤ (b : ℝ) * (2 * (L : ℝ)) :=
                mul_le_mul_of_nonneg_left hℓ₁_le (by positivity)
              have h1b := mul_le_mul h1a hn₁_le (Nat.cast_nonneg n₁) (by positivity)
              have hnn : 0 ≤ (b : ℝ) * (L : ℝ) * N := by positivity
              linarith only [h1b, hnn]
            calc Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ)
                ≤ Real.sqrt (4 * ((b : ℝ) * (L : ℝ) * N)) := Real.sqrt_le_sqrt hle4
              _ = Real.sqrt 4 * Real.sqrt ((b : ℝ) * (L : ℝ) * N) := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt ((b : ℝ) * (L : ℝ) * N) := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hterm :
              3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) * Real.sqrt ((b * ℓ₁ * n₁ : ℕ) : ℝ) ≤
              6 * Cdiv ^ 2 * Clog * (X ^ η) ^ 3 * Real.sqrt ((b : ℝ) * (L : ℝ) * N) := by
            have hsq : ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 ≤ (Cdiv * X ^ η) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hτγ 2
            have hlog_nn : 0 ≤ Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1 := by
              have := Real.log_nonneg (by exact_mod_cast hγ_pos : (1 : ℝ) ≤ ((b * ℓ₁ * n₁ : ℕ) : ℝ))
              linarith only [this]
            have h12 : 3 * ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) ^ 2 *
                (Real.log ((b * ℓ₁ * n₁ : ℕ) : ℝ) + 1) ≤
                3 * (Cdiv * X ^ η) ^ 2 * (Clog * X ^ η) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hlogγ hlog_nn (by positivity)
            calc _ ≤ (3 * (Cdiv * X ^ η) ^ 2 * (Clog * X ^ η)) *
                      (2 * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) :=
                    mul_le_mul h12 hsqrtγ (Real.sqrt_nonneg _) (by positivity)
              _ = 6 * Cdiv ^ 2 * Clog * (X ^ η) ^ 3 * Real.sqrt ((b : ℝ) * (L : ℝ) * N) := by ring
          have hsub_ℓ₂ : Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁) ⊆ (ℓ₁ * n₁).divisors := fun ℓ₂ hℓ₂ =>
            Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hℓ₂).2, by positivity⟩
          have hℓ₁n₁_le : ((ℓ₁ * n₁ : ℕ) : ℝ) ≤ X := by
            have hle_γ : ℓ₁ * n₁ ≤ b * ℓ₁ * n₁ := by
              rw [show b * ℓ₁ * n₁ = b * (ℓ₁ * n₁) by ring]
              exact Nat.le_mul_of_pos_left _ hb
            exact (Nat.cast_le.mpr hle_γ).trans hγ_le
          have hcard_ℓ₂ : ((Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁)).card : ℝ) ≤ Cdiv * X ^ η :=
            (Nat.cast_le.mpr (Finset.card_le_card hsub_ℓ₂)).trans
              (htau_X (ℓ₁ * n₁) (Nat.mul_pos hℓ₁_pos hn₁_pos) hℓ₁n₁_le)
          calc _ ≤ ∑ _ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
                    A * (6 * Cdiv ^ 2 * Clog * (X ^ η) ^ 3 * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) := by
                  refine Finset.sum_le_sum fun ℓ₂ _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  have ha2_le : (((dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂)).card : ℝ) ≤ A :=
                    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (dyadic_card_le hA_nn)
                  exact mul_le_mul ha2_le hterm (by
                    have := Real.log_nonneg (by exact_mod_cast hγ_pos : (1 : ℝ) ≤ ((b * ℓ₁ * n₁ : ℕ) : ℝ))
                    positivity) hA_nn
            _ = ((Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁)).card : ℝ) *
                  (A * (6 * Cdiv ^ 2 * Clog * (X ^ η) ^ 3 * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Cdiv * X ^ η) *
                  (A * (6 * Cdiv ^ 2 * Clog * (X ^ η) ^ 3 * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) :=
                mul_le_mul_of_nonneg_right hcard_ℓ₂ (by positivity)
            _ = 6 * Cdiv ^ 3 * Clog * (X ^ η) ^ 4 * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) := by ring
            _ = 6 * Cdiv ^ 3 * Clog * (X ^ ε) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) := by
                rw [hX_pow4]
        have hL'_card : (Lset'.card : ℝ) ≤ 2 * (L : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (isAmpSet_card_le hAmp)
        calc _ ≤ ∑ _ℓ₁ ∈ Lset',
                  (6 * Cdiv ^ 3 * Clog * (X ^ ε) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) :=
                Finset.sum_le_sum hℓ₁_err
          _ = (Lset'.card : ℝ) *
                (6 * Cdiv ^ 3 * Clog * (X ^ ε) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (L : ℝ)) *
                (6 * Cdiv ^ 3 * Clog * (X ^ ε) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) :=
              mul_le_mul_of_nonneg_right hL'_card (by positivity)
          _ = 12 * Cdiv ^ 3 * Clog * (X ^ ε) * (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) := by
              ring
      have hSmain :
          (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
            ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
              ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
                (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ))) ≤
          56 * Cdiv ^ 3 * (X ^ ε) * (L : ℝ) * (A * M / ((b : ℝ) * N)) := by
        have h1 :
            (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
              ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
                  (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                  (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ))) ≤
            (Cdiv * X ^ η * M) *
              (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
                ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                  (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
                    ((b * ℓ₁ * n₁ : ℕ) : ℝ)) := by
          have hsubL : Lset' ⊆ Lset := Finset.filter_subset _ _
          have ha :
              (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
                ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                  ((Nat.divisors (b * ℓ₁ * n₁)).card : ℝ) *
                    (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                    (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ))) ≤
              (Cdiv * X ^ η * M) *
                (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁),
                  ∑ a₂ ∈ (dyadic A).filter (fun a₂ => a₁ * ℓ₁ ≠ a₂ * ℓ₂),
                    (Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
                      ((b * ℓ₁ * n₁ : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ℓ₁ hℓ₁' => ?_
            have hℓ₁_pos : 1 ≤ ℓ₁ := isAmpSet_pos hAmp (Finset.mem_filter.mp hℓ₁').1
            have hγ_pos : 1 ≤ b * ℓ₁ * n₁ := Nat.mul_pos (Nat.mul_pos hb hℓ₁_pos) hn₁_pos
            have hτγ := htau_X (b * ℓ₁ * n₁) hγ_pos (hγ_le_X ℓ₁ hℓ₁')
            rw [Finset.mul_sum]
            have hsub2 : Lset'.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁) ⊆ Lset.filter (fun ℓ₂ => ℓ₂ ∣ ℓ₁ * n₁) :=
              Finset.filter_subset_filter _ hsubL
            refine (Finset.sum_le_sum fun ℓ₂ _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ =>
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a₂ _ => ?_
            have hrew :
                (Cdiv * X ^ η * M) *
                  ((Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) /
                    ((b * ℓ₁ * n₁ : ℕ) : ℝ)) =
                (Cdiv * X ^ η) *
                  ((Nat.gcd ((a₁ : ℤ) * (ℓ₁ : ℤ) - (a₂ : ℤ) * (ℓ₂ : ℤ)).natAbs (b * ℓ₁ * n₁) : ℝ) *
                    (M / ((b * ℓ₁ * n₁ : ℕ) : ℝ))) := by ring
            rw [hrew, mul_assoc]
            exact mul_le_mul_of_nonneg_right hτγ (by positivity)
          exact ha.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsubL fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity))
        have hbn₁_le : ((b * n₁ : ℕ) : ℝ) ≤ X := by
          push_cast
          have h1a : (b : ℝ) * (n₁ : ℝ) ≤ (b : ℝ) * N :=
            mul_le_mul_of_nonneg_left hn₁_le (by positivity)
          have h2 : 1 ≤ 2 * (L : ℝ) * M * A := by
            have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hLR hM) hA
            linarith only [this]
          have h3 : ((b : ℝ) * N) * 1 ≤ ((b : ℝ) * N) * (2 * (L : ℝ) * M * A) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          dsimp only [X]; linarith only [h1a, h3]
        have hn₁_leX : (n₁ : ℝ) ≤ X :=
          (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n₁ hb)).trans hbn₁_le
        have hτn₁ := htau_X n₁ hn₁_pos hn₁_leX
        have hτbn₁ := htau_X (b * n₁) (Nat.mul_pos hb hn₁_pos) hbn₁_le
        have hgcd := gcd_sum_total hb hN hA hAmp hn₁ ha₁
        calc _ ≤ (Cdiv * X ^ η * M) *
                  (56 * ((Nat.divisors n₁).card : ℝ) * ((Nat.divisors (b * n₁)).card : ℝ) *
                    (L : ℝ) * A / ((b : ℝ) * N)) :=
                h1.trans (mul_le_mul_of_nonneg_left hgcd (by positivity))
          _ ≤ (Cdiv * X ^ η * M) *
                (56 * (Cdiv * X ^ η) * (Cdiv * X ^ η) * (L : ℝ) * A / ((b : ℝ) * N)) := by
              gcongr
          _ = 56 * Cdiv ^ 3 * (X ^ η) ^ 3 * (L : ℝ) * (A * M / ((b : ℝ) * N)) := by ring
          _ ≤ 56 * Cdiv ^ 3 * (X ^ ε) * (L : ℝ) * (A * M / ((b : ℝ) * N)) := by
              gcongr
      exact hstep_kl.trans (mul_le_mul_of_nonneg_left (add_le_add hSerr hSmain) (by positivity))
    have hC1 : 2 * Cdiv ≤ C := by
      dsimp only [C]
      have hsq : Cdiv ≤ Cdiv ^ 2 := by nlinarith only [hCdiv_ge1]
      have h1 : Cdiv ≤ Cdiv ^ 3 := by nlinarith only [hCdiv_ge1, hsq]
      have h2 : Cdiv ^ 3 ≤ Cdiv ^ 3 * Clog := by nlinarith only [hClog_ge1, hCdiv_ge1, h1]
      linarith only [h1, h2, hCdiv_ge1]
    have hC2 : 384 * Cdiv ^ 3 * Clog ≤ C := by
      dsimp only [C]
      have : 0 ≤ Cdiv ^ 3 * Clog := by positivity
      linarith only [this]
    have hC3 : 1792 * Cdiv ^ 3 ≤ C := by
      dsimp only [C]
      have : 0 ≤ Cdiv ^ 3 := by positivity
      nlinarith only [hClog_ge1, this]
    have hT1_nn : 0 ≤ (X ^ ε) * Pfac * (L : ℝ) * M := by positivity
    have hT2_nn : 0 ≤ (X ^ ε) * Pfac * (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) := by positivity
    have hT3_nn : 0 ≤ (X ^ ε) * Pfac * (L : ℝ) * (A * M / ((b : ℝ) * N)) := by positivity
    have hB1 : 2 * Cdiv * (X ^ ε) * Pfac * (L : ℝ) * M ≤ C * ((X ^ ε) * Pfac * (L : ℝ) * M) := by
      have := mul_le_mul_of_nonneg_right hC1 hT1_nn; linarith only [this]
    have hB2 : 32 * Pfac * (12 * Cdiv ^ 3 * Clog * (X ^ ε) * (L : ℝ) *
        (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) ≤
        C * ((X ^ ε) * Pfac * (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) := by
      have := mul_le_mul_of_nonneg_right hC2 hT2_nn; linarith only [this]
    have hB3 : 32 * Pfac * (56 * Cdiv ^ 3 * (X ^ ε) * (L : ℝ) * (A * M / ((b : ℝ) * N))) ≤
        C * ((X ^ ε) * Pfac * (L : ℝ) * (A * M / ((b : ℝ) * N))) := by
      have := mul_le_mul_of_nonneg_right hC3 hT3_nn; linarith only [this]
    have hB_exp : B =
        C * ((X ^ ε) * Pfac * (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N))) +
        C * ((X ^ ε) * Pfac * (L : ℝ) * (A * M / ((b : ℝ) * N))) +
        C * ((X ^ ε) * Pfac * (L : ℝ) * M) := by
      dsimp only [B]; ring
    linarith only [hsplit_eq, hSeq, hSneq, hB1, hB2, hB3, hB_exp]
  have hB_nn : 0 ≤ B := by positivity
  calc ‖sumDb b M N A Lset ϑ lam β ν‖
      ≤ ∑ n₁ ∈ Nset', ∑ a₁ ∈ dyadic A, ‖β n₁‖ ^ 2 * ‖ν a₁‖ ^ 2 *
          (∑ ℓ₁ ∈ Lset', ∑ ℓ₂ ∈ Lset',
            ∑ n₂ ∈ Nset'.filter (fun n₂ => ℓ₁ * n₁ = ℓ₂ * n₂),
            ∑ a₂ ∈ dyadic A, ‖mPhaseSum b M ℓ₁ n₁ n₂ a₁ a₂ ϑ lam‖) :=
        norm_sumDb_le_weighted_inner b M N A Lset ϑ lam β ν
    _ ≤ ∑ n₁ ∈ Nset', ∑ a₁ ∈ dyadic A, ‖β n₁‖ ^ 2 * ‖ν a₁‖ ^ 2 * B :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun a₁ ha₁ =>
          mul_le_mul_of_nonneg_left (hinner_B n₁ hn₁ a₁ ha₁) (by positivity)
    _ ≤ ∑ n₁ ∈ dyadic N, ∑ a₁ ∈ dyadic A, ‖β n₁‖ ^ 2 * ‖ν a₁‖ ^ 2 * B :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity
    _ = (∑ n₁ ∈ dyadic N, ‖β n₁‖ ^ 2) * (∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2) * B := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * B := by
        rw [l2Norm_sq, l2Norm_sq]
    _ = C * (X ^ ε) * Pfac * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
          (L : ℝ) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N) + A * M / ((b : ℝ) * N) + M) := by
        dsimp only [B]; ring

end BettinChandee
