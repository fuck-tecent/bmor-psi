import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace KcT111

open Finset Filter

private noncomputable def bd_theta (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private lemma bd_theta_input (y : ℝ) (hy : (73.2 : ℝ) ≤ y) : |bd_theta y - y| ≤
    Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y := by
  have hz (z : ℂ) (hz : 1 / 2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    intro h0
    have hre := riemannHypothesis z h0 (by
      rintro ⟨n, rfl⟩
      have hr : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [hr] at hz
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith) hz₁
    linarith
  let ψ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
  have hψ : |ψ - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hz y hy
  have hpow := Conjectures.Goldbach.ExplicitPsiSubTheta y (by linarith)
  change 0 ≤ ψ - bd_theta y ∧ ψ - bd_theta y ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y at hpow
  have hgap : |bd_theta y - ψ| ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
    rw [abs_of_nonpos (show bd_theta y - ψ ≤ 0 by linarith [hpow.1])]
    linarith only [hpow.2]
  exact (abs_sub_le (bd_theta y) ψ y).trans (by linarith only [hgap, hψ])

private lemma bd_eventually_theta_error :
    ∃ T : ℝ, 100 ≤ T ∧ ∀ y : ℝ, T ≤ y → |bd_theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
  have hlog : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ 2 ≤ (1 / 10 : ℝ) * y ^ (1 / 4 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 10), eventually_ge_atTop (1 : ℝ)] with y hy h1
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log y)),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] using hy
  have ht : ∀ᶠ y : ℝ in atTop, (100 : ℝ) ≤ y ∧ |bd_theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
    filter_upwards [hlog, eventually_ge_atTop (100 : ℝ)] with y hpow h100
    have h73 : (73.2 : ℝ) ≤ y := by linarith
    have h1 : 1 ≤ y := by linarith
    have hy : 0 < y := by linarith
    have hL : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy]
      have := Real.exp_one_lt_d9
      linarith
    have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
    have hLy : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      norm_num at h; exact h
    have h13 : y ^ (1 / 3 : ℝ) ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    let J := Real.sqrt y * (Real.log y) ^ 2
    have hb₁ : J / (8 * Real.pi) ≤ J := div_le_self (by dsimp [J]; positivity) hpi
    have hb₂ : Real.log 4 * Real.sqrt y ≤ 3 * J := by
      exact mul_le_mul hlog4 (le_mul_of_one_le_right (Real.sqrt_nonneg _) hL2)
        (Real.sqrt_nonneg _) (by norm_num)
    have hb₃ : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * J := by
      dsimp [J]
      calc 2 * y ^ (1 / 3 : ℝ) * Real.log y = 2 * (y ^ (1 / 3 : ℝ) * Real.log y) := by ring
        _ ≤ 2 * (Real.sqrt y * (Real.log y) ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul h13 hLy (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
    have hle : 6 * J ≤ y ^ (3 / 4 : ℝ) := by
      calc 6 * J ≤ 10 * J := mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [J]; positivity)
        _ = Real.sqrt y * (10 * (Real.log y) ^ 2) := by dsimp [J]; ring
        _ ≤ Real.sqrt y * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = y ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    refine ⟨h100, (bd_theta_input y h73).trans ?_⟩
    dsimp [J] at hb₁ hb₂ hb₃ hle
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp ht
  exact ⟨max 100 T, le_max_left _ _, fun y hy => (hT y ((le_max_right _ _).trans hy)).2⟩

lemma bd_band_card_lower : ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ y : ℝ, T₀ ≤ y →
    ∃ Pf : Finset ℕ, (∀ p ∈ Pf, Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2) ∧
    y ^ 2 ≤ 2 * Real.log (y ^ 2) * (Pf.card : ℝ) := by
  obtain ⟨T, hT100, hTheta⟩ := bd_eventually_theta_error
  refine ⟨max T 100, le_max_right _ _, ?_⟩
  intro y hy
  let Pf := (Finset.Icc 1 (Nat.ceil (y ^ 2))).filter
    (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2)
  have hyT : T ≤ y := le_trans (le_max_left _ _) hy
  have hy100 : 100 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy2T : T ≤ y ^ 2 := by nlinarith
  have hth1 := hTheta y hyT
  have hth2 := hTheta (y ^ 2) hy2T
  have hsub : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by nlinarith))⟩, hp.2⟩
  have hPf_eq : Pf = (Finset.Icc 1 ⌊y ^ 2⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [Pf, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpP, hlo, hhi⟩
      refine ⟨⟨⟨hp1, Nat.le_floor hhi⟩, hpP⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      exact not_le.mpr hlo ((Nat.le_floor_iff hy0.le).mp hle)
    · rintro ⟨⟨⟨hp1, hle2⟩, hpP⟩, hnot⟩
      have hhi : (p : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff (by positivity)).mp hle2
      have hlo : y < (p : ℝ) := by
        by_contra h
        push Not at h
        exact hnot ⟨⟨hp1, Nat.le_floor h⟩, hpP⟩
      refine ⟨⟨hp1, ?_⟩, hpP, hlo, hhi⟩
      exact_mod_cast hhi.trans (Nat.le_ceil _)
  have hsum_eq : ∑ p ∈ Pf, Real.log (p : ℝ) = bd_theta (y ^ 2) - bd_theta y := by
    unfold bd_theta
    rw [hPf_eq]
    linarith [Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub]
  have hsum_le : ∑ p ∈ Pf, Real.log (p : ℝ) ≤ (Pf.card : ℝ) * Real.log (y ^ 2) := by
    calc ∑ p ∈ Pf, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Pf, Real.log (y ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h := (mem_filter.mp hp).2
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h.1.pos
          exact Real.log_le_log hp0 h.2.2
      _ = (Pf.card : ℝ) * Real.log (y ^ 2) := by simp
  have hy34_le : y ^ (3 / 4 : ℝ) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hy2_34_le : (y ^ 2) ^ (3 / 4 : ℝ) ≤ y ^ 2 / 4 := by
    have heq : (y ^ 2) ^ (3 / 4 : ℝ) = y ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
      congr 1; push_cast; norm_num
    rw [heq]
    have hsqrt : 4 ≤ y ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have : Real.sqrt (16 : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
      have h4 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hmul : 4 * y ^ (3 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hy0.le _)
    have hadd : y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) = y ^ 2 := by
      rw [← Real.rpow_add hy0, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by push_cast; norm_num, Real.rpow_natCast]
    linarith
  have hdiff_ge : y ^ 2 / 2 ≤ bd_theta (y ^ 2) - bd_theta y := by
    have h1 := (abs_le.mp hth1).2
    have h2 := (abs_le.mp hth2).1
    nlinarith
  exact ⟨Pf, fun p hp => (mem_filter.mp hp).2, by linarith⟩

lemma bd_excl (y : ℝ) (hy : 1 ≤ y) (M : ℕ) (hM : 0 < M) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ y < (p : ℝ) ∧ p ∣ M) :
    (Q.card : ℝ) * Real.log y ≤ Real.log (M : ℝ) := by
  have hdvd : ∏ p ∈ Q, p ∣ M :=
    Finset.prod_primes_dvd M (fun a ha => (hQ a ha).1.prime) (fun a ha => (hQ a ha).2.2)
  have hle : ∏ p ∈ Q, p ≤ M := Nat.le_of_dvd hM hdvd
  have hpow : y ^ Q.card ≤ ((∏ p ∈ Q, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun p hp => (hQ p hp).2.1.le)
  have hle' : ((∏ p ∈ Q, p : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
  have hyM : y ^ Q.card ≤ (M : ℝ) := hpow.trans hle'
  have h := Real.log_le_log (by positivity) hyM
  rwa [Real.log_pow] at h

theorem band_lower_excl : ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ y : ℝ, T₀ ≤ y → ∀ M : ℕ, 0 < M →
    Real.log (M : ℝ) ≤ y → ∀ P : Finset ℕ,
    (∀ p : ℕ, p ∈ P ↔ (Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2 ∧ ¬ (p ∣ M))) →
    y ^ 2 ≤ 4 * Real.log (y ^ 2) * (P.card : ℝ) := by
  classical
  obtain ⟨T, hT, hband⟩ := bd_band_card_lower
  refine ⟨T, hT, ?_⟩
  intro y hy M hM hlogM P hP
  have hy100 : 100 ≤ y := hT.trans hy
  obtain ⟨Pf, hPfmem, h0⟩ := hband y hy
  set Q := Pf.filter (fun p => p ∣ M) with hQdef
  have hsub : Pf ⊆ P ∪ Q := by
    intro p hp
    rcases hPfmem p hp with ⟨hpp, hlo, hhi⟩
    by_cases hd : p ∣ M
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hd⟩)
    · exact Finset.mem_union_left _ ((hP p).mpr ⟨hpp, hlo, hhi, hd⟩)
  have hcard : (Pf.card : ℝ) ≤ (P.card : ℝ) + (Q.card : ℝ) := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le P Q)
    exact_mod_cast h
  have hQ := bd_excl y (by linarith) M hM Q (fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hp1, hd⟩
    exact ⟨(hPfmem p hp1).1, (hPfmem p hp1).2.1, hd⟩)
  have hL : Real.log (y ^ 2) = 2 * Real.log y := by
    rw [Real.log_pow]; push_cast; ring
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hQy : (Q.card : ℝ) * Real.log y ≤ y := hQ.trans hlogM
  have h1 : 4 * Real.log y * (Pf.card : ℝ) ≤ 4 * Real.log y * ((P.card : ℝ) + (Q.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hcard (by positivity)
  have h8 : 8 * y ≤ y ^ 2 := by nlinarith
  rw [hL] at h0 ⊢
  nlinarith

end KcT111
