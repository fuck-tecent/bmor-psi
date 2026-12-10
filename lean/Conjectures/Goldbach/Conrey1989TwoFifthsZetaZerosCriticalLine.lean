import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine.PrimeMoment
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine.ZeroDensityMainTerm

/-!
# Conrey (1989): More than two fifths of the zeros of ζ(s) lie on the critical line

Combines the positive-definite smooth autocorrelation kernel (`SmoothRamp`, `SmoothFourier`),
the smoothed explicit formula (`ZeroSumIdentity`), Littlewood's error bound and finite Abel
summation (`ZeroDensityMainTerm`), and the Montgomery–Vaughan / Schoenfeld prime second-moment
bounds (`PrimeMoment`) with Cauchy–Schwarz on critical-line zero multiplicities.
-/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Conrey1989

lemma finset_sq_sum_ge_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s, (f x) ^ 2) ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith

lemma finset_cauchy_schwarz_count {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

lemma continuous_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ x ∈ s, Continuous (f x)) :
    Continuous (fun t : ℝ => ∑ x ∈ s, f x t) := by
  classical
  exact Finset.induction_on s (by simp; exact continuous_const)
    (fun a s' ha ih hsub => by
      simp_rw [Finset.sum_insert ha]
      exact (hsub a (Finset.mem_insert_self a s')).add
        (ih fun b hb => hsub b (Finset.mem_insert_of_mem hb))) hf

lemma intervalIntegral_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume a b) :
    (∫ t in a..b, ∑ x ∈ s, f x t) = ∑ x ∈ s, ∫ t in a..b, f x t := by
  classical
  exact Finset.induction_on s (by simp)
    (fun x s' hx ih hsub => by
      simp_rw [Finset.sum_insert hx]
      have hs : IntervalIntegrable (fun t : ℝ => ∑ y ∈ s', f y t) volume a b := by
        have h1 := IntervalIntegrable.sum s' fun b hb => hsub b (Finset.mem_insert_of_mem hb)
        have hfn : (∑ y ∈ s', f y) = (fun t : ℝ => ∑ y ∈ s', f y t) := by ext t; simp
        rwa [hfn] at h1
      rw [intervalIntegral.integral_add (hsub x (Finset.mem_insert_self x s')) hs,
        ih fun y hy => hsub y (Finset.mem_insert_of_mem hy)]) hf

lemma integral_sq_hatG_shift_ge {L₀ T γ : ℝ} (hL : 4 ≤ L₀) (hT : 4 ≤ T)
    (hγ1 : Real.sqrt T + 1 ≤ γ) (hγ2 : γ ≤ T - 1) :
    (4 * Real.pi / 3) * L₀ - 8 * Real.pi - 32 / (3 * L₀ ^ 2) ≤
      ∫ t in Real.sqrt T..T, (hatG L₀ (γ - t)) ^ 2 := by
  have hLpos : 0 < L₀ := by linarith
  have hcont : Continuous (fun t : ℝ => (hatG L₀ (γ - t)) ^ 2) :=
    ((continuous_hatG hLpos.le).comp (continuous_const.sub continuous_id)).pow 2
  have hle1 : Real.sqrt T ≤ γ - 1 := by linarith
  have hle2 : γ - 1 ≤ γ + 1 := by linarith
  have hle3 : γ + 1 ≤ T := by linarith
  have hsplit : ∫ t in (γ - 1)..(γ + 1), (hatG L₀ (γ - t)) ^ 2 ≤
      ∫ t in Real.sqrt T..T, (hatG L₀ (γ - t)) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (Real.sqrt T) (γ - 1)) (hcont.intervalIntegrable (γ - 1) T),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (γ - 1) (γ + 1)) (hcont.intervalIntegrable (γ + 1) T)]
    have h1 : 0 ≤ ∫ t in Real.sqrt T..(γ - 1), (hatG L₀ (γ - t)) ^ 2 :=
      intervalIntegral.integral_nonneg hle1 fun _ _ => sq_nonneg _
    have h3 : 0 ≤ ∫ t in (γ + 1)..T, (hatG L₀ (γ - t)) ^ 2 :=
      intervalIntegral.integral_nonneg hle3 fun _ _ => sq_nonneg _
    linarith
  have hsub : ∫ t in (γ - 1)..(γ + 1), (hatG L₀ (γ - t)) ^ 2 =
      ∫ v in (-1 : ℝ)..1, (hatG L₀ v) ^ 2 := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun v : ℝ => (hatG L₀ v) ^ 2) γ
      (a := γ - 1) (b := γ + 1)
    have ha : γ - (γ + 1) = -1 := by ring
    have hb : γ - (γ - 1) = 1 := by ring
    rw [ha, hb] at h1
    exact h1
  rw [hsub] at hsplit
  exact (hatG_sq_integral_Icc_ge hL).trans hsplit

lemma nat_card_critical_zeros_ge_finset_card {T : ℝ} (hT : 3 ≤ T)
    {Z : Finset ℂ} (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0)
    {Zmid : Finset ℂ} (hsub : Zmid ⊆ Z) :
    (Zmid.card : ℝ) ≤ (Nat.card {t : ℝ // 0 < t ∧ t ≤ T ∧
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} : ℝ) := by
  have hfin : Finite {t : ℝ // 0 < t ∧ t ≤ T ∧ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} := by
    let f : {t : ℝ // 0 < t ∧ t ≤ T ∧ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} →
        {s : ℂ // s ∈ Z} := fun t => ⟨(1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I, by
      rw [hZ]
      refine ⟨by simp, by simp; norm_num, by simp [t.2.1], by simp [t.2.2.1], t.2.2.2⟩⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have him := congr_arg (fun x : {s : ℂ // s ∈ Z} => x.1.im) hab
      simp [f] at him
      exact Subtype.ext him
    exact Finite.of_injective f hinj
  let g : {s : ℂ // s ∈ Zmid} →
      {t : ℝ // 0 < t ∧ t ≤ T ∧ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} := fun s =>
    ⟨s.1.im, by
      have hm := (hZ s.1).mp (hsub s.2)
      have hre : s.1.re = 1 / 2 := zeta_re_eq_half_of_mem_strip ⟨hm.1, hm.2.1⟩ hm.2.2.2.2
      have hseq : (1 / 2 : ℂ) + (s.1.im : ℂ) * Complex.I = s.1 := by
        apply Complex.ext <;> simp [hre]
      rw [hseq]
      exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have him : a.1.im = b.1.im := congr_arg Subtype.val hab
    have hma := (hZ a.1).mp (hsub a.2)
    have hmb := (hZ b.1).mp (hsub b.2)
    have hrea : a.1.re = 1 / 2 := zeta_re_eq_half_of_mem_strip ⟨hma.1, hma.2.1⟩ hma.2.2.2.2
    have hreb : b.1.re = 1 / 2 := zeta_re_eq_half_of_mem_strip ⟨hmb.1, hmb.2.1⟩ hmb.2.2.2.2
    exact Subtype.ext (Complex.ext (by linarith) him)
  have hcard : Nat.card {s : ℂ // s ∈ Zmid} ≤
      Nat.card {t : ℝ // 0 < t ∧ t ≤ T ∧ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} :=
    Nat.card_le_card_of_injective g hginj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact_mod_cast hcard

set_option maxHeartbeats 800000 in
lemma exists_conrey_threshold (C_A C₁ C₂ : ℝ) (hCA : 0 ≤ C_A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ T0 : ℝ, max 100 (Real.exp 100) ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T →
      let L := Real.log T
      let L₀ := (4 / 5 : ℝ) * L
      let E := C_A * (L / Real.log L) + 120 * Real.exp (L₀ / 2) / Real.sqrt T + 10
      E ≤ (1 / 1000 : ℝ) * L ∧
      (101 / 100 : ℝ) * (16 * Real.exp (L₀ / 2) * L + C₁ * T + C₂ * L₀ * Real.exp L₀) ≤
        (1 / 1000 : ℝ) * T * L ^ 2 ∧
      (158 / 150 : ℝ) * Real.pi * L ≤ (4 * Real.pi / 3) * L₀ - 8 * Real.pi - 32 / (3 * L₀ ^ 2) ∧
      (998 / 1000 : ℝ) * (T * L / (2 * Real.pi)) ≤ Mzeta T ∧
      (998 / 1000 : ℝ) * Mzeta T ≤ Nzeta (T - 1) - Nzeta (Real.sqrt T + 1) := by
  have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hll_top : Tendsto (fun T : ℝ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have h1 : ∀ᶠ T : ℝ in atTop, C_A / Real.log (Real.log T) ≤ 1 / 3000 := by
    have ht : Tendsto (fun T : ℝ => C_A / Real.log (Real.log T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hll_top
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3000))).mono fun _ h => h.le
  have h2 : ∀ᶠ T : ℝ in atTop, 120 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / Real.sqrt T ≤ 1 := by
    have ht : Tendsto (fun T : ℝ => 120 * T ^ (-1 / 10 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul (120 : ℝ)
      rw [mul_zero] at h
      exact h.congr fun x => by congr 2; norm_num
    refine ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and (eventually_ge_atTop (1 : ℝ))).mono ?_
    rintro T ⟨hT1, hTge1⟩
    have hTpos : 0 < T := by linarith
    have heq : 120 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / Real.sqrt T = 120 * T ^ (-1 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (4 / 5 : ℝ) * Real.log T / 2 = Real.log T * (2 / 5 : ℝ) by ring,
        ← Real.rpow_def_of_pos hTpos, mul_div_assoc, ← Real.rpow_sub hTpos]
      norm_num
    rw [heq]; exact hT1.le
  have h3 : ∀ᶠ T : ℝ in atTop, 11 / Real.log T ≤ 1 / 3000 := by
    have ht : Tendsto (fun T : ℝ => (11 : ℝ) / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3000))).mono fun _ h => h.le
  have h4 : ∀ᶠ T : ℝ in atTop,
      (101 / 100 : ℝ) * (16 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) * Real.log T +
        C₁ * T + C₂ * ((4 / 5 : ℝ) * Real.log T) * Real.exp ((4 / 5 : ℝ) * Real.log T)) ≤
      (1 / 1000 : ℝ) * T * (Real.log T) ^ 2 := by
    have ha : ∀ᶠ T : ℝ in atTop, 16 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / (T * Real.log T) ≤ 1 / 10000 := by
      have ht : Tendsto (fun T : ℝ => 16 * T ^ (-3 / 5 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)).const_mul (16 : ℝ)
        rw [mul_zero] at h
        exact h.congr fun x => by congr 2; norm_num
      refine ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))).and
        (eventually_ge_atTop (Real.exp 10))).mono ?_
      rintro T ⟨hT1, hTge⟩
      have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hTge
      have hl1 : 1 ≤ Real.log T := by
        calc (1 : ℝ) ≤ 10 := by norm_num
          _ = Real.log (Real.exp 10) := (Real.log_exp 10).symm
          _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 10) hTge
      have heq : 16 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / T = 16 * T ^ (-3 / 5 : ℝ) := by
        rw [show (4 / 5 : ℝ) * Real.log T / 2 = Real.log T * (2 / 5 : ℝ) by ring,
          ← Real.rpow_def_of_pos hTpos, mul_div_assoc, ← Real.rpow_sub_one hTpos.ne']
        norm_num
      calc 16 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / (T * Real.log T)
          = (16 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / T) / Real.log T := (div_div _ _ _).symm
        _ ≤ 16 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / T := div_le_self (by positivity) hl1
        _ = 16 * T ^ (-3 / 5 : ℝ) := heq
        _ ≤ 1 / 10000 := hT1.le
    have hb : ∀ᶠ T : ℝ in atTop, C₁ / (Real.log T) ^ 2 ≤ 1 / 10000 := by
      have ht : Tendsto (fun T : ℝ => C₁ / (Real.log T) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog_top)
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))).mono fun _ h => h.le
    have hc : ∀ᶠ T : ℝ in atTop, C₂ * Real.exp ((4 / 5 : ℝ) * Real.log T) / T ≤ 1 / 10000 := by
      have ht : Tendsto (fun T : ℝ => C₂ * T ^ (-1 / 5 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul C₂
        rw [mul_zero] at h
        exact h.congr fun x => by congr 2; norm_num
      refine ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))).and (eventually_ge_atTop (1 : ℝ))).mono ?_
      rintro T ⟨hT1, hTge⟩
      have hTpos : 0 < T := by linarith
      have heq : C₂ * Real.exp ((4 / 5 : ℝ) * Real.log T) / T = C₂ * T ^ (-1 / 5 : ℝ) := by
        rw [mul_comm (4 / 5 : ℝ) (Real.log T), ← Real.rpow_def_of_pos hTpos, mul_div_assoc,
          ← Real.rpow_sub_one hTpos.ne']
        norm_num
      rw [heq]; exact hT1.le
    refine ((ha.and (hb.and hc)).and (eventually_ge_atTop (Real.exp 10))).mono ?_
    rintro T ⟨⟨haT, hbT, hcT⟩, hTge⟩
    have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hTge
    have hlpos : 0 < Real.log T := by
      have : 10 ≤ Real.log T := (Real.log_exp 10).symm.trans_le (Real.log_le_log (Real.exp_pos 10) hTge)
      linarith
    have h1' : 16 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) * Real.log T ≤ (1 / 10000 : ℝ) * T * (Real.log T) ^ 2 := by
      have hm := (div_le_iff₀ (by positivity : 0 < T * Real.log T)).mp haT
      nlinarith
    have h2' : C₁ * T ≤ (1 / 10000 : ℝ) * T * (Real.log T) ^ 2 := by
      have hm := (div_le_iff₀ (by positivity : 0 < (Real.log T) ^ 2)).mp hbT
      nlinarith
    have h3' : C₂ * ((4 / 5 : ℝ) * Real.log T) * Real.exp ((4 / 5 : ℝ) * Real.log T) ≤
        (1 / 10000 : ℝ) * T * (Real.log T) ^ 2 := by
      have hm := (div_le_iff₀ hTpos).mp hcT
      have hl1 : 1 ≤ Real.log T := by
        have : 10 ≤ Real.log T := (Real.log_exp 10).symm.trans_le (Real.log_le_log (Real.exp_pos 10) hTge)
        linarith
      have hnn : 0 ≤ C₂ * Real.exp ((4 / 5 : ℝ) * Real.log T) := by positivity
      calc C₂ * ((4 / 5 : ℝ) * Real.log T) * Real.exp ((4 / 5 : ℝ) * Real.log T)
          = (4 / 5 : ℝ) * (C₂ * Real.exp ((4 / 5 : ℝ) * Real.log T)) * Real.log T := by ring
        _ ≤ 1 * ((1 / 10000 : ℝ) * T) * Real.log T := by nlinarith
        _ ≤ (1 / 10000 : ℝ) * T * (Real.log T) ^ 2 := by
            have hll : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
            nlinarith
    nlinarith
  have h5 : ∀ᶠ T : ℝ in atTop,
      (158 / 150 : ℝ) * Real.pi * Real.log T ≤
        (4 * Real.pi / 3) * ((4 / 5 : ℝ) * Real.log T) - 8 * Real.pi - 32 / (3 * ((4 / 5 : ℝ) * Real.log T) ^ 2) := by
    refine (eventually_ge_atTop (Real.exp 1000)).mono fun T hTge => ?_
    have hl : 1000 ≤ Real.log T := (Real.log_exp 1000).symm.trans_le (Real.log_le_log (Real.exp_pos 1000) hTge)
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hinv : 32 / (3 * ((4 / 5 : ℝ) * Real.log T) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have h6 : ∀ᶠ T : ℝ in atTop, (998 / 1000 : ℝ) * (T * Real.log T / (2 * Real.pi)) ≤ Mzeta T := by
    refine (eventually_ge_atTop (Real.exp 5000)).mono fun T hTge => ?_
    have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 5000) hTge
    have hl : 5000 ≤ Real.log T := (Real.log_exp 5000).symm.trans_le (Real.log_le_log (Real.exp_pos 5000) hTge)
    unfold Mzeta
    rw [Real.log_div hTpos.ne' (by positivity)]
    have hlog2pie : Real.log (2 * Real.pi * Real.exp 1) ≤ 10 := by
      have h1 : 2 * Real.pi * Real.exp 1 ≤ 30 := by
        nlinarith [Real.pi_lt_four, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1]
      have h2 : (30 : ℝ) ≤ Real.exp 10 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp := pow_le_pow_left₀ (by norm_num) he1 10
        rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
      calc Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log (Real.exp 10) := Real.log_le_log (by positivity) (by linarith)
        _ = 10 := Real.log_exp 10
    have hsub : (998 / 1000 : ℝ) * Real.log T ≤ Real.log T - Real.log (2 * Real.pi * Real.exp 1) := by linarith
    calc (998 / 1000 : ℝ) * (T * Real.log T / (2 * Real.pi))
        = (T / (2 * Real.pi)) * ((998 / 1000 : ℝ) * Real.log T) := by ring
      _ ≤ (T / (2 * Real.pi)) * (Real.log T - Real.log (2 * Real.pi * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
  have h7 : ∀ᶠ T : ℝ in atTop, (998 / 1000 : ℝ) * Mzeta T ≤ Nzeta (T - 1) - Nzeta (Real.sqrt T + 1) := by
    refine (eventually_ge_atTop (Real.exp 5000)).mono fun T hTge => ?_
    have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 5000) hTge
    have hl : 5000 ≤ Real.log T := (Real.log_exp 5000).symm.trans_le (Real.log_le_log (Real.exp_pos 5000) hTge)
    have hTbig : (1000000 : ℝ) ≤ T := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hp := pow_le_pow_left₀ (by norm_num) he1 20
      rw [← Real.exp_nat_mul] at hp; norm_num at hp
      have hex : Real.exp 20 ≤ Real.exp 5000 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hsq1000 : (1000 : ℝ) ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]; exact Real.sqrt_le_sqrt (by linarith)
    obtain ⟨_, _, _, hb1⟩ := exists_posZeroFinset (T - 1) (by linarith)
    obtain ⟨_, _, _, hb2⟩ := exists_posZeroFinset (Real.sqrt T + 1) (by linarith)
    have hN1 : Mzeta (T - 1) - (0.2 * Real.log (T - 1) + 5) ≤ Nzeta (T - 1) := by linarith [(abs_le.mp hb1).1]
    have hN2 : Nzeta (Real.sqrt T + 1) ≤ Mzeta (Real.sqrt T + 1) + 7 / 8 + (0.2 * Real.log (Real.sqrt T + 1) + 5) := by
      linarith [(abs_le.mp hb2).2]
    have hM_diff : Mzeta T - Mzeta (T - 1) ≤ Real.log T := by
      have hcont : ContinuousOn (fun u : ℝ => Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) (Icc (T - 1) T) :=
        (Real.continuousOn_log.comp (continuousOn_id.div_const _) fun u hu =>
          ne_of_gt (div_pos (by change (0 : ℝ) < u; linarith [hu.1]) (by positivity))).div_const _
      have hint : IntervalIntegrable (fun u : ℝ => Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) volume (T - 1) T := by
        rw [← Set.uIcc_of_le (by linarith : T - 1 ≤ T)] at hcont; exact hcont.intervalIntegrable
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => by rw [Set.uIcc_of_le (by linarith)] at hu; exact Mzeta_deriv (by linarith [hu.1])) hint]
      calc ∫ u in (T - 1)..T, Real.log (u / (2 * Real.pi)) / (2 * Real.pi)
          ≤ ∫ _ in (T - 1)..T, Real.log T := by
            refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const fun u hu => ?_
            have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
            have h1 : Real.log (u / (2 * Real.pi)) ≤ Real.log T :=
              Real.log_le_log (div_pos (by linarith [hu.1]) (by positivity)) ((div_le_self (by linarith [hu.1]) h2pi).trans hu.2)
            exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (div_le_self (by linarith) h2pi)
        _ = Real.log T := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hM_sq : Mzeta (Real.sqrt T + 1) ≤ (Real.sqrt T + 1) * Real.log T / (2 * Real.pi) := by
      unfold Mzeta
      have hle : (Real.sqrt T + 1) / (2 * Real.pi * Real.exp 1) ≤ T := by
        have hsq : Real.sqrt T ≤ T / 1000 := by
          have : (1000 : ℝ) ≤ Real.sqrt T := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]; exact Real.sqrt_le_sqrt (by linarith)
          nlinarith [Real.mul_self_sqrt hTpos.le]
        have hden : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
          have := Real.pi_gt_three; have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1); nlinarith
        exact (div_le_self (by positivity) hden).trans (by linarith)
      have hlog_le := Real.log_le_log (by positivity) hle
      have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (Real.sqrt T + 1) / (2 * Real.pi))
      linarith [show (Real.sqrt T + 1) / (2 * Real.pi) * Real.log T = (Real.sqrt T + 1) * Real.log T / (2 * Real.pi) by ring]
    have hsqrt_le : Real.sqrt T + 1 ≤ T / 500 := by
      have : (1000 : ℝ) ≤ Real.sqrt T := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.mul_self_sqrt hTpos.le]
    have hlog1 : Real.log (T - 1) ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
    have hlog2 : Real.log (Real.sqrt T + 1) ≤ Real.log T := Real.log_le_log (by positivity) (by linarith)
    have hM_ge : (T / (4 * Real.pi)) * Real.log T ≤ Mzeta T := by
      unfold Mzeta
      rw [Real.log_div hTpos.ne' (by positivity)]
      have hlog2pie : Real.log (2 * Real.pi * Real.exp 1) ≤ 10 := by
        have h1 : 2 * Real.pi * Real.exp 1 ≤ 30 := by
          nlinarith [Real.pi_lt_four, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1]
        have h2 : (30 : ℝ) ≤ Real.exp 10 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hp := pow_le_pow_left₀ (by norm_num) he1 10
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
        calc Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log (Real.exp 10) := Real.log_le_log (by positivity) (by linarith)
          _ = 10 := Real.log_exp 10
      have hsub : Real.log T / 2 ≤ Real.log T - Real.log (2 * Real.pi * Real.exp 1) := by linarith
      have := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ T / (2 * Real.pi))
      linarith [show T / (2 * Real.pi) * (Real.log T / 2) = T / (4 * Real.pi) * Real.log T by ring]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_lt : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hsmall1 : (Real.sqrt T + 1) * Real.log T / (2 * Real.pi) ≤ (1 / 1000 : ℝ) * Mzeta T := by
      have h1' : (Real.sqrt T + 1) * Real.log T / (2 * Real.pi) ≤ (T / 500) * Real.log T / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le (by linarith)) h2pi_pos.le
      have h2' : (T / 500) * Real.log T / (2 * Real.pi) = (4 / 1000 : ℝ) * ((T / (4 * Real.pi)) * Real.log T) := by
        field_simp [h2pi_pos.ne']; ring
      -- Wait: 4/1000 > 1/1000! We want √T + 1 ≤ T / 20000!
      have hsq2 : Real.sqrt T + 1 ≤ T / 20000 := by
        have hT2 : (10000000000 : ℝ) ≤ T := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hp := pow_le_pow_left₀ (by norm_num) he1 40
          rw [← Real.exp_nat_mul] at hp; norm_num at hp
          have hex : Real.exp 40 ≤ Real.exp 5000 := Real.exp_le_exp.mpr (by norm_num)
          linarith
        have hsq105 : (100000 : ℝ) ≤ Real.sqrt T := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100000)]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.mul_self_sqrt hTpos.le]
      have h1'' : (Real.sqrt T + 1) * Real.log T / (2 * Real.pi) ≤ (T / 20000) * Real.log T / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 (by linarith)) h2pi_pos.le
      have h2'' : (T / 20000) * Real.log T / (2 * Real.pi) = (1 / 10000 : ℝ) * ((T / (4 * Real.pi)) * Real.log T) := by
        field_simp [h2pi_pos.ne']; ring
      linarith
    have hsmall2 : 2 * Real.log T + 15 ≤ (1 / 1000 : ℝ) * Mzeta T := by
      have h1' : (T / 16) * Real.log T ≤ (T / (4 * Real.pi)) * Real.log T := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact div_le_div_of_nonneg_left hTpos.le (by positivity) (by linarith [Real.pi_lt_four])
      nlinarith
    linarith
  have hall := (((((h1.and h2).and h3).and h4).and h5).and (h6.and h7)).and
    (eventually_ge_atTop (max 100 (Real.exp 100)))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨T0, hT0⟩ := hall
  refine ⟨max T0 (max 100 (Real.exp 100)), le_max_right _ _, fun T hT => ?_⟩
  have hT_ge : T0 ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨⟨⟨⟨⟨⟨h1T, h2T⟩, h3T⟩, h4T⟩, h5T⟩, ⟨h6T, h7T⟩⟩, hT100⟩ := hT0 T hT_ge
  have hl : 100 ≤ Real.log T := by
    have : Real.exp 100 ≤ T := le_trans (le_max_right _ _) hT100
    exact (Real.log_exp 100).symm.trans_le (Real.log_le_log (Real.exp_pos 100) this)
  have hE : C_A * (Real.log T / Real.log (Real.log T)) +
      120 * Real.exp ((4 / 5 : ℝ) * Real.log T / 2) / Real.sqrt T + 10 ≤ (1 / 1000 : ℝ) * Real.log T := by
    have hll_pos : 0 < Real.log (Real.log T) := Real.log_pos (by linarith)
    have h1' : C_A * (Real.log T / Real.log (Real.log T)) ≤ (1 / 3000 : ℝ) * Real.log T := by
      have hm := (div_le_iff₀ hll_pos).mp h1T
      calc C_A * (Real.log T / Real.log (Real.log T)) = (C_A / Real.log (Real.log T)) * Real.log T := by ring
        _ ≤ (1 / 3000 : ℝ) * Real.log T := mul_le_mul_of_nonneg_right h1T (by linarith)
    have h3' : 11 ≤ (1 / 3000 : ℝ) * Real.log T := (div_le_iff₀ (by linarith)).mp h3T
    linarith
  exact ⟨hE, h4T, h5T, h6T, h7T⟩

end Conrey1989

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine : (letI := Classical.propDecidable;
∃ T0 : ℝ, 100 ≤ T0 ∧
  ∀ T : ℝ, T0 ≤ T →
    ((2 : ℝ) / 5) * (T / (2 * Real.pi)) *
      Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      (Nat.card {t : ℝ // 0 < t ∧ t ≤ T ∧
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} : ℝ)) := by
  classical
  obtain ⟨C_A, hCA_nn, hCA⟩ := Conrey1989.localZeroSum_asymp_bound
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hPM⟩ := Conrey1989.prime_mean_square_bound
  obtain ⟨T0, hT0_ge, hT0⟩ := Conrey1989.exists_conrey_threshold C_A C₁ C₂ hCA_nn hC₁_nn hC₂_nn
  refine ⟨T0, le_trans (le_max_left 100 (Real.exp 100)) hT0_ge, fun T hT => ?_⟩
  have hT_exp : Real.exp 100 ≤ T := le_trans (le_max_right 100 (Real.exp 100)) (le_trans hT0_ge hT)
  have hT100 : 100 ≤ T := le_trans (le_max_left 100 (Real.exp 100)) (le_trans hT0_ge hT)
  have hTpos : 0 < T := by linarith
  set L : ℝ := Real.log T
  set L₀ : ℝ := (4 / 5 : ℝ) * L
  set E : ℝ := C_A * (L / Real.log L) + 120 * Real.exp (L₀ / 2) / Real.sqrt T + 10
  obtain ⟨hE_bd, hErr_bd, hPlanch_bd, hM_ge, hNmid_ge⟩ := hT0 T hT
  have hL_ge : 100 ≤ L := (Real.log_exp 100).symm.trans_le (Real.log_le_log (Real.exp_pos 100) hT_exp)
  have hLpos : 0 < L := by linarith
  have hL₀_ge4 : 4 ≤ L₀ := by dsimp [L₀]; linarith
  have hL₀_pos : 0 < L₀ := by linarith
  have hL₀_lo : L / 2 ≤ L₀ := by dsimp [L₀]; linarith
  have hL₀_hi : L₀ ≤ L := by dsimp [L₀]; linarith
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hsqrt_le : Real.sqrt T ≤ T := by
    have h1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith)
    nlinarith [Real.mul_self_sqrt hTpos.le]
  obtain ⟨ZT, hZT, _, _⟩ := Conrey1989.exists_posZeroFinset T (by linarith)
  set Zmid : Finset ℂ := ZT.filter (fun z => Real.sqrt T + 1 ≤ z.im ∧ z.im ≤ T - 1)
  have hZmid_sub : Zmid ⊆ ZT := Finset.filter_subset _ _
  have hsum_mid_ge : (998 / 1000 : ℝ) * Conrey1989.Mzeta T ≤ ∑ z ∈ Zmid, Conrey1989.zetaMult z := by
    have hZsub : ZT.filter (fun z => Real.sqrt T + 1 < z.im ∧ z.im ≤ T - 1) ⊆ Zmid := by
      intro z hz; simp only [Zmid, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have hdiff_eq : Conrey1989.Nzeta (T - 1) - Conrey1989.Nzeta (Real.sqrt T + 1) =
        ∑ z ∈ ZT.filter (fun z => Real.sqrt T + 1 < z.im ∧ z.im ≤ T - 1), Conrey1989.zetaMult z := by
      have hsq1_le : Real.sqrt T + 1 ≤ T - 1 := by
        have h1 : Real.sqrt T ≤ T / 10 := by
          have : (10 : ℝ) ≤ Real.sqrt T := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by linarith)
          nlinarith [Real.mul_self_sqrt hTpos.le]
        linarith
      rw [Conrey1989.Nzeta_eq_sum_filter (by linarith : (3 : ℝ) ≤ T) (by linarith) hZT,
        Conrey1989.Nzeta_eq_sum_filter (by linarith : (3 : ℝ) ≤ T) (by linarith) hZT]
      have hunion : ZT.filter (fun s => s.im ≤ T - 1) =
          ZT.filter (fun s => s.im ≤ Real.sqrt T + 1) ∪
          ZT.filter (fun s => Real.sqrt T + 1 < s.im ∧ s.im ≤ T - 1) := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hs, hle⟩
          by_cases h : s.im ≤ Real.sqrt T + 1
          · exact Or.inl ⟨hs, h⟩
          · exact Or.inr ⟨hs, lt_of_not_ge h, hle⟩
        · rintro (⟨hs, hle⟩ | ⟨hs, _, hle⟩)
          · exact ⟨hs, hle.trans hsq1_le⟩
          · exact ⟨hs, hle⟩
      have hdisj : Disjoint (ZT.filter (fun s => s.im ≤ Real.sqrt T + 1))
          (ZT.filter (fun s => Real.sqrt T + 1 < s.im ∧ s.im ≤ T - 1)) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2.1]
      rw [hunion, Finset.sum_union hdisj]; ring
    exact hNmid_ge.trans (hdiff_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg hZsub fun z _ _ => Conrey1989.zetaMult_nonneg z)
  let Smid : ℝ → ℝ := fun t => ∑ z ∈ Zmid, Conrey1989.zetaMult z * Conrey1989.hatG L₀ (z.im - t)
  let U : ℝ → ℝ := fun t => Conrey1989.kernG L₀ 0 * Real.log t - 2 * (Conrey1989.primePoly L₀ t).re
  let R : ℝ → ℝ := fun t => U t + E
  have hpt_le : ∀ t ∈ Set.Icc (Real.sqrt T) T, 0 ≤ Smid t ∧ Smid t ≤ R t := fun t ht => by
    have htpos : 0 < t := lt_of_lt_of_le hsqrt_pos ht.1
    obtain ⟨hsumG, Bpole, Btriv, hBpole, hBtriv, hid⟩ := Conrey1989.explicit_zero_sum_identity hL₀_ge4 htpos
    have hloc := hCA T L₀ hT_exp hL₀_lo hL₀_hi t ht
    have hnn : 0 ≤ Smid t := Finset.sum_nonneg fun z _ =>
      mul_nonneg (Conrey1989.zetaMult_nonneg z) (Conrey1989.hatG_nonneg hL₀_pos _)
    have hle_tsum : Smid t ≤ ∑' z : ℂ, Conrey1989.zetaMult z * Conrey1989.hatG L₀ (z.im - t) :=
      hsumG.sum_le_tsum Zmid fun z _ => mul_nonneg (Conrey1989.zetaMult_nonneg z) (Conrey1989.hatG_nonneg hL₀_pos _)
    have hpole_le : Bpole ≤ 120 * Real.exp (L₀ / 2) / Real.sqrt T := by
      have h1 : Bpole ≤ 120 * Real.exp (L₀ / 2) / t := (abs_le.mp hBpole).2
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hsqrt_pos ht.1)
    have htriv_ge : -10 ≤ Btriv := (abs_le.mp hBtriv).1
    have hloc_le : Conrey1989.localZeroSum L₀ t ≤ Conrey1989.kernG L₀ 0 * Real.log t + C_A * (L / Real.log L) := by
      linarith [(abs_le.mp hloc).2]
    refine ⟨hnn, hle_tsum.trans ?_⟩
    dsimp [R, U, E]
    linarith
  have hcont_Smid : Continuous Smid :=
    Conrey1989.continuous_finset_sum_real Zmid _ fun z _ =>
      continuous_const.mul ((Conrey1989.continuous_hatG hL₀_pos.le).comp (continuous_const.sub continuous_id))
  have hcont_P : Continuous (fun t : ℝ => Conrey1989.primePoly L₀ t) := by
    unfold Conrey1989.primePoly
    have hterm_c : ∀ n ∈ Finset.Icc 1 ⌊Real.exp L₀⌋₊,
        Continuous (fun t : ℝ => (Conrey1989.primeCoeff L₀ n : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) := fun n hn => by
      rw [Finset.mem_Icc] at hn
      refine continuous_const.mul ?_
      have h1 : Continuous (fun t : ℝ => -(t : ℂ) * Complex.I) := by fun_prop
      exact Continuous.cpow continuous_const h1 fun _ =>
        Or.inl (by simp only [Complex.natCast_re]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn.1)
    exact Finset.induction_on (Finset.Icc 1 ⌊Real.exp L₀⌋₊) (by simp; exact continuous_const)
      (fun a s ha ih hsub => by
        simp_rw [Finset.sum_insert ha]
        exact (hsub a (Finset.mem_insert_self a s)).add
          (ih fun b hb => hsub b (Finset.mem_insert_of_mem hb))) hterm_c
  have hcont_log : ContinuousOn Real.log (Set.Icc (Real.sqrt T) T) :=
    Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le hsqrt_pos ht.1)
  have hcont_U : ContinuousOn U (Set.Icc (Real.sqrt T) T) :=
    (continuousOn_const.mul hcont_log).sub
      (continuousOn_const.mul (Complex.continuous_re.comp hcont_P).continuousOn)
  have hint_Smid2 : IntervalIntegrable (fun t : ℝ => (Smid t) ^ 2) volume (Real.sqrt T) T :=
    (hcont_Smid.pow 2).intervalIntegrable _ _
  have hint_R2 : IntervalIntegrable (fun t : ℝ => (R t) ^ 2) volume (Real.sqrt T) T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hsqrt_le]
    exact (hcont_U.add continuousOn_const).pow 2
  have hLHS : (∑ z ∈ Zmid, (Conrey1989.zetaMult z) ^ 2) * ((158 / 150 : ℝ) * Real.pi * L) ≤
      ∫ t in Real.sqrt T..T, (Smid t) ^ 2 := by
    have hsq_pt : ∀ t : ℝ, ∑ z ∈ Zmid, (Conrey1989.zetaMult z) ^ 2 * (Conrey1989.hatG L₀ (z.im - t)) ^ 2 ≤ (Smid t) ^ 2 := fun t => by
      have h := Conrey1989.finset_sq_sum_ge_sum_sq Zmid (fun z => Conrey1989.zetaMult z * Conrey1989.hatG L₀ (z.im - t))
        (fun z _ => mul_nonneg (Conrey1989.zetaMult_nonneg z) (Conrey1989.hatG_nonneg hL₀_pos _))
      simpa only [mul_pow] using h
    have hint_diag : ∀ z ∈ Zmid, IntervalIntegrable
        (fun t : ℝ => (Conrey1989.zetaMult z) ^ 2 * (Conrey1989.hatG L₀ (z.im - t)) ^ 2) volume (Real.sqrt T) T := fun z _ =>
      (continuous_const.mul (((Conrey1989.continuous_hatG hL₀_pos.le).comp (continuous_const.sub continuous_id)).pow 2)).intervalIntegrable _ _
    have hcont_sum : Continuous (fun t : ℝ => ∑ z ∈ Zmid, (Conrey1989.zetaMult z) ^ 2 * (Conrey1989.hatG L₀ (z.im - t)) ^ 2) :=
      Conrey1989.continuous_finset_sum_real Zmid _ fun z _ =>
        continuous_const.mul (((Conrey1989.continuous_hatG hL₀_pos.le).comp (continuous_const.sub continuous_id)).pow 2)
    have h1 : (∑ z ∈ Zmid, (Conrey1989.zetaMult z) ^ 2 * ∫ t in Real.sqrt T..T, (Conrey1989.hatG L₀ (z.im - t)) ^ 2) ≤
        ∫ t in Real.sqrt T..T, (Smid t) ^ 2 := by
      have hswap := Conrey1989.intervalIntegral_finset_sum_real Zmid _ hint_diag
      simp_rw [intervalIntegral.integral_const_mul] at hswap
      rw [← hswap]
      exact intervalIntegral.integral_mono_on hsqrt_le (hcont_sum.intervalIntegrable _ _) hint_Smid2 fun t _ => hsq_pt t
    refine le_trans ?_ h1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    simp only [Zmid, Finset.mem_filter] at hz
    have hlow := hPlanch_bd.trans (Conrey1989.integral_sq_hatG_shift_ge hL₀_ge4 (by linarith) hz.2.1 hz.2.2)
    exact mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
  have hRHS : ∫ t in Real.sqrt T..T, (R t) ^ 2 ≤ (124 / 100 : ℝ) * T * L ^ 2 := by
    have hU2_int : IntervalIntegrable (fun t : ℝ => (U t) ^ 2) volume (Real.sqrt T) T := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hsqrt_le]; exact hcont_U.pow 2
    have hR2_le : ∫ t in Real.sqrt T..T, (R t) ^ 2 ≤
        (101 / 100 : ℝ) * (∫ t in Real.sqrt T..T, (U t) ^ 2) + 101 * T * E ^ 2 := by
      have hpt : ∀ t ∈ Set.Icc (Real.sqrt T) T, (R t) ^ 2 ≤ (101 / 100 : ℝ) * (U t) ^ 2 + 101 * E ^ 2 := fun t _ => by
        dsimp [R]; nlinarith [sq_nonneg (U t / 10 - 10 * E)]
      have h1 := intervalIntegral.integral_mono_on hsqrt_le hint_R2
        ((hU2_int.const_mul (101 / 100 : ℝ)).add intervalIntegrable_const) hpt
      rw [intervalIntegral.integral_add (hU2_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
      have hlen : (T - Real.sqrt T) * (101 * E ^ 2) ≤ 101 * T * E ^ 2 := by nlinarith [sq_nonneg E, hsqrt_pos]
      linarith
    have hU2_bd : ∫ t in Real.sqrt T..T, (U t) ^ 2 ≤
        T * L ^ 2 + 16 * Real.exp (L₀ / 2) * L +
        (T * ((101 / 300 : ℝ) * L₀ ^ 2 + C₁) + C₂ * L₀ * Real.exp L₀) := by
      have hi_log : IntervalIntegrable (fun t : ℝ => (Conrey1989.kernG L₀ 0 * Real.log t) ^ 2) volume (Real.sqrt T) T := by
        refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hsqrt_le]
        exact (continuousOn_const.mul hcont_log).pow 2
      have hi_cross : IntervalIntegrable (fun t : ℝ => -((2 * Conrey1989.kernG L₀ 0) * (Real.log t * (2 * (Conrey1989.primePoly L₀ t).re)))) volume (Real.sqrt T) T := by
        refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hsqrt_le]
        exact (continuousOn_const.mul (hcont_log.mul
          (continuousOn_const.mul (Complex.continuous_re.comp hcont_P).continuousOn))).neg
      have hi_Q : IntervalIntegrable (fun t : ℝ => (2 * (Conrey1989.primePoly L₀ t).re) ^ 2) volume (Real.sqrt T) T :=
        ((continuous_const.mul (Complex.continuous_re.comp hcont_P)).pow 2).intervalIntegrable _ _
      have hexp : ∫ t in Real.sqrt T..T, (U t) ^ 2 =
          (∫ t in Real.sqrt T..T, (Conrey1989.kernG L₀ 0 * Real.log t) ^ 2) +
          (∫ t in Real.sqrt T..T, -((2 * Conrey1989.kernG L₀ 0) * (Real.log t * (2 * (Conrey1989.primePoly L₀ t).re)))) +
          (∫ t in Real.sqrt T..T, (2 * (Conrey1989.primePoly L₀ t).re) ^ 2) := by
        rw [← intervalIntegral.integral_add hi_log hi_cross, ← intervalIntegral.integral_add (hi_log.add hi_cross) hi_Q]
        refine intervalIntegral.integral_congr fun t _ => by dsimp [U]; ring
      rw [hexp]
      have hk0_nn : 0 ≤ Conrey1989.kernG L₀ 0 := Conrey1989.kernG_nonneg hL₀_pos 0
      have hk0_le1 : Conrey1989.kernG L₀ 0 ≤ 1 := (Conrey1989.kernG_zero_bounds hL₀_ge4).2
      have hterm1 : ∫ t in Real.sqrt T..T, (Conrey1989.kernG L₀ 0 * Real.log t) ^ 2 ≤ T * L ^ 2 := by
        calc ∫ t in Real.sqrt T..T, (Conrey1989.kernG L₀ 0 * Real.log t) ^ 2
            ≤ ∫ _ in Real.sqrt T..T, L ^ 2 := by
              refine intervalIntegral.integral_mono_on hsqrt_le hi_log intervalIntegrable_const fun t ht => ?_
              have hlt_nn : 0 ≤ Real.log t := Real.log_nonneg (le_trans (Real.one_le_sqrt.mpr (by linarith)) ht.1)
              have hlt_le : Real.log t ≤ L := Real.log_le_log (lt_of_lt_of_le hsqrt_pos ht.1) ht.2
              have hprod : Conrey1989.kernG L₀ 0 * Real.log t ≤ L :=
                (mul_le_mul hk0_le1 hlt_le hlt_nn zero_le_one).trans (by rw [one_mul])
              exact pow_le_pow_left₀ (mul_nonneg hk0_nn hlt_nn) hprod 2
          _ = (T - Real.sqrt T) * L ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ T * L ^ 2 := by nlinarith [sq_nonneg L]
      have hterm2 : ∫ t in Real.sqrt T..T, -((2 * Conrey1989.kernG L₀ 0) * (Real.log t * (2 * (Conrey1989.primePoly L₀ t).re))) ≤
          16 * Real.exp (L₀ / 2) * L := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        have hcb := Conrey1989.prime_cross_term_bound (by linarith : (1 : ℝ) ≤ T) hL₀_ge4
        have h1 : -(2 * Conrey1989.kernG L₀ 0 * ∫ t in Real.sqrt T..T, Real.log t * (2 * (Conrey1989.primePoly L₀ t).re)) ≤
            2 * Conrey1989.kernG L₀ 0 * |∫ t in Real.sqrt T..T, Real.log t * (2 * (Conrey1989.primePoly L₀ t).re)| := by
          have := neg_le_abs (∫ t in Real.sqrt T..T, Real.log t * (2 * (Conrey1989.primePoly L₀ t).re))
          nlinarith
        have h2 : 2 * Conrey1989.kernG L₀ 0 * |∫ t in Real.sqrt T..T, Real.log t * (2 * (Conrey1989.primePoly L₀ t).re)| ≤
            2 * 1 * (8 * Real.exp (L₀ / 2) * L) :=
          mul_le_mul (by linarith) hcb (abs_nonneg _) (by norm_num)
        linarith
      have hterm3 := hPM T L₀ (by linarith) hL₀_ge4
      linarith
    have hE2 : 101 * T * E ^ 2 ≤ (101 / 1000000 : ℝ) * T * L ^ 2 := by
      have hEnn : 0 ≤ E := by
        dsimp [E]
        have hll_pos : 0 < Real.log L := Real.log_pos (by linarith)
        positivity
      have hsq : E ^ 2 ≤ ((1 / 1000 : ℝ) * L) ^ 2 := pow_le_pow_left₀ hEnn hE_bd 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 101 * T)
      linarith [show 101 * T * ((1 / 1000 : ℝ) * L) ^ 2 = (101 / 1000000 : ℝ) * T * L ^ 2 by ring]
    have hTL2_pos : 0 ≤ T * L ^ 2 := by positivity
    have hL0sq : L₀ ^ 2 = (16 / 25 : ℝ) * L ^ 2 := by dsimp [L₀]; ring
    rw [hL0sq] at hU2_bd
    have hcomb : (101 / 100 : ℝ) * (∫ t in Real.sqrt T..T, (U t) ^ 2) ≤
        (101 / 100 : ℝ) * (1 + (101 / 300 : ℝ) * (16 / 25)) * T * L ^ 2 + (1 / 1000 : ℝ) * T * L ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hU2_bd (by norm_num : (0 : ℝ) ≤ 101 / 100)
      dsimp [L₀, L] at hm ⊢
      linarith [hErr_bd]
    nlinarith
  have hint_mono : ∫ t in Real.sqrt T..T, (Smid t) ^ 2 ≤ ∫ t in Real.sqrt T..T, (R t) ^ 2 :=
    intervalIntegral.integral_mono_on hsqrt_le hint_Smid2 hint_R2 fun t ht =>
      pow_le_pow_left₀ (hpt_le t ht).1 (hpt_le t ht).2 2
  have hsum_sq_bd : ∑ z ∈ Zmid, (Conrey1989.zetaMult z) ^ 2 ≤
      (236 / 100 : ℝ) * (T * L / (2 * Real.pi)) := by
    have h1 := hLHS.trans (hint_mono.trans hRHS)
    have hden_pos : 0 < (158 / 150 : ℝ) * Real.pi * L := by positivity
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hdiv : (124 / 100 : ℝ) * T * L ^ 2 ≤
        ((236 / 100 : ℝ) * (T * L / (2 * Real.pi))) * ((158 / 150 : ℝ) * Real.pi * L) := by
      have hsimp : ((236 / 100 : ℝ) * (T * L / (2 * Real.pi))) * ((158 / 150 : ℝ) * Real.pi * L) =
          (236 * 158 / (100 * 300 : ℝ)) * T * L ^ 2 := by field_simp [Real.pi_ne_zero]; ring
      rw [hsimp]
      have hnum : (124 / 100 : ℝ) ≤ 236 * 158 / (100 * 300 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hTpos.le) (sq_nonneg L)
    nlinarith
  have hM_pos : 0 < Conrey1989.Mzeta T := by
    have h1 : 0 < (998 / 1000 : ℝ) * (T * L / (2 * Real.pi)) := by positivity
    linarith
  have hCS := Conrey1989.finset_cauchy_schwarz_count Zmid Conrey1989.zetaMult
  have hcard_ge : ((2 : ℝ) / 5) * Conrey1989.Mzeta T ≤ (Zmid.card : ℝ) := by
    have hsq_lo : ((998 / 1000 : ℝ) * Conrey1989.Mzeta T) ^ 2 ≤ (∑ z ∈ Zmid, Conrey1989.zetaMult z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_mid_ge 2
    have hsum_sq_M : ∑ z ∈ Zmid, (Conrey1989.zetaMult z) ^ 2 ≤
        (236 / 100 : ℝ) * ((1000 / 998 : ℝ) * Conrey1989.Mzeta T) := by
      have hTL_le : T * L / (2 * Real.pi) ≤ (1000 / 998 : ℝ) * Conrey1989.Mzeta T := by linarith
      exact hsum_sq_bd.trans (mul_le_mul_of_nonneg_left hTL_le (by norm_num))
    have hprod_le : (Zmid.card : ℝ) * ∑ z ∈ Zmid, (Conrey1989.zetaMult z) ^ 2 ≤
        (Zmid.card : ℝ) * ((236 / 100 : ℝ) * ((1000 / 998 : ℝ) * Conrey1989.Mzeta T)) :=
      mul_le_mul_of_nonneg_left hsum_sq_M (Nat.cast_nonneg _)
    have hcomb : ((998 / 1000 : ℝ) * Conrey1989.Mzeta T) ^ 2 ≤
        (Zmid.card : ℝ) * ((236 / 100 : ℝ) * ((1000 / 998 : ℝ) * Conrey1989.Mzeta T)) :=
      hsq_lo.trans (hCS.trans hprod_le)
    have hcancel : (998 / 1000 : ℝ) ^ 2 * Conrey1989.Mzeta T ≤
        (Zmid.card : ℝ) * ((236 / 100 : ℝ) * (1000 / 998 : ℝ)) := by
      nlinarith
    have hnum : ((2 : ℝ) / 5) * ((236 / 100 : ℝ) * (1000 / 998 : ℝ)) ≤ (998 / 1000 : ℝ) ^ 2 := by norm_num
    nlinarith
  have hgoal_eq : ((2 : ℝ) / 5) * (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) =
      ((2 : ℝ) / 5) * Conrey1989.Mzeta T := by
    unfold Conrey1989.Mzeta; ring
  rw [hgoal_eq]
  exact hcard_ge.trans (Conrey1989.nat_card_critical_zeros_ge_finset_card (by linarith) hZT hZmid_sub)
