import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModelA
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModelB

namespace KcAAS
namespace MAM

noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical


lemma block_step_c
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (C_sing : ℝ)
    (hsing : ∀ (N e : ℕ) (Q Y : ℝ), 1 ≤ N → 1 ≤ e → 1 ≤ Q → 2 ≤ Y →
      (∀ d : ℕ, 1 ≤ d → ‖BdTerm d e N‖ ≤ 1) ∧
      Summable (fun d : ℕ => ‖BdTerm d e N‖) ∧
      (∑' d : ℕ, BdTerm d e N) = ((Sstar N * rN N e : ℝ) : ℂ) ∧
      (∑ e' ∈ Icc 1 ⌊Y⌋₊, (1 / (e' : ℝ)) * (∑' d : ℕ, if Q < (d : ℝ) then ‖BdTerm d e' N‖ else 0)) ≤
        C_sing * Q ^ (-(1 / 2 : ℝ)) * lg Y * (5 : ℝ) ^ (N.primeFactors.card))
    (w : Statistic) {X' U V y : ℝ} (hX' : 100 ≤ X') (hy : 10 ≤ y)
    (hQ1 : 1 ≤ (lg X') ^ U) (hQy : (lg X') ^ U < y) (hδ0 : 0 < (lg X') ^ V / X')
    (hdisj : 2 * ((lg X') ^ V / X') < 1 / ((lg X') ^ U) ^ 2)
    {N0 N : ℕ} (hN0 : 2 ≤ N0) (hN : 1 ≤ N) (hY2 : 2 ≤ (N0 : ℝ) / y) :
    let Q := (lg X') ^ U
    let δ := (lg X') ^ V / X'
    let M := ⌊(N0 : ℝ) / y⌋₊
    let Ef := Q * (2 * lg (2 * X') + 1) * lg (2 * X') +
      Q * (2 + 2 * Real.pi * δ * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * Q * X')) ^ 2 + 1)
    let Eg := (N0 : ℝ) / y + 2 * Q * (4 + 8 * Real.pi * δ * X') *
      (C_ap * Real.sqrt ((N0 : ℝ) ^ 2 / y) * (lg (2 * Q * (N0 : ℝ))) ^ 2 +
        Real.sqrt ((N0 : ℝ) ^ 2 / y) * (2 * lg (N0 : ℝ) + 2))
    ‖(∫ ϑ in Mset X' U V ∩ Set.Ico 0 1,
        expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ *
          cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ))) -
      ((∑ e ∈ Icc 1 M, w.cstar e * Sstar N * rN N e *
        IeInt N0 e (max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ)))
          (min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ))) : ℝ) : ℂ)‖ ≤
      2 * δ * Q ^ 2 * (4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg) +
      (2 * Q / (Real.pi * δ)) * (lg (N0 : ℝ) + 1) +
      X' * C_sing * Q ^ (-(1 / 2 : ℝ)) * lg ((N0 : ℝ) / y) * (5 : ℝ) ^ (N.primeFactors.card) := by
  intro Q δ M Ef Eg
  have h1 := block_step_c_approx C_ap hCap hgrh w hX' hy hQ1 hQy hδ0 hdisj hN0 (N := N)
  let aE : ℕ → ℝ := fun e => max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ))
  let bE : ℕ → ℝ := fun e => min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ))
  let S1 : ℂ := ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * (∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) *
    ∫ β in (-δ)..δ, TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β)
  let S2 : ℂ := ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * (∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) * (IeInt N0 e (aE e) (bE e) : ℂ)
  let S3 : ℂ := ((∑ e ∈ Icc 1 M, w.cstar e * Sstar N * rN N e * IeInt N0 e (aE e) (bE e) : ℝ) : ℂ)
  have h2 : ‖S1 - S2‖ ≤ (2 * Q / (Real.pi * δ)) * (lg (N0 : ℝ) + 1) := by
    dsimp only [S1, S2]; rw [← sum_sub_distrib]
    calc ‖∑ e ∈ Icc 1 M, _‖ ≤ ∑ e ∈ Icc 1 M, (2 * Q / (Real.pi * δ)) * (1 / (e : ℝ)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun e he => by
            have he1 := (mem_Icc.mp he).1; have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
            rw [← mul_sub, norm_mul, norm_mul]
            have hcw : ‖(w.cstar e : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact w.hc_bound e
            have hBd : ‖∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N‖ ≤ Q := by
              have hbd1 := (hsing N e Q ((N0 : ℝ) / y) hN he1 hQ1 hY2).1
              calc ‖∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N‖ ≤ ∑ _d ∈ Icc 1 ⌊Q⌋₊, (1 : ℝ) :=
                    (norm_sum_le _ _).trans (sum_le_sum fun d hd => hbd1 d (mem_Icc.mp hd).1)
                _ = (⌊Q⌋₊ : ℝ) := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
                _ ≤ Q := Nat.floor_le (by linarith)
            have htail : ‖(∫ β in (-δ)..δ, TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β)) -
                (IeInt N0 e (aE e) (bE e) : ℂ)‖ ≤ 2 / (Real.pi * (e : ℝ) * δ) := by
              by_cases hord : qLoEff w e y N0 X' ≤ qHiEff w e N0 X'
              · have hhi_le : qHiEff w e N0 X' ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) := by unfold qHiEff; split_ifs; exacts [le_rfl, min_le_right _ _]
                have hlo_exp : rexp 1 ≤ qLoEff w e y N0 X' := by
                  have : y ≤ qLoEff w e y N0 X' := (le_max_right _ _).trans (le_max_left _ _); linarith [Real.exp_one_lt_d9]
                have hhi_exp : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * qHiEff w e N0 X' := by
                  linarith [(le_div_iff₀ hepos).mp hhi_le, Real.exp_one_lt_d9]
                exact tail_integral_T_Te_bound (by linarith) hδ0 he1 hord hlo_exp hhi_exp N
              · have hnot : ¬ aE e ≤ bE e := fun h => hord ((le_max_left _ _).trans (h.trans (min_le_left _ _)))
                have hTe0 : ∀ β : ℝ, TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β = 0 := fun β => by unfold TeInt; simp [hord]
                have hIe0 : IeInt N0 e (aE e) (bE e) = 0 := by unfold IeInt; simp [hnot]
                simp_rw [hTe0]; rw [hIe0]; simp; positivity
            calc ‖(w.cstar e : ℂ)‖ * ‖∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N‖ * _
                ≤ (1 * Q) * (2 / (Real.pi * (e : ℝ) * δ)) :=
                  mul_le_mul (mul_le_mul hcw hBd (norm_nonneg _) zero_le_one) htail (norm_nonneg _) (by linarith)
              _ = (2 * Q / (Real.pi * δ)) * (1 / (e : ℝ)) := by ring)
      _ = (2 * Q / (Real.pi * δ)) * ∑ e ∈ Icc 1 M, (1 : ℝ) / (e : ℝ) := by rw [← mul_sum]
      _ ≤ (2 * Q / (Real.pi * δ)) * (lg (N0 : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left ((harmonic_Icc_le M).trans ?_) (by positivity)
          by_cases hM0 : M = 0
          · dsimp only [lg]; rw [hM0, Nat.cast_zero, Real.log_zero]
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N0 : ℝ) by exact_mod_cast (show 1 ≤ N0 by omega))]
          · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
            have hMle : (M : ℝ) ≤ (N0 : ℝ) := (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) (by linarith))
            linarith [Real.log_le_log hMpos hMle]
  have h3 : ‖S2 - S3‖ ≤ X' * C_sing * Q ^ (-(1 / 2 : ℝ)) * lg ((N0 : ℝ) / y) * (5 : ℝ) ^ (N.primeFactors.card) := by
    have hS3 : S3 = ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * ((Sstar N * rN N e : ℝ) : ℂ) * (IeInt N0 e (aE e) (bE e) : ℂ) := by
      dsimp only [S3]; rw [Complex.ofReal_sum]; refine sum_congr rfl fun e _ => by push_cast; ring
    rw [hS3]; dsimp only [S2]; rw [← sum_sub_distrib]
    have htail_bd := (hsing N 1 Q ((N0 : ℝ) / y) hN le_rfl hQ1 hY2).2.2.2
    calc ‖∑ e ∈ Icc 1 M, _‖
        ≤ X' * ∑ e ∈ Icc 1 M, (1 / (e : ℝ)) * (∑' d : ℕ, if Q < (d : ℝ) then ‖BdTerm d e N‖ else 0) := by
          rw [mul_sum]; refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
          have he1 := (mem_Icc.mp he).1; have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
          have hsing_e := hsing N e Q ((N0 : ℝ) / y) hN he1 hQ1 hY2
          have hfact : (w.cstar e : ℂ) * (∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) * (IeInt N0 e (aE e) (bE e) : ℂ) -
              (w.cstar e : ℂ) * ((Sstar N * rN N e : ℝ) : ℂ) * (IeInt N0 e (aE e) (bE e) : ℂ) =
              (w.cstar e : ℂ) * (IeInt N0 e (aE e) (bE e) : ℂ) *
                ((∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) - (∑' d : ℕ, BdTerm d e N)) := by rw [hsing_e.2.2.1]; ring
          rw [hfact, norm_mul, norm_mul]
          have hcw : ‖(w.cstar e : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact w.hc_bound e
          have hIe_bd : ‖(IeInt N0 e (aE e) (bE e) : ℂ)‖ ≤ X' / (e : ℝ) := by
            rw [Complex.norm_real, Real.norm_eq_abs]; unfold IeInt; split_ifs with hab
            · have hlo_exp : rexp 1 ≤ aE e := by
                have : y ≤ qLoEff w e y N0 X' := (le_max_right _ _).trans (le_max_left _ _)
                linarith [le_max_left (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ)), Real.exp_one_lt_d9]
              have hhi_le : qHiEff w e N0 X' ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) := by unfold qHiEff; split_ifs; exacts [le_rfl, min_le_right _ _]
              have hhi_exp : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * bE e := by
                have hb1 : bE e ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) := (min_le_left _ _).trans hhi_le
                linarith [(le_div_iff₀ hepos).mp hb1, Real.exp_one_lt_d9]
              obtain ⟨_, _, hbound, _⟩ := inv_log_prod_deriv_and_tv (N0 := N0) he1 hab hlo_exp hhi_exp
              have hnn : 0 ≤ ∫ t in (aE e)..(bE e), 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) :=
                intervalIntegral.integral_nonneg hab fun t ht => (hbound t ht).1
              rw [abs_of_nonneg hnn]
              have hle1 : (∫ t in (aE e)..(bE e), 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t)) ≤ bE e - aE e := by
                have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := aE e) (b := bE e) (C := 1)
                  (f := fun t => 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t)) (fun t ht => by
                    rw [Set.uIoc_of_le hab] at ht; rw [Real.norm_eq_abs, abs_of_nonneg (hbound t ⟨ht.1.le, ht.2⟩).1]; exact (hbound t ⟨ht.1.le, ht.2⟩).2)
                rw [Real.norm_eq_abs, abs_of_nonneg hnn, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h; exact h
              have hlen : bE e - aE e ≤ X' / (e : ℝ) := by
                have h1 : bE e ≤ ((N : ℝ) - X') / (e : ℝ) := min_le_right _ _
                have h2 : ((N : ℝ) - 2 * X') / (e : ℝ) ≤ aE e := le_max_right _ _
                have h3 : ((N : ℝ) - X') / (e : ℝ) - ((N : ℝ) - 2 * X') / (e : ℝ) = X' / (e : ℝ) := by ring
                linarith
              linarith
            · rw [abs_zero]; positivity
          have htsum_tail : ‖(∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) - (∑' d : ℕ, BdTerm d e N)‖ ≤
              ∑' d : ℕ, if Q < (d : ℝ) then ‖BdTerm d e N‖ else 0 := by
            have hs_lo : Summable (fun d : ℕ => if (d : ℝ) ≤ Q then BdTerm d e N else 0) :=
              Summable.of_norm_bounded hsing_e.2.1 fun d => by split_ifs <;> simp [norm_nonneg]
            have hs_hi : Summable (fun d : ℕ => if Q < (d : ℝ) then BdTerm d e N else 0) :=
              Summable.of_norm_bounded hsing_e.2.1 fun d => by split_ifs <;> simp [norm_nonneg]
            have hsp : (∑' d : ℕ, BdTerm d e N) =
                (∑' d : ℕ, if (d : ℝ) ≤ Q then BdTerm d e N else 0) +
                (∑' d : ℕ, if Q < (d : ℝ) then BdTerm d e N else 0) := by
              rw [← hs_lo.tsum_add hs_hi]; congr 1; ext d; split_ifs with h1 h2
              · linarith
              · simp
              · simp
              · linarith
            have hlo_eq : (∑' d : ℕ, if (d : ℝ) ≤ Q then BdTerm d e N else 0) = ∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N := by
              have hzero : ∀ d, d ∉ Icc 1 ⌊Q⌋₊ → (if (d : ℝ) ≤ Q then BdTerm d e N else 0) = 0 := fun d hd => by
                by_cases hd0 : d = 0
                · subst hd0; simp [BdTerm, μ]
                · have hgt : ¬ (d : ℝ) ≤ Q := fun hle => hd (mem_Icc.mpr ⟨by omega, Nat.le_floor hle⟩)
                  simp [hgt]
              rw [tsum_eq_sum (s := Icc 1 ⌊Q⌋₊) hzero]
              exact sum_congr rfl fun d hd => by simp [(Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hd).2]
            rw [hsp, hlo_eq, sub_add_cancel_left, norm_neg]
            refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun d => by split_ifs <;> simp [norm_nonneg]) hsing_e.2.1)).trans_eq ?_
            congr 1; ext d; split_ifs <;> simp
          calc ‖(w.cstar e : ℂ)‖ * ‖(IeInt N0 e (aE e) (bE e) : ℂ)‖ * ‖(∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) - (∑' d : ℕ, BdTerm d e N)‖
              ≤ (1 * (X' / (e : ℝ))) * (∑' d : ℕ, if Q < (d : ℝ) then ‖BdTerm d e N‖ else 0) :=
                mul_le_mul (mul_le_mul hcw hIe_bd (norm_nonneg _) zero_le_one) htsum_tail (norm_nonneg _) (by positivity)
            _ = X' * ((1 / (e : ℝ)) * (∑' d : ℕ, if Q < (d : ℝ) then ‖BdTerm d e N‖ else 0)) := by ring
      _ ≤ X' * (C_sing * Q ^ (-(1 / 2 : ℝ)) * lg ((N0 : ℝ) / y) * (5 : ℝ) ^ (N.primeFactors.card)) :=
          mul_le_mul_of_nonneg_left htail_bd (by linarith)
      _ = _ := by ring
  have htri : ‖(∫ ϑ in Mset X' U V ∩ Set.Ico 0 1,
        expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ *
          cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ))) - S3‖ ≤
      ‖(∫ ϑ in Mset X' U V ∩ Set.Ico 0 1,
        expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ *
          cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ))) - S1‖ +
      (‖S1 - S2‖ + ‖S2 - S3‖) :=
    (norm_sub_le_norm_sub_add_norm_sub _ S1 _).trans (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ S2 _))
  linarith


lemma IeInt_shift_bound {X' a b : ℝ} (hX' : 100 ≤ X') (hab : a ≤ b)
    {N0 N H0 e : ℕ} (he1 : 1 ≤ e) (ha_exp : rexp 1 ≤ a)
    (hb_N : b ≤ ((N : ℝ) - X') / (e : ℝ)) (hb_N0 : b ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ))
    (hlen : b - a ≤ X' / (e : ℝ)) (hdiff : |(N : ℝ) - (N0 : ℝ)| ≤ (H0 : ℝ)) :
    |IeInt N e a b - IeInt N0 e a b| ≤ 2 * (H0 : ℝ) / (e : ℝ) := by
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hb_exp_N : rexp 1 ≤ (N : ℝ) - (e : ℝ) * b := by linarith [(le_div_iff₀ hepos).mp hb_N, Real.exp_one_lt_d9]
  have hb_exp_N0 : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * b := by linarith [(le_div_iff₀ hepos).mp hb_N0, Real.exp_one_lt_d9]
  unfold IeInt; simp only [hab, ↓reduceIte]
  obtain ⟨hderivN, _, _, _⟩ := inv_log_prod_deriv_and_tv (N0 := N) he1 hab ha_exp hb_exp_N
  obtain ⟨hderivN0, _, _, _⟩ := inv_log_prod_deriv_and_tv (N0 := N0) he1 hab ha_exp hb_exp_N0
  have hcontN : ContinuousOn (fun t => 1 / (lg ((N : ℝ) - (e : ℝ) * t) * lg t)) (Set.Icc a b) :=
    fun t ht => (hderivN t ht).continuousAt.continuousWithinAt
  have hcontN0 : ContinuousOn (fun t => 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t)) (Set.Icc a b) :=
    fun t ht => (hderivN0 t ht).continuousAt.continuousWithinAt
  rw [← intervalIntegral.integral_sub (hcontN.intervalIntegrable_of_Icc (μ := volume) hab)
    (hcontN0.intervalIntegrable_of_Icc (μ := volume) hab), ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Set.uIoc a b,
      ‖1 / (lg ((N : ℝ) - (e : ℝ) * t) * lg t) - 1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t)‖ ≤ 2 * (H0 : ℝ) / X' := fun t ht => by
    rw [Set.uIoc_of_le hab] at ht; rw [Real.norm_eq_abs]
    have het : (e : ℝ) * t ≤ (e : ℝ) * b := mul_le_mul_of_nonneg_left ht.2 hepos.le
    have hu : X' / 2 ≤ (N : ℝ) - (e : ℝ) * t := by linarith [(le_div_iff₀ hepos).mp hb_N]
    have hv : X' / 2 ≤ (N0 : ℝ) - (e : ℝ) * t := by linarith [(le_div_iff₀ hepos).mp hb_N0]
    have hlg_u : 1 ≤ lg ((N : ℝ) - (e : ℝ) * t) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hlg_v : 1 ≤ lg ((N0 : ℝ) - (e : ℝ) * t) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hlg_t : 1 ≤ lg t := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [ht.1])
    set lu := lg ((N : ℝ) - (e : ℝ) * t); set lv := lg ((N0 : ℝ) - (e : ℝ) * t); set lt := lg t
    have hfac : 1 / (lu * lt) - 1 / (lv * lt) = (lv - lu) / (lu * lv * lt) := by
      have h1 : lu ≠ 0 := by linarith
      have h2 : lv ≠ 0 := by linarith
      have h3 : lt ≠ 0 := by linarith
      field_simp [h1, h2, h3]
    have hden : 1 ≤ lu * lv * lt := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hlg_u hlg_v) hlg_t
    rw [hfac, abs_div, abs_of_pos (show 0 < lu * lv * lt by linarith)]
    have hlr := abs_log_sub_log_le (m := X' / 2) (u := (N0 : ℝ) - (e : ℝ) * t) (v := (N : ℝ) - (e : ℝ) * t)
      (H := (H0 : ℝ)) (by linarith) hv hu (by
        rw [show ((N0 : ℝ) - (e : ℝ) * t) - ((N : ℝ) - (e : ℝ) * t) = -((N : ℝ) - (N0 : ℝ)) by ring, abs_neg]; exact hdiff)
    exact (div_le_self (abs_nonneg _) hden).trans (hlr.trans_eq (by ring))
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
  calc _ ≤ (2 * (H0 : ℝ) / X') * (b - a) := hbd
    _ ≤ (2 * (H0 : ℝ) / X') * (X' / (e : ℝ)) := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 2 * (H0 : ℝ) / (e : ℝ) := by field_simp [show X' ≠ 0 by linarith, hepos.ne']


lemma block_step_d_rN_diff
    {X' y a b : ℝ} (hy : 10 ≤ y) (hab : a ≤ b) (ha_ge_y : y ≤ a)
    {N0 N e : ℕ} (hN : 1 ≤ N) (he1 : 1 ≤ e)
    (hb_exp_N : rexp 1 ≤ (N : ℝ) - (e : ℝ) * b) (hlen : b - a ≤ X' / (e : ℝ))
    (hrN_e : rN N e ≤ 2 * lg (N0 : ℝ) + 1) (hlgN0_nn : 0 ≤ lg (N0 : ℝ)) :
    let Ie := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
    |(∑ q ∈ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) -
      rN N e * (∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)))| ≤
      (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + (2 / y) * (X' / (e : ℝ) + 1)) := by
  intro Ie
  rw [mul_sum, ← sum_sub_distrib, ← sum_filter_add_sum_filter_not Ie (fun q => q ∣ N)]
  have hdvd_part : |∑ q ∈ Ie.filter (fun q => q ∣ N), (rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) -
      rN N e * (1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))))| ≤ (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ)) := by
    calc |∑ q ∈ Ie.filter (fun q => q ∣ N), _|
        ≤ ∑ _q ∈ Ie.filter (fun q => q ∣ N), (2 * lg (N0 : ℝ) + 1) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => by
            have hqpr := (mem_filter.mp (mem_filter.mp hq).1).2
            have hqI := (mem_filter.mp (mem_filter.mp hq).1).1
            have hqle : (q : ℝ) ≤ b := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hqI).2
            have hlg : 1 ≤ lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) := by
              rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by nlinarith)
            rw [rN_mul_prime_eq_zero_of_dvd hqpr (mem_filter.mp hq).2, zero_div, zero_sub, abs_neg,
              abs_of_nonneg (mul_nonneg (rN_nonneg _ _) (div_nonneg zero_le_one (by linarith))), mul_one_div]
            exact (div_le_self (rN_nonneg _ _) hlg).trans hrN_e)
      _ = ((Ie.filter (fun q => q ∣ N)).card : ℝ) * (2 * lg (N0 : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * lg (N : ℝ)) * (2 * lg (N0 : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have hsub : Ie.filter (fun q => q ∣ N) ⊆ N.primeFactors := fun q hq =>
            Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).2, (mem_filter.mp hq).2, by omega⟩
          have hpow : 2 ^ N.primeFactors.card ≤ N :=
            calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
              _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
              _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
          have hlg : (N.primeFactors.card : ℝ) * lg 2 ≤ lg (N : ℝ) := by
            rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
          have hl2 : (1 : ℝ) / 2 < lg 2 := by
            rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
              Real.lt_log_iff_exp_lt (by positivity), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith [Real.exp_one_lt_d9]
          have hcard : ((Ie.filter (fun q => q ∣ N)).card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast card_le_card hsub
          nlinarith [show (0 : ℝ) ≤ (N.primeFactors.card : ℝ) by positivity]
      _ = _ := by ring
  have hndvd_part : |∑ q ∈ Ie.filter (fun q => ¬ q ∣ N), (rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) -
      rN N e * (1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))))| ≤ (2 * lg (N0 : ℝ) + 1) * ((2 / y) * (X' / (e : ℝ) + 1)) := by
    calc |∑ q ∈ Ie.filter (fun q => ¬ q ∣ N), _|
        ≤ ∑ _q ∈ Ie.filter (fun q => ¬ q ∣ N), (2 * lg (N0 : ℝ) + 1) * (2 / y) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => by
            have hqpr := (mem_filter.mp (mem_filter.mp hq).1).2
            have hqI := (mem_filter.mp (mem_filter.mp hq).1).1
            have hqgt : y < (q : ℝ) := ha_ge_y.trans_lt ((Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hqI).1)
            have hqle : (q : ℝ) ≤ b := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hqI).2
            have hlg : 1 ≤ lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) := by
              rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by nlinarith)
            have hq2 : 2 < q := by exact_mod_cast (show (2 : ℝ) < (q : ℝ) by linarith)
            rw [rN_mul_prime_of_not_dvd he1 hqpr hq2 (mem_filter.mp hq).2]
            split_ifs with hqe
            · rw [mul_one_div, sub_self, abs_zero]; positivity
            · have hfac : rN N e * (((q : ℝ) - 1) / ((q : ℝ) - 2)) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) -
                  rN N e * (1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) =
                  rN N e * (1 / ((q : ℝ) - 2)) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) := by
                field_simp [show (q : ℝ) - 2 ≠ 0 by linarith, show lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) ≠ 0 by linarith]; ring
              have hq2pos : 0 < (q : ℝ) - 2 := by linarith
              have hypos : 0 < y := by linarith
              rw [hfac, abs_of_nonneg (div_nonneg (mul_nonneg (rN_nonneg _ _) (by positivity)) (by linarith))]
              refine (div_le_self (mul_nonneg (rN_nonneg _ _) (by positivity)) hlg).trans ?_
              have hqinv : 1 / ((q : ℝ) - 2) ≤ 2 / y := by
                rw [div_le_div_iff₀ hq2pos hypos]; linarith
              exact mul_le_mul hrN_e hqinv (by positivity) (by linarith))
      _ = ((Ie.filter (fun q => ¬ q ∣ N)).card : ℝ) * ((2 * lg (N0 : ℝ) + 1) * (2 / y)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (X' / (e : ℝ) + 1) * ((2 * lg (N0 : ℝ) + 1) * (2 / y)) := by
          have hypos : 0 < y := by linarith
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : (Ie.filter (fun q => ¬ q ∣ N)).card ≤ ⌊b⌋₊ - ⌊a⌋₊ := by
            have := (card_filter_le Ie (fun q => ¬ q ∣ N)).trans (card_filter_le (Ioc ⌊a⌋₊ ⌊b⌋₊) Nat.Prime)
            rwa [Nat.card_Ioc] at this
          have hfl : (⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ) ≤ b - a + 1 := by
            linarith [Nat.floor_le (by linarith : 0 ≤ b), Nat.lt_floor_add_one a]
          have hcR : ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) ≤ b - a + 1 := by
            have hle_fl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
            rw [Nat.cast_sub hle_fl]; exact hfl
          exact ((by exact_mod_cast hc : _ ≤ ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ)).trans hcR).trans (by linarith)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by linarith)


lemma block_step_d_term
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (w : Statistic) {X' y : ℝ} (hX' : 100 ≤ X') (hy : 10 ≤ y)
    {N0 N H0 e : ℕ} (hN : 2 ≤ N) (hN0 : 2 ≤ N0) (he1 : 1 ≤ e) (heN0 : e ≤ N0)
    (hH0 : (H0 : ℝ) ≤ X' / 4) (hdiff : |(N : ℝ) - (N0 : ℝ)| ≤ (H0 : ℝ)) :
    let a := max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ))
    let b := min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ))
    let Se := (Icc 1 N).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
      inQ w e (q : ℝ) ∧ X' < (N : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N : ℝ) - (e : ℝ) * (q : ℝ) ≤ 2 * X')
    |(∑ q ∈ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - rN N e * IeInt N0 e a b| ≤
      3 * (2 * lg (N : ℝ) + 1) +
      (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + (2 / y) * (X' / (e : ℝ) + 1) +
        Real.sqrt ((N : ℝ) / (e : ℝ)) * (2 * lg (N : ℝ) + 1) +
        4 * (C_ap * Real.sqrt ((N : ℝ) / (e : ℝ)) * (lg (2 * (N : ℝ))) ^ 2 + 1) +
        2 * (H0 : ℝ) / (e : ℝ)) := by
  intro a b Se
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlgN0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
  have hlgN : 0 ≤ lg (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hrN_e : rN N e ≤ 2 * lg (N0 : ℝ) + 1 := by
    have h1 : rN N e ≤ rhoFn e := by unfold rN; split_ifs; exacts [le_rfl, rhoFn_nonneg e]
    exact h1.trans ((rhoFn_le he1).trans (by linarith [Real.log_le_log hepos (show (e : ℝ) ≤ (N0 : ℝ) by exact_mod_cast heN0)]))
  have hlo_lt : ((N0 : ℝ) - 4 * X') / (e : ℝ) < ((N : ℝ) - 2 * X') / (e : ℝ) :=
    div_lt_div_of_pos_right (by linarith [(abs_le.mp hdiff).1]) hepos
  have hhi_le : ((N : ℝ) - X') / (e : ℝ) ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp hdiff).2]) hepos.le
  have ha_ge_y : y ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  let Ie := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hSe_sub : Se \ Ie ⊆ {maxPrimeFac e, ⌊a⌋₊} := fun q hq => by
    rw [Finset.mem_sdiff] at hq
    rcases mem_filter.mp hq.1 with ⟨_, hpr, hqy, hmp, hQ, hgt, hle⟩
    have hqb : (q : ℝ) ≤ b := by
      dsimp only [b]; refine le_min ?_ ((le_div_iff₀ hepos).mpr (by linarith))
      unfold qHiEff; split_ifs with hu
      · exact ((le_div_iff₀ hepos).mpr (by linarith)).trans hhi_le
      · exact le_min (hQ.2.resolve_left hu) (((le_div_iff₀ hepos).mpr (by linarith)).trans hhi_le)
    have hq_le_a : (q : ℝ) ≤ a := by
      by_contra hlt; push Not at hlt
      exact hq.2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hlt, Nat.le_floor hqb⟩, hpr⟩)
    rw [mem_insert, mem_singleton]
    by_cases h1 : q = maxPrimeFac e
    · exact Or.inl h1
    · refine Or.inr ?_
      have hqa_ge : ((N : ℝ) - 2 * X') / (e : ℝ) ≤ (q : ℝ) := (div_le_iff₀ hepos).mpr (by linarith)
      have hq_eq : a = (q : ℝ) := le_antisymm (by
        dsimp only [a, qLoEff]
        exact max_le (max_le (max_le hQ.1.le hqy.le) (max_le (by exact_mod_cast hmp) (hlo_lt.le.trans hqa_ge))) hqa_ge) hq_le_a
      rw [hq_eq, Nat.floor_natCast]
  have hIe_sub : Ie \ Se ⊆ {⌊b⌋₊} := fun q hq => by
    rw [Finset.mem_sdiff] at hq; rcases mem_filter.mp hq.1 with ⟨hI, hpr⟩
    have hb0 : 0 ≤ b := by
      by_contra hn; push Not at hn; have h0 := Nat.floor_of_nonpos hn.le; have := (mem_Ioc.mp hI).1; have := (mem_Ioc.mp hI).2; omega
    have hqgt : a < (q : ℝ) := (Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hI).1
    have hqle : (q : ℝ) ≤ b := (Nat.le_floor_iff hb0).mp (mem_Ioc.mp hI).2
    have hqlo : qLoEff w e y N0 X' < (q : ℝ) := (le_max_left _ _).trans_lt hqgt
    have hq_2X : ((N : ℝ) - 2 * X') / (e : ℝ) < (q : ℝ) := (le_max_right _ _).trans_lt hqgt
    have hq_X : (q : ℝ) ≤ ((N : ℝ) - X') / (e : ℝ) := hqle.trans (min_le_right _ _)
    have hq_hi : (q : ℝ) ≤ qHiEff w e N0 X' := hqle.trans (min_le_left _ _)
    have hlo1 : w.qLo e < (q : ℝ) ∧ y < (q : ℝ) := max_lt_iff.mp (max_lt_iff.mp hqlo).1
    have hlo2 : (maxPrimeFac e : ℝ) < (q : ℝ) := (max_lt_iff.mp (max_lt_iff.mp hqlo).2).1
    have hQ : inQ w e (q : ℝ) := ⟨hlo1.1, by unfold qHiEff at hq_hi; split_ifs at hq_hi with hu; exacts [Or.inl hu, Or.inr (le_min_iff.mp hq_hi).1]⟩
    have heq_le : (e : ℝ) * (q : ℝ) ≤ (N : ℝ) - X' := by have := (le_div_iff₀ hepos).mp hq_X; linarith
    have heq_gt : (N : ℝ) - 2 * X' < (e : ℝ) * (q : ℝ) := by have := (div_lt_iff₀ hepos).mp hq_2X; linarith
    have hqN : q ≤ N := by
      have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      exact_mod_cast (show (q : ℝ) ≤ (N : ℝ) by nlinarith)
    have hnot_lt : ¬ X' < (N : ℝ) - (e : ℝ) * (q : ℝ) := fun hlt =>
      hq.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_lt.le, hqN⟩, hpr, hlo1.2, by exact_mod_cast hlo2.le, hQ, hlt, by linarith⟩)
    have hbeq : b = (q : ℝ) :=
      le_antisymm ((min_le_right _ _).trans ((div_le_iff₀' hepos).mpr (by linarith))) hqle
    rw [mem_singleton, hbeq, Nat.floor_natCast]
  have hterm_bd : ∀ q ∈ Se ∪ Ie, 0 ≤ rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) ∧
      rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) ≤ 2 * lg (N : ℝ) + 1 := fun q hq => by
    have hbound_q : X' ≤ (N : ℝ) - (e : ℝ) * (q : ℝ) ∧ 1 ≤ e * q ∧ e * q ≤ N := by
      rcases mem_union.mp hq with hS | hI
      · rcases mem_filter.mp hS with ⟨_, hpr, _, _, _, hgt, _⟩
        have h1 : e * q < N := by exact_mod_cast (show (e : ℝ) * (q : ℝ) < (N : ℝ) by linarith)
        exact ⟨hgt.le, by nlinarith [hpr.two_le], by omega⟩
      · rcases mem_filter.mp hI with ⟨hIo, hpr⟩
        have hb0 : 0 ≤ b := by
          by_contra hn; push Not at hn; have h0 := Nat.floor_of_nonpos hn.le; have := (mem_Ioc.mp hIo).1; have := (mem_Ioc.mp hIo).2; omega
        have hqle : (q : ℝ) ≤ ((N : ℝ) - X') / (e : ℝ) := ((Nat.le_floor_iff hb0).mp (mem_Ioc.mp hIo).2).trans (min_le_right _ _)
        have h1 : (e : ℝ) * (q : ℝ) ≤ (N : ℝ) - X' := by have := (le_div_iff₀ hepos).mp hqle; linarith
        have h2 : e * q ≤ N := by exact_mod_cast (show (e : ℝ) * (q : ℝ) ≤ (N : ℝ) by linarith)
        exact ⟨by linarith, by nlinarith [hpr.two_le], h2⟩
    have hlg : 1 ≤ lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hr1 : rN N (e * q) ≤ 2 * lg (N : ℝ) + 1 := by
      have hr : rN N (e * q) ≤ rhoFn (e * q) := by unfold rN; split_ifs; exacts [le_rfl, rhoFn_nonneg _]
      exact hr.trans ((rhoFn_le hbound_q.2.1).trans (by
        linarith [Real.log_le_log (by exact_mod_cast hbound_q.2.1) (show ((e * q : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hbound_q.2.2)]))
    exact ⟨div_nonneg (rN_nonneg _ _) (by linarith), (div_le_self (rN_nonneg _ _) hlg).trans hr1⟩
  have h1_end : |(∑ q ∈ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) -
      (∑ q ∈ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)))| ≤ 3 * (2 * lg (N : ℝ) + 1) := by
    have heq : (∑ q ∈ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) -
        (∑ q ∈ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) =
        (∑ q ∈ Se \ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) -
        (∑ q ∈ Ie \ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) := by
      have hA := sum_sdiff (s₁ := Se ∩ Ie) (s₂ := Se) inter_subset_left
        (f := fun q => rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)))
      have hB := sum_sdiff (s₁ := Ie ∩ Se) (s₂ := Ie) inter_subset_left
        (f := fun q => rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)))
      rw [sdiff_inter_self_left] at hA hB; rw [inter_comm Ie Se] at hB; linarith
    rw [heq]
    have hA : |∑ q ∈ Se \ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))| ≤ 2 * (2 * lg (N : ℝ) + 1) := by
      have hnn : 0 ≤ ∑ q ∈ Se \ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) :=
        sum_nonneg fun q hq => (hterm_bd q (mem_union_left _ (Finset.mem_sdiff.mp hq).1)).1
      rw [abs_of_nonneg hnn]
      calc (∑ q ∈ Se \ Ie, _) ≤ ∑ _q ∈ Se \ Ie, (2 * lg (N : ℝ) + 1) :=
            sum_le_sum fun q hq => (hterm_bd q (mem_union_left _ (Finset.mem_sdiff.mp hq).1)).2
        _ = ((Se \ Ie).card : ℝ) * (2 * lg (N : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * (2 * lg (N : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hc : (Se \ Ie).card ≤ 2 := (card_le_card hSe_sub).trans (card_insert_le _ _)
            exact_mod_cast hc
    have hB : |∑ q ∈ Ie \ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))| ≤ 1 * (2 * lg (N : ℝ) + 1) := by
      have hnn : 0 ≤ ∑ q ∈ Ie \ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) :=
        sum_nonneg fun q hq => (hterm_bd q (mem_union_right _ (Finset.mem_sdiff.mp hq).1)).1
      rw [abs_of_nonneg hnn]
      calc (∑ q ∈ Ie \ Se, _) ≤ ∑ _q ∈ Ie \ Se, (2 * lg (N : ℝ) + 1) :=
            sum_le_sum fun q hq => (hterm_bd q (mem_union_right _ (Finset.mem_sdiff.mp hq).1)).2
        _ = ((Ie \ Se).card : ℝ) * (2 * lg (N : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * (2 * lg (N : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hc : (Ie \ Se).card ≤ 1 := (card_le_card hIe_sub).trans_eq (card_singleton _)
            exact_mod_cast hc
    exact (abs_sub _ _).trans (by linarith)
  by_cases hab : a ≤ b
  · have ha_exp : rexp 1 ≤ a := by linarith [Real.exp_one_lt_d9]
    have hb_N : b ≤ ((N : ℝ) - X') / (e : ℝ) := min_le_right _ _
    have ha_N : ((N : ℝ) - 2 * X') / (e : ℝ) ≤ a := le_max_right _ _
    have hb_le_N : b ≤ (N : ℝ) / (e : ℝ) := hb_N.trans (div_le_div_of_nonneg_right (by linarith) hepos.le)
    have hlen : b - a ≤ X' / (e : ℝ) := by
      have : ((N : ℝ) - X') / (e : ℝ) - ((N : ℝ) - 2 * X') / (e : ℝ) = X' / (e : ℝ) := by ring
      linarith
    have hb_exp_N : rexp 1 ≤ (N : ℝ) - (e : ℝ) * b := by linarith [(le_div_iff₀ hepos).mp hb_N, Real.exp_one_lt_d9]
    have hb_exp_N0 : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * b := by linarith [(le_div_iff₀ hepos).mp (hb_N.trans hhi_le), Real.exp_one_lt_d9]
    have hlgN0_nn : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
    have h2_rN := block_step_d_rN_diff hy hab ha_ge_y (by omega) he1 hb_exp_N hlen hrN_e hlgN0_nn
    have h3_pnt : |(∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - IeInt N e a b| ≤
        Real.sqrt ((N : ℝ) / (e : ℝ)) * (2 * lg (N : ℝ) + 1) +
        4 * (C_ap * Real.sqrt ((N : ℝ) / (e : ℝ)) * (lg (2 * (N : ℝ))) ^ 2 + 1) := by
      have hba := prime_inv_log_ap_approx C_ap hCap hgrh he1 le_rfl (by simp : Nat.Coprime 0 1)
        hab ha_exp hb_exp_N ((le_div_iff₀ hepos).mp hlen) 0
      have hLHS : ‖((∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) - (IeInt N e a b : ℂ)‖ =
          |(∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - IeInt N e a b| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsum_eq : ((∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) =
          ∑ q ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => Nat.Prime q ∧ q % 1 = 0 % 1),
            ((1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp (0 * (e : ℝ) * (q : ℝ)) := by
        rw [Complex.ofReal_sum]
        refine sum_congr (by ext q; simp [Ie, Nat.mod_one]) fun q _ => ?_
        rw [zero_mul, zero_mul, show eExp 0 = 1 by unfold eExp; simp, mul_one]
      have hTe_eq : (((1 / (φ 1 : ℝ) : ℝ) : ℂ) * TeInt N e a b 0) = (IeInt N e a b : ℂ) := by
        unfold TeInt IeInt; simp only [hab, ↓reduceIte, Nat.totient_one, Nat.cast_one, div_one, Complex.ofReal_one, one_mul]
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [zero_mul, zero_mul, show eExp 0 = 1 by unfold eExp; simp, mul_one]
      rw [← hsum_eq, hTe_eq, hLHS, abs_zero, mul_zero, zero_mul, add_zero] at hba
      have hb_pos : 0 < b := by linarith
      have hb_N_le : b ≤ (N : ℝ) := hb_le_N.trans (div_le_self hNpos.le (by exact_mod_cast he1))
      have hsq : Real.sqrt b ≤ Real.sqrt ((N : ℝ) / (e : ℝ)) := Real.sqrt_le_sqrt hb_le_N
      have hlgb : lg b ≤ lg (N : ℝ) := Real.log_le_log hb_pos hb_N_le
      have hlg2b : lg (2 * ((1 : ℕ) : ℝ) * b) ≤ lg (2 * (N : ℝ)) := by
        simp only [Nat.cast_one, mul_one]; exact Real.log_le_log (by positivity) (by linarith)
      have hlg2b0 : 0 ≤ lg (2 * ((1 : ℕ) : ℝ) * b) := Real.log_nonneg (by simp; linarith)
      have hlgb0 : 0 ≤ 2 * lg b + 1 := by have := Real.log_nonneg (show (1 : ℝ) ≤ b by linarith); linarith
      have h1 : Real.sqrt b * (2 * lg b + 1) ≤ Real.sqrt ((N : ℝ) / (e : ℝ)) * (2 * lg (N : ℝ) + 1) := by gcongr
      have h2 : C_ap * Real.sqrt b * (lg (2 * ((1 : ℕ) : ℝ) * b)) ^ 2 ≤
          C_ap * Real.sqrt ((N : ℝ) / (e : ℝ)) * (lg (2 * (N : ℝ))) ^ 2 := by gcongr
      linarith
    have h4_int : |IeInt N e a b - IeInt N0 e a b| ≤ 2 * (H0 : ℝ) / (e : ℝ) :=
      IeInt_shift_bound hX' hab he1 ha_exp hb_N (hb_N.trans hhi_le) hlen hdiff
    have hcomb : |rN N e * (∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - rN N e * IeInt N0 e a b| ≤
        (2 * lg (N0 : ℝ) + 1) * (Real.sqrt ((N : ℝ) / (e : ℝ)) * (2 * lg (N : ℝ) + 1) +
          4 * (C_ap * Real.sqrt ((N : ℝ) / (e : ℝ)) * (lg (2 * (N : ℝ))) ^ 2 + 1) + 2 * (H0 : ℝ) / (e : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (rN_nonneg _ _)]
      have htri := (abs_sub_le _ (IeInt N e a b) _).trans (add_le_add h3_pnt h4_int)
      exact mul_le_mul hrN_e htri (abs_nonneg _) (by positivity)
    have htri_all : |(∑ q ∈ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - rN N e * IeInt N0 e a b| ≤
        |(∑ q ∈ Se, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - (∑ q ∈ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)))| +
        (|(∑ q ∈ Ie, rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - rN N e * (∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)))| +
          |rN N e * (∑ q ∈ Ie, 1 / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) - rN N e * IeInt N0 e a b|) :=
      (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
    linarith only [htri_all, h1_end, h2_rN, hcomb]
  · have hIe0 : Ie = ∅ := by
      ext q; simp only [Ie, mem_filter, mem_Ioc, notMem_empty, iff_false, not_and]; intro hI _; exfalso; apply hab
      have hb0 : 0 ≤ b := by
        by_contra hn; push Not at hn; have h0 := Nat.floor_of_nonpos hn.le; have := hI.1; have := hI.2; omega
      linarith [(Nat.floor_lt (by linarith)).mp hI.1, (Nat.le_floor_iff hb0).mp hI.2]
    have hInt0 : IeInt N0 e a b = 0 := by unfold IeInt; simp [hab]
    rw [hIe0, sum_empty, sub_zero] at h1_end
    rw [hInt0, mul_zero, sub_zero]
    have hnn : 0 ≤ (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + (2 / y) * (X' / (e : ℝ) + 1) +
        Real.sqrt ((N : ℝ) / (e : ℝ)) * (2 * lg (N : ℝ) + 1) +
        4 * (C_ap * Real.sqrt ((N : ℝ) / (e : ℝ)) * (lg (2 * (N : ℝ))) ^ 2 + 1) +
        2 * (H0 : ℝ) / (e : ℝ)) := by positivity
    linarith


lemma block_step_d
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (w : Statistic) {X' y : ℝ} (hX' : 100 ≤ X') (hy : 10 ≤ y)
    {N0 N H0 : ℕ} (hN : 2 ≤ N) (hN0 : 2 ≤ N0)
    (hH0 : (H0 : ℝ) ≤ X' / 4) (hdiff : |(N : ℝ) - (N0 : ℝ)| ≤ (H0 : ℝ)) :
    let M := ⌊(N0 : ℝ) / y⌋₊
    |Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ)) -
      (∑ e ∈ Icc 1 M, w.cstar e * Sstar N * rN N e *
        IeInt N0 e (max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ)))
          (min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ))))| ≤
      (4 * lg (N : ℝ) + 2) * (3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
        (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
          (2 * X' / y + 2 * (H0 : ℝ)) * (lg (N0 : ℝ) + 1) +
          2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2))) := by
  intro M
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by positivity
  have hlgN : 0 ≤ lg (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlgN0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
  have hbij : (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ)) =
      ∑ e ∈ Icc 1 M, w.cstar e *
        ∑ q ∈ (Icc 1 N).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
            inQ w e (q : ℝ) ∧ X' < (N : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N : ℝ) - (e : ℝ) * (q : ℝ) ≤ 2 * X'),
          rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ)) := by
    let S := (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ) ∧
      inQ w (ePart n) (maxPrimeFac n : ℝ))
    have h1 : (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ)) =
        ∑ n ∈ S, w.cstar (ePart n) * (rN N n / lg ((N : ℝ) - (n : ℝ))) := by
      have hSsub : S ⊆ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ)) :=
        fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1, (mem_filter.mp hn).2.2.1⟩
      have hzero : ∀ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
          n ∉ S → rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ) = 0 := fun n hn hnot => by
        have hnQ : ¬ inQ w (ePart n) (maxPrimeFac n : ℝ) := fun hQ =>
          hnot (mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1, (mem_filter.mp hn).2.2, hQ⟩)
        simp [evalStat, hnQ]
      rw [← sum_subset hSsub hzero]
      refine sum_congr rfl fun n hn => ?_
      have hnI := mem_Icc.mp (mem_filter.mp hn).1
      have hQ := (mem_filter.mp hn).2.2.2
      unfold evalStat; simp only [hnI.1, ↓reduceIte, hQ, Nat.cast_sub (by omega : n ≤ N)]; ring
    rw [h1, ← sum_fiberwise_of_maps_to (g := ePart) (t := Icc 1 M) (fun n hn => by
      have hnI := mem_Icc.mp (mem_filter.mp hn).1
      obtain ⟨he1, _, _, hmul⟩ := eq_ePart_mul_maxPrimeFac hnI.1
      have hgt : X' < ((N - n : ℕ) : ℝ) := (Nat.floor_lt (by linarith)).mp (mem_Ioc.mp (mem_filter.mp hn).2.1).1
      rw [Nat.cast_sub (by omega)] at hgt
      have hnN0 : (n : ℝ) < (N0 : ℝ) := by linarith [(abs_le.mp hdiff).2]
      have hqy := (mem_filter.mp hn).2.2.1
      have hmulR : (ePart n : ℝ) * (maxPrimeFac n : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      have hle : (ePart n : ℝ) * y ≤ (N0 : ℝ) := by nlinarith [show (0 : ℝ) ≤ (ePart n : ℝ) by positivity]
      exact mem_Icc.mpr ⟨he1, Nat.le_floor ((le_div_iff₀ (by linarith)).mpr hle)⟩)]
    refine sum_congr rfl fun e he => ?_
    have he1 := (mem_Icc.mp he).1; rw [mul_sum]
    refine sum_bij' (fun n _ => maxPrimeFac n) (fun q _ => e * q) ?_ ?_ ?_ ?_ ?_
    · intro n hn; rcases mem_filter.mp hn with ⟨hnS, rfl⟩
      have hnI := mem_Icc.mp (mem_filter.mp hnS).1
      obtain ⟨_, hqpr, hmp, hmul⟩ := eq_ePart_mul_maxPrimeFac hnI.1
      have hI := mem_Ioc.mp (mem_filter.mp hnS).2.1
      have hgt : X' < ((N - n : ℕ) : ℝ) := (Nat.floor_lt (by linarith)).mp hI.1
      have hle : ((N - n : ℕ) : ℝ) ≤ 2 * X' := (Nat.le_floor_iff (by linarith)).mp hI.2
      rw [Nat.cast_sub (by omega)] at hgt hle
      have hmulR : (ePart n : ℝ) * (maxPrimeFac n : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      have hqN : maxPrimeFac n ≤ N := le_trans ((Nat.le_mul_of_pos_left _ he1).trans_eq hmul) (by omega)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqpr.one_lt.le, hqN⟩, hqpr, (mem_filter.mp hnS).2.2.1, hmp,
        (mem_filter.mp hnS).2.2.2, by linarith, by linarith⟩
    · intro q hq; rcases mem_filter.mp hq with ⟨_, hqpr, hqy, hmp, hQ, hgt, hle⟩
      obtain ⟨hmax, hep⟩ := maxPrimeFac_mul_prime he1 hqpr hmp
      have heq_lt : e * q + 2 ≤ N := by
        have h1 : (e : ℝ) * (q : ℝ) + 2 ≤ (N : ℝ) := by linarith
        exact_mod_cast h1
      have heq2 : 2 ≤ e * q := by nlinarith [hqpr.two_le]
      have hsub_cast : ((N - e * q : ℕ) : ℝ) = (N : ℝ) - (e : ℝ) * (q : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨heq2, by omega⟩,
        mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr (by rw [hsub_cast]; exact hgt),
          (Nat.le_floor_iff (by linarith)).mpr (by rw [hsub_cast]; exact hle)⟩,
        by rw [hmax]; exact hqy, by rw [hep, hmax]; exact hQ⟩, hep⟩
    · intro n hn; rcases mem_filter.mp hn with ⟨hnS, rfl⟩
      exact (eq_ePart_mul_maxPrimeFac (mem_Icc.mp (mem_filter.mp hnS).1).1).2.2.2
    · intro q hq; exact (maxPrimeFac_mul_prime he1 (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2.2.1).1
    · intro n hn; rcases mem_filter.mp hn with ⟨hnS, rfl⟩
      have hmul := (eq_ePart_mul_maxPrimeFac (mem_Icc.mp (mem_filter.mp hnS).1).1).2.2.2
      have hmulR : (ePart n : ℝ) * (maxPrimeFac n : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      rw [hmul, hmulR]
  have hfac : Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ)) -
      (∑ e ∈ Icc 1 M, w.cstar e * Sstar N * rN N e *
        IeInt N0 e (max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ)))
          (min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ)))) =
      Sstar N * ∑ e ∈ Icc 1 M, w.cstar e *
        ((∑ q ∈ (Icc 1 N).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
            inQ w e (q : ℝ) ∧ X' < (N : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N : ℝ) - (e : ℝ) * (q : ℝ) ≤ 2 * X'),
          rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) -
          rN N e * IeInt N0 e (max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ)))
            (min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ)))) := by
    rw [hbij, mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun e _ => by ring
  rw [hfac, abs_mul, abs_of_nonneg (Sstar_nonneg N)]
  have hMle : (M : ℝ) ≤ (N0 : ℝ) / y := Nat.floor_le (by positivity)
  have hMleN0 : M ≤ N0 := by exact_mod_cast (hMle.trans (div_le_self hN0pos.le (by linarith)))
  let diffE : ℕ → ℝ := fun e =>
    (∑ q ∈ (Icc 1 N).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
        inQ w e (q : ℝ) ∧ X' < (N : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N : ℝ) - (e : ℝ) * (q : ℝ) ≤ 2 * X'),
      rN N (e * q) / lg ((N : ℝ) - (e : ℝ) * (q : ℝ))) -
    rN N e * IeInt N0 e (max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ)))
      (min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ)))
  have hsum_bd : |∑ e ∈ Icc 1 M, w.cstar e * diffE e| ≤
      3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
      (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
        (2 * X' / y + 2 * (H0 : ℝ)) * (lg (N0 : ℝ) + 1) +
        2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2)) := by
    have heach : ∀ e ∈ Icc 1 M, |w.cstar e * diffE e| ≤
        (3 * (2 * lg (N : ℝ) + 1) + (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + 4 + 2 / y)) +
        ((2 * lg (N0 : ℝ) + 1) * (2 * X' / y + 2 * (H0 : ℝ))) * (1 / (e : ℝ)) +
        ((2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2) * Real.sqrt (N : ℝ)) *
          (1 / Real.sqrt (e : ℝ)) := fun e he => by
      have he1 := (mem_Icc.mp he).1; have heN0 := (mem_Icc.mp he).2.trans hMleN0
      have hbt := block_step_d_term C_ap hCap hgrh w hX' hy hN hN0 he1 heN0 hH0 hdiff
      dsimp only at hbt
      calc |w.cstar e * diffE e| = |w.cstar e| * |diffE e| := abs_mul _ _
        _ ≤ 1 * |diffE e| := mul_le_mul_of_nonneg_right (w.hc_bound e) (abs_nonneg _)
        _ = |diffE e| := one_mul _
        _ ≤ _ := hbt.trans_eq (by rw [Real.sqrt_div hNpos.le]; ring)
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum heach)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    have hhar : (∑ e ∈ Icc 1 M, (1 : ℝ) / (e : ℝ)) ≤ lg (N0 : ℝ) + 1 := (harmonic_Icc_le M).trans (by
      by_cases hM0 : M = 0
      · dsimp only [lg]; rw [hM0, Nat.cast_zero, Real.log_zero]; linarith
      · exact add_le_add (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hM0) (by exact_mod_cast hMleN0)) le_rfl)
    have hsq : (∑ e ∈ Icc 1 M, (1 : ℝ) / Real.sqrt (e : ℝ)) ≤ 2 * Real.sqrt ((N0 : ℝ) / y) :=
      (sum_inv_sqrt_Icc_le M).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMle) zero_le_two)
    have hsq_eq : Real.sqrt (N : ℝ) * (2 * Real.sqrt ((N0 : ℝ) / y)) = 2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) := by
      rw [mul_left_comm, ← Real.sqrt_mul hNpos.le, mul_div_assoc]
    have hc1 : 0 ≤ 3 * (2 * lg (N : ℝ) + 1) + (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + 4 + 2 / y) := by positivity
    have hc2 : 0 ≤ (2 * lg (N0 : ℝ) + 1) * (2 * X' / y + 2 * (H0 : ℝ)) := by positivity
    have hc3 : 0 ≤ (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2) * Real.sqrt (N : ℝ) := by positivity
    have hb1 := mul_le_mul_of_nonneg_right hMle hc1
    have hb2 := mul_le_mul_of_nonneg_left hhar hc2
    have hb3 := mul_le_mul_of_nonneg_left hsq hc3
    have hrhs_eq : (N0 : ℝ) / y * (3 * (2 * lg (N : ℝ) + 1) + (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + 4 + 2 / y)) +
        (2 * lg (N0 : ℝ) + 1) * (2 * X' / y + 2 * (H0 : ℝ)) * (lg (N0 : ℝ) + 1) +
        (2 * lg (N0 : ℝ) + 1) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2) *
          (Real.sqrt (N : ℝ) * (2 * Real.sqrt ((N0 : ℝ) / y))) =
        3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
        (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
          (2 * X' / y + 2 * (H0 : ℝ)) * (lg (N0 : ℝ) + 1) +
          2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2)) := by
      rw [hsq_eq]; ring
    linarith
  exact mul_le_mul (Sstar_le (by omega)) hsum_bd (abs_nonneg _) (by linarith)


lemma dyadic_blocks_partition (X m : ℕ) :
    let Xb : ℕ → ℝ := fun j => (X : ℝ) / (2 : ℝ) ^ j
    let D : ℕ → Finset ℕ := fun j => Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊
    (range (m + 1) : Set ℕ).PairwiseDisjoint D ∧
    (range (m + 1)).biUnion D = Ioc ⌊Xb m⌋₊ (2 * X) := by
  intro Xb D
  induction m with
  | zero =>
    refine ⟨by simp [Set.PairwiseDisjoint], ?_⟩
    have h0 : ⌊2 * Xb 0⌋₊ = 2 * X := by
      dsimp only [Xb]; rw [pow_zero, div_one]; exact_mod_cast Nat.floor_natCast (2 * X)
    simp [D, h0]
  | succ k ih =>
    have hstep : 2 * Xb (k + 1) = Xb k := by dsimp only [Xb]; rw [pow_succ]; ring
    have hmono : Xb (k + 1) ≤ Xb k := by
      dsimp only [Xb]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity])
    have hle2X : Xb k ≤ (2 * X : ℕ) := by
      dsimp only [Xb]; push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h2 : (X : ℝ) / (2 : ℝ) ^ k ≤ (X : ℝ) := div_le_self (by positivity) h1
      linarith
    have hfl1 : ⌊Xb (k + 1)⌋₊ ≤ ⌊Xb k⌋₊ := Nat.floor_mono hmono
    have hfl2 : ⌊Xb k⌋₊ ≤ 2 * X := Nat.floor_le_of_le hle2X
    have hunion : (range (k + 2)).biUnion D = Ioc ⌊Xb (k + 1)⌋₊ (2 * X) := by
      rw [range_add_one, biUnion_insert, ih.2]
      ext n; simp only [D, hstep, mem_union, mem_Ioc]; omega
    refine ⟨?_, hunion⟩
    intro j1 hj1 j2 hj2 hne
    rw [mem_coe, mem_range] at hj1 hj2
    by_cases h1 : j1 = k + 1
    · subst h1
      have h2 : j2 ∈ range (k + 1) := mem_range.mpr (by omega)
      have hsub : D j2 ⊆ Ioc ⌊Xb k⌋₊ (2 * X) := by rw [← ih.2]; exact subset_biUnion_of_mem D h2
      refine disjoint_left.mpr fun n hn1 hn2 => ?_
      have ha := mem_Ioc.mp hn1; rw [hstep] at ha
      have hb := mem_Ioc.mp (hsub hn2); omega
    · by_cases h2 : j2 = k + 1
      · subst h2
        have h1' : j1 ∈ range (k + 1) := mem_range.mpr (by omega)
        have hsub : D j1 ⊆ Ioc ⌊Xb k⌋₊ (2 * X) := by rw [← ih.2]; exact subset_biUnion_of_mem D h1'
        refine disjoint_left.mpr fun n hn1 hn2 => ?_
        have ha := mem_Ioc.mp (hsub hn1)
        have hb := mem_Ioc.mp hn2; rw [hstep] at hb; omega
      · exact ih.1 (mem_coe.mpr (mem_range.mpr (by omega))) (mem_coe.mpr (mem_range.mpr (by omega))) hne


lemma lhs_rhs_dyadic_decomp (w : Statistic) {X N m : ℕ} {y : ℝ}
    (hX : 16 ≤ X) (hXN : X ≤ N) (hN2X : N ≤ 2 * X) :
    let Xb : ℕ → ℝ := fun j => (X : ℝ) / (2 : ℝ) ^ j
    let D : ℕ → Finset ℕ := fun j => Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊
    let Sm : ℕ := ((Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)).card
    |(∑ p ∈ (range N).filter Nat.Prime, evalStat w (N - p)) -
      ∑ j ∈ range (m + 1), ∑ p ∈ (D j).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p)| ≤ Xb m + (Sm : ℝ) ∧
    |Sstar N * (∑ n ∈ Icc 2 (N - 2), rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ)) -
      ∑ j ∈ range (m + 1), Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ D j ∧ y < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))| ≤
      (4 * lg (2 * (X : ℝ)) + 2) ^ 2 * (Xb m + (Sm : ℝ)) := by
  intro Xb D Sm
  obtain ⟨hpair, hunion⟩ := dyadic_blocks_partition X m
  have hXb0 : 0 ≤ Xb m := by dsimp only [Xb]; positivity
  have hSm_set := (Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)
  constructor
  · have hsum_j : (∑ j ∈ range (m + 1), ∑ p ∈ (D j).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p)) =
        ∑ p ∈ (Ioc ⌊Xb m⌋₊ (2 * X)).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
          evalStat w (N - p) := by
      have hpd : (range (m + 1) : Set ℕ).PairwiseDisjoint
          (fun j => (D j).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ))) :=
        fun j1 h1 j2 h2 hne => (hpair h1 h2 hne).mono (filter_subset _ _) (filter_subset _ _)
      rw [← sum_biUnion hpd, ← filter_biUnion, hunion]
    have hsub_eq : (Ioc ⌊Xb m⌋₊ (2 * X)).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)) =
        ((range N).filter Nat.Prime).filter (fun p => ⌊Xb m⌋₊ < p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)) := by
      ext p; simp only [mem_filter, mem_Ioc, mem_range]; constructor
      · rintro ⟨⟨h1, _⟩, hpr, h2, h3⟩; exact ⟨⟨by omega, hpr⟩, h1, h2, h3⟩
      · rintro ⟨⟨_, hpr⟩, h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, hpr, h2, h3⟩
    rw [hsum_j, hsub_eq]
    have hsp := sum_filter_add_sum_filter_not ((range N).filter Nat.Prime)
      (fun p => ⌊Xb m⌋₊ < p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)) (fun p => evalStat w (N - p))
    rw [← hsp, add_sub_cancel_left]
    let R := ((range N).filter Nat.Prime).filter (fun p => p + 2 ≤ N ∧ (p ≤ ⌊Xb m⌋₊ ∨ (maxPrimeFac (N - p) : ℝ) ≤ y))
    have hRsub : R ⊆ ((range N).filter Nat.Prime).filter (fun p => ¬ (⌊Xb m⌋₊ < p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ))) :=
      fun p hp => by
        rw [mem_filter] at hp ⊢; refine ⟨hp.1, fun ⟨h1, _, h3⟩ => ?_⟩
        rcases hp.2.2 with hle | hy; exact absurd hle (not_le.mpr h1); linarith
    have hzero : ∀ p ∈ ((range N).filter Nat.Prime).filter (fun p => ¬ (⌊Xb m⌋₊ < p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ))),
        p ∉ R → evalStat w (N - p) = 0 := fun p hp hnot => by
      have hlt : ¬ p + 2 ≤ N := fun h2 => hnot (by
        rw [mem_filter] at hp ⊢; refine ⟨hp.1, h2, ?_⟩
        by_cases h1 : p ≤ ⌊Xb m⌋₊
        · exact Or.inl h1
        · exact Or.inr (not_lt.mp fun hy => hp.2 ⟨by omega, h2, hy⟩))
      unfold evalStat; rw [ite_eq_right_iff]; intro h; omega
    rw [← sum_subset hRsub hzero]
    have hcard : R.card ≤ ⌊Xb m⌋₊ + Sm := by
      let R1 := R.filter (fun p => p ≤ ⌊Xb m⌋₊)
      let R2 := R.filter (fun p => (maxPrimeFac (N - p) : ℝ) ≤ y)
      have hRu : R ⊆ R1 ∪ R2 := fun p hp => by
        rcases (mem_filter.mp hp).2.2 with h1 | h2
        · exact mem_union_left R2 (mem_filter.mpr ⟨hp, h1⟩)
        · exact mem_union_right R1 (mem_filter.mpr ⟨hp, h2⟩)
      have hc1 : R1.card ≤ ⌊Xb m⌋₊ := by
        have hsub : R1 ⊆ Icc 1 ⌊Xb m⌋₊ := fun p hp => by
          have h1 := mem_filter.mp hp; have hpr := (mem_filter.mp (mem_filter.mp h1.1).1).2
          exact mem_Icc.mpr ⟨hpr.one_lt.le, h1.2⟩
        exact (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
      have hc2 : R2.card ≤ Sm := by
        have hinj : Set.InjOn (fun p => N - p) (R2 : Set ℕ) := fun p1 h1 p2 h2 heq => by
          dsimp only at heq
          have h1' := (mem_filter.mp (mem_filter.mp h1).1).2.1
          have h2' := (mem_filter.mp (mem_filter.mp h2).1).2.1; omega
        have hsub : R2.image (fun p => N - p) ⊆ (Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ y) := fun n hn => by
          rcases mem_image.mp hn with ⟨p, hp, rfl⟩
          have hp1 := (mem_filter.mp (mem_filter.mp hp).1).2.1
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (mem_filter.mp hp).2⟩
        exact (card_image_of_injOn hinj).symm.trans_le (card_le_card hsub)
      exact (card_le_card hRu).trans ((card_union_le R1 R2).trans (Nat.add_le_add hc1 hc2))
    calc |∑ p ∈ R, evalStat w (N - p)| ≤ ∑ _p ∈ R, (1 : ℝ) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => abs_evalStat_le_one w _)
      _ = (R.card : ℝ) := by simp
      _ ≤ (⌊Xb m⌋₊ : ℝ) + (Sm : ℝ) := by exact_mod_cast hcard
      _ ≤ Xb m + (Sm : ℝ) := add_le_add (Nat.floor_le hXb0) le_rfl
  · rw [← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg (Sstar_nonneg N)]
    have hsum_j : (∑ j ∈ range (m + 1), ∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ D j ∧ y < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ)) =
        ∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊Xb m⌋₊ (2 * X) ∧ y < (maxPrimeFac n : ℝ)),
          rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ) := by
      let F : ℕ → Finset ℕ := fun j => (Icc 2 (N - 2)).filter (fun n => N - n ∈ D j ∧ y < (maxPrimeFac n : ℝ))
      have hpd : (range (m + 1) : Set ℕ).PairwiseDisjoint F := fun j1 h1 j2 h2 hne =>
        disjoint_left.mpr fun n hn1 hn2 => disjoint_left.mp (hpair h1 h2 hne) (mem_filter.mp hn1).2.1 (mem_filter.mp hn2).2.1
      rw [← sum_biUnion hpd]
      refine sum_congr ?_ fun _ _ => rfl
      ext n; rw [← hunion]; simp only [F, mem_biUnion, mem_filter]; constructor
      · rintro ⟨j, hj, hnI, hDj, hy⟩; exact ⟨hnI, ⟨j, hj, hDj⟩, hy⟩
      · rintro ⟨hnI, ⟨j, hj, hDj⟩, hy⟩; exact ⟨j, hj, hnI, hDj, hy⟩
    rw [hsum_j]
    have hsp := sum_filter_add_sum_filter_not (Icc 2 (N - 2))
      (fun n => N - n ∈ Ioc ⌊Xb m⌋₊ (2 * X) ∧ y < (maxPrimeFac n : ℝ))
      (fun n => rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))
    rw [← hsp, add_sub_cancel_left]
    let R := (Icc 2 (N - 2)).filter (fun n => ¬ (N - n ∈ Ioc ⌊Xb m⌋₊ (2 * X) ∧ y < (maxPrimeFac n : ℝ)))
    have hcard : R.card ≤ ⌊Xb m⌋₊ + Sm := by
      let R1 := R.filter (fun n => N - n ≤ ⌊Xb m⌋₊)
      let R2 := R.filter (fun n => (maxPrimeFac n : ℝ) ≤ y)
      have hRu : R ⊆ R1 ∪ R2 := fun n hn => by
        have hnI := mem_Icc.mp (mem_filter.mp hn).1
        by_cases h1 : N - n ≤ ⌊Xb m⌋₊
        · exact mem_union_left R2 (mem_filter.mpr ⟨hn, h1⟩)
        · exact mem_union_right R1 (mem_filter.mpr ⟨hn, not_lt.mp fun hy => (mem_filter.mp hn).2 ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hy⟩⟩)
      have hc1 : R1.card ≤ ⌊Xb m⌋₊ := by
        have hinj : Set.InjOn (fun n => N - n) (R1 : Set ℕ) := fun n1 h1 n2 h2 heq => by
          dsimp only at heq
          have h1' := mem_Icc.mp (mem_filter.mp (mem_filter.mp h1).1).1
          have h2' := mem_Icc.mp (mem_filter.mp (mem_filter.mp h2).1).1; omega
        have hsub : R1.image (fun n => N - n) ⊆ Icc 1 ⌊Xb m⌋₊ := fun k hk => by
          rcases mem_image.mp hk with ⟨n, hn, rfl⟩
          have hnI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
          exact mem_Icc.mpr ⟨by omega, (mem_filter.mp hn).2⟩
        exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega))
      have hc2 : R2.card ≤ Sm := card_le_card fun n hn => by
        have hnI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (mem_filter.mp hn).2⟩
      exact (card_le_card hRu).trans ((card_union_le R1 R2).trans (Nat.add_le_add hc1 hc2))
    have hlg2 : (1 : ℝ) / 2 < lg 2 := by
      rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.lt_log_iff_exp_lt (by positivity), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith [Real.exp_one_lt_d9]
    have hSbd : Sstar N ≤ 4 * lg (2 * (X : ℝ)) + 2 :=
      (Sstar_le (by omega)).trans (by linarith [Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (show (N : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hN2X)])
    have hRbd : |∑ n ∈ R, rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ)| ≤ (4 * lg (2 * (X : ℝ)) + 2) * (Xb m + (Sm : ℝ)) := by
      calc |∑ n ∈ R, _| ≤ ∑ _n ∈ R, (4 * lg (2 * (X : ℝ)) + 2) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => by
            have hnI := mem_Icc.mp (mem_filter.mp hn).1
            have hlg_ge : (1 : ℝ) / 2 < lg ((N - n : ℕ) : ℝ) :=
              hlg2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N - n by omega)))
            have hrn : rN N n ≤ 2 * lg (2 * (X : ℝ)) + 1 := by
              have h1 : rN N n ≤ rhoFn n := by unfold rN; split_ifs; exacts [le_rfl, rhoFn_nonneg n]
              exact h1.trans ((rhoFn_le (by omega)).trans (by
                linarith [Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (show (n : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (show n ≤ 2 * X by omega))]))
            rw [abs_div, abs_mul, abs_of_nonneg (rN_nonneg N n), abs_of_pos (by linarith : 0 < lg ((N - n : ℕ) : ℝ)),
              div_le_iff₀ (by linarith)]
            have hnum : rN N n * |evalStat w n| ≤ 2 * lg (2 * (X : ℝ)) + 1 :=
              (mul_le_mul hrn (abs_evalStat_le_one w n) (abs_nonneg _) (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (show 1 ≤ 2 * X by omega))])).trans (by rw [mul_one])
            nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (show 1 ≤ 2 * X by omega))])
        _ = (R.card : ℝ) * (4 * lg (2 * (X : ℝ)) + 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Xb m + (Sm : ℝ)) * (4 * lg (2 * (X : ℝ)) + 2) := by
            have hlg0 : 0 ≤ lg (2 * (X : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
            exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard : (R.card : ℝ) ≤ (⌊Xb m⌋₊ : ℝ) + (Sm : ℝ)).trans
              (add_le_add (Nat.floor_le hXb0) le_rfl)) (by linarith)
        _ = _ := by ring
    have hlg0 : 0 ≤ lg (2 * (X : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
    calc Sstar N * |∑ n ∈ R, _| ≤ (4 * lg (2 * (X : ℝ)) + 2) * ((4 * lg (2 * (X : ℝ)) + 2) * (Xb m + (Sm : ℝ))) :=
          mul_le_mul hSbd hRbd (abs_nonneg _) (by linarith)
      _ = (4 * lg (2 * (X : ℝ)) + 2) ^ 2 * (Xb m + (Sm : ℝ)) := by ring


lemma sing_series_bridge :
    ∃ C_sing : ℝ, 0 < C_sing ∧ ∀ (N e : ℕ) (Q Y : ℝ), 1 ≤ N → 1 ≤ e → 1 ≤ Q → 2 ≤ Y →
      (∀ d : ℕ, 1 ≤ d → ‖BdTerm d e N‖ ≤ 1) ∧
      Summable (fun d : ℕ => ‖BdTerm d e N‖) ∧
      (∑' d : ℕ, BdTerm d e N) = ((Sstar N * rN N e : ℝ) : ℂ) ∧
      (∑ e' ∈ Icc 1 ⌊Y⌋₊, (1 / (e' : ℝ)) * (∑' d : ℕ, if Q < (d : ℝ) then ‖BdTerm d e' N‖ else 0)) ≤
        C_sing * Q ^ (-(1 / 2 : ℝ)) * lg Y * (5 : ℝ) ^ (N.primeFactors.card) := by
  rcases Conjectures.Goldbach.KcOmegaSingularSeriesV2 with ⟨C, hC, hall⟩
  refine ⟨C, hC, fun N e Q Y hN he hQ hY => ?_⟩
  rcases hall N e Q Y hN he hQ hY with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_, h4⟩
  rw [← Sbe_eq_Sstar_mul_rN hN he]; exact h3


lemma single_block_d_bound
    (C_ap : ℝ) (hCap : 0 < C_ap)
    {M1 U V X' : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    {X N0 N H0 : ℕ} (hX16 : 16 ≤ X) (hXN0 : X ≤ N0) (hN02X : N0 ≤ 2 * X)
    (hXN : X ≤ N) (hN2X : N ≤ 2 * X) (hX'100 : 100 ≤ X') (hX'X : X' ≤ (X : ℝ))
    (hL100 : 100 ≤ lg (X : ℝ)) (hH03 : (H0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3))
    (hasymp2 : (20000 * (C_ap * (U + 3) ^ 2 + 20)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 4 + M1) ≤
      Real.sqrt (rexp (Real.sqrt (lg (X : ℝ)))))
    (hasymp5 : 600 * (lg (X : ℝ)) ^ (M1 + 3) ≤ (X : ℝ) ^ ((2 : ℝ) / 3)) :
    let L := lg (X : ℝ); let y := rexp (Real.sqrt L)
    (4 * lg (N : ℝ) + 2) * (3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
      (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
        (2 * X' / y + 2 * (H0 : ℝ)) * (lg (N0 : ℝ) + 1) +
        2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2))) ≤
      (X : ℝ) / L ^ M1 := by
  intro L y
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (show 0 < N0 by omega)
  have hLpos : 0 < L := by linarith
  have hy10 : 10 ≤ y := by
    have hsq : 10 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    dsimp only [y]; linarith [Real.add_one_le_exp (Real.sqrt L)]
  have hy1 : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hlg2 : lg 2 ≤ 1 := by dsimp only [lg]; rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hlg2X : lg (2 * (X : ℝ)) ≤ 2 * L := by dsimp only [L, lg]; rw [Real.log_mul (by norm_num) hXpos.ne']; linarith
  have hlgN0 : lg (N0 : ℝ) ≤ 2 * L := (Real.log_le_log hN0pos (by exact_mod_cast hN02X)).trans hlg2X
  have hlgN : lg (N : ℝ) ≤ 2 * L := (Real.log_le_log hNpos (by exact_mod_cast hN2X)).trans hlg2X
  have hlg2N : lg (2 * (N : ℝ)) ≤ 3 * L := by dsimp only [lg]; rw [Real.log_mul (by norm_num) hNpos.ne']; linarith
  have hlgN0_nn : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
  have hlgN_nn : 0 ≤ lg (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlg2N_nn : 0 ≤ lg (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  have hN0R : (N0 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN02X
  have hNR : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
  have hy_sq : Real.sqrt y ≤ y := by nlinarith [Real.mul_self_sqrt (show 0 ≤ y by linarith)]
  have hN0y : (N0 : ℝ) / y ≤ 2 * ((X : ℝ) / Real.sqrt y) := by
    calc (N0 : ℝ) / y ≤ 2 * (X : ℝ) / y := div_le_div_of_nonneg_right hN0R (by linarith)
      _ ≤ 2 * (X : ℝ) / Real.sqrt y := div_le_div_of_nonneg_left (by positivity) (by linarith) hy_sq
      _ = 2 * ((X : ℝ) / Real.sqrt y) := by ring
  have hX'y : 2 * X' / y ≤ 2 * ((X : ℝ) / Real.sqrt y) := by
    calc 2 * X' / y ≤ 2 * (X : ℝ) / y := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 * (X : ℝ) / Real.sqrt y := div_le_div_of_nonneg_left (by positivity) (by linarith) hy_sq
      _ = 2 * ((X : ℝ) / Real.sqrt y) := by ring
  have hsqNN0 : Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) ≤ 2 * ((X : ℝ) / Real.sqrt y) := by
    rw [Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt ((N : ℝ) * (N0 : ℝ)) ≤ 2 * (X : ℝ) := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc Real.sqrt ((N : ℝ) * (N0 : ℝ)) / Real.sqrt y ≤ 2 * (X : ℝ) / Real.sqrt y := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg y)
      _ = 2 * ((X : ℝ) / Real.sqrt y) := by ring
  have hbr_y : 3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
      (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
        (2 * X' / y) * (lg (N0 : ℝ) + 1) +
        2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2)) ≤
      (720 * C_ap + 260) * L ^ 3 * ((X : ℝ) / Real.sqrt y) := by
    have ha : 3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) ≤ 30 * L * ((X : ℝ) / Real.sqrt y) := by
      have := mul_le_mul (show 3 * (2 * lg (N : ℝ) + 1) ≤ 15 * L by linarith only [hlgN, hL100]) hN0y (by positivity) (by linarith only [hL100])
      linarith only [this]
    have hb1 : (2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) ≤ 20 * L * ((X : ℝ) / Real.sqrt y) := by
      have h2y : 2 / y ≤ 1 := (div_le_one (by linarith only [hy10])).mpr (by linarith only [hy10])
      have := mul_le_mul (show 2 * lg (N : ℝ) + 4 + 2 / y ≤ 10 * L by linarith only [hlgN, h2y, hL100]) hN0y (by positivity) (by linarith only [hL100])
      linarith only [this]
    have hb2 : (2 * X' / y) * (lg (N0 : ℝ) + 1) ≤ 6 * L * ((X : ℝ) / Real.sqrt y) := by
      have := mul_le_mul hX'y (show lg (N0 : ℝ) + 1 ≤ 3 * L by linarith only [hlgN0, hL100]) (by positivity) (by positivity)
      linarith only [this]
    have hb3 : 2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2) ≤
        (144 * C_ap + 20) * L ^ 2 * ((X : ℝ) / Real.sqrt y) := by
      have hsq2N : (lg (2 * (N : ℝ))) ^ 2 ≤ 9 * L ^ 2 := by have := pow_le_pow_left₀ hlg2N_nn hlg2N 2; linarith only [this]
      have hsum : 2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2 ≤ (36 * C_ap + 5) * L ^ 2 := by
        have hL1 : L ≤ L ^ 2 := by nlinarith only [hL100]
        have h1 : 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2 ≤ 36 * C_ap * L ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq2N (show 0 ≤ 4 * C_ap by linarith only [hCap]); linarith only [this]
        linarith only [hlgN, hL100, hL1, h1]
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hsqNN0 zero_le_two) hsum (by positivity) (by positivity)
      linarith only [hprod]
    have hXy0 : 0 ≤ (X : ℝ) / Real.sqrt y := by positivity
    have hmid : (2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) + (2 * X' / y) * (lg (N0 : ℝ) + 1) +
        2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2) ≤
        (144 * C_ap + 46) * L ^ 2 * ((X : ℝ) / Real.sqrt y) := by
      have hL1 : L ≤ L ^ 2 := by nlinarith only [hL100]
      have h26 := mul_le_mul_of_nonneg_right (show 26 * L ≤ 26 * L ^ 2 by linarith only [hL1]) hXy0
      linarith only [hb1, hb2, hb3, h26]
    have hprod2 := mul_le_mul (show 2 * lg (N0 : ℝ) + 1 ≤ 5 * L by linarith only [hlgN0, hL100]) hmid (by positivity) (by linarith only [hL100])
    have hL3 : L ≤ L ^ 3 := by
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL100]
      nlinarith only [hL100, hL2, show L ^ 3 = L * L ^ 2 by ring]
    have h30 := mul_le_mul_of_nonneg_right (show 30 * L ≤ 30 * L ^ 3 by linarith only [hL3]) hXy0
    have hprod2_eq : 5 * L * ((144 * C_ap + 46) * L ^ 2 * ((X : ℝ) / Real.sqrt y)) =
        (720 * C_ap + 230) * L ^ 3 * ((X : ℝ) / Real.sqrt y) := by ring
    linarith only [ha, hprod2, h30, hprod2_eq]
  have hpart_y : (4 * lg (N : ℝ) + 2) * (3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
      (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
        (2 * X' / y) * (lg (N0 : ℝ) + 1) +
        2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2))) ≤
      (X : ℝ) / (2 * L ^ M1) := by
    have h1 := mul_le_mul (show 4 * lg (N : ℝ) + 2 ≤ 10 * L by linarith only [hlgN, hL100]) hbr_y (by positivity) (by linarith only [hL100])
    have hL4 : L ^ (4 : ℝ) = L ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : L ^ (4 + M1) = L ^ 4 * L ^ M1 := by rw [Real.rpow_add hLpos, hL4]
    have hpow_le : L ^ (4 + M1) ≤ L ^ (3 * U + 2 * V + 4 + M1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hU, hV])
    have hU9 : (9 : ℝ) ≤ (U + 3) ^ 2 := by nlinarith only [hU]
    have hcoef : 2 * (10 * (720 * C_ap + 260)) ≤ 20000 * (C_ap * (U + 3) ^ 2 + 20) := by nlinarith only [hU9, hCap]
    rw [le_div_iff₀ (by positivity)]
    have h2 : (2 * (10 * (720 * C_ap + 260))) * L ^ (4 + M1) ≤ Real.sqrt y :=
      (mul_le_mul hcoef hpow_le (by positivity) (by positivity)).trans hasymp2
    have h3 : (10 * L * ((720 * C_ap + 260) * L ^ 3 * ((X : ℝ) / Real.sqrt y))) * (2 * L ^ M1) =
        ((2 * (10 * (720 * C_ap + 260))) * L ^ (4 + M1)) / Real.sqrt y * (X : ℝ) := by rw [hpow]; ring
    have h4 : ((2 * (10 * (720 * C_ap + 260))) * L ^ (4 + M1)) / Real.sqrt y ≤ 1 := (div_le_one (by linarith only [hy1])).mpr h2
    have h5 := mul_le_mul_of_nonneg_right h4 hXpos.le
    have h6 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * L ^ M1 by positivity)
    linarith only [h3, h5, h6]
  have hpart_H : (4 * lg (N : ℝ) + 2) * ((2 * lg (N0 : ℝ) + 1) * (2 * (H0 : ℝ) * (lg (N0 : ℝ) + 1))) ≤
      (X : ℝ) / (2 * L ^ M1) := by
    have h1 : (4 * lg (N : ℝ) + 2) * ((2 * lg (N0 : ℝ) + 1) * (2 * (H0 : ℝ) * (lg (N0 : ℝ) + 1))) ≤
        (10 * L) * ((5 * L) * (2 * (X : ℝ) ^ ((1 : ℝ) / 3) * (3 * L))) := by gcongr <;> linarith
    have hL3 : L ^ (3 : ℝ) = L ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : L ^ (M1 + 3) = L ^ M1 * L ^ 3 := by rw [Real.rpow_add hLpos, hL3]
    have hXeq : (X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hasymp5 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 3))
    have h3 : (10 * L) * ((5 * L) * (2 * (X : ℝ) ^ ((1 : ℝ) / 3) * (3 * L))) * (2 * L ^ M1) =
        600 * L ^ (M1 + 3) * (X : ℝ) ^ ((1 : ℝ) / 3) := by rw [hpow]; ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * L ^ M1 by positivity)
    linarith only [h2, h3, h4, hXeq]
  have hsplit : (4 * lg (N : ℝ) + 2) * (3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
      (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
        (2 * X' / y + 2 * (H0 : ℝ)) * (lg (N0 : ℝ) + 1) +
        2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2))) =
      (4 * lg (N : ℝ) + 2) * (3 * (2 * lg (N : ℝ) + 1) * ((N0 : ℝ) / y) +
        (2 * lg (N0 : ℝ) + 1) * ((2 * lg (N : ℝ) + 4 + 2 / y) * ((N0 : ℝ) / y) +
          (2 * X' / y) * (lg (N0 : ℝ) + 1) +
          2 * Real.sqrt ((N : ℝ) * (N0 : ℝ) / y) * (2 * lg (N : ℝ) + 1 + 4 * C_ap * (lg (2 * (N : ℝ))) ^ 2))) +
      (4 * lg (N : ℝ) + 2) * ((2 * lg (N0 : ℝ) + 1) * (2 * (H0 : ℝ) * (lg (N0 : ℝ) + 1))) := by ring
  have hhalf : (X : ℝ) / (2 * L ^ M1) + (X : ℝ) / (2 * L ^ M1) = (X : ℝ) / L ^ M1 := by ring
  linarith


lemma single_block_c1_bound
    (C_ap : ℝ) (hCap : 0 < C_ap)
    {M1 U V X' : ℝ} (hUpos : 0 ≤ U) (hVpos : 0 ≤ V)
    {X N0 : ℕ} (hX16 : 16 ≤ X) (hXN0 : X ≤ N0) (hN02X : N0 ≤ 2 * X)
    (hX'100 : 100 ≤ X') (hX'X : X' ≤ (X : ℝ))
    (hL100 : 100 ≤ lg (X : ℝ)) (hL' : lg (X : ℝ) / 2 ≤ lg X')
    (hasymp1 : (2000 * (C_ap * (U + 3) ^ 2 + 10)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 3 + M1) ≤ Real.sqrt (X : ℝ))
    (hasymp2 : (20000 * (C_ap * (U + 3) ^ 2 + 20)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 4 + M1) ≤ Real.sqrt (rexp (Real.sqrt (lg (X : ℝ))))) :
    let L := lg (X : ℝ); let L' := lg X'; let y := rexp (Real.sqrt L)
    let Q := L' ^ U; let δ := L' ^ V / X'
    let Ef := Q * (2 * lg (2 * X') + 1) * lg (2 * X') +
      Q * (2 + 2 * Real.pi * δ * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * Q * X')) ^ 2 + 1)
    let Eg := (N0 : ℝ) / y + 2 * Q * (4 + 8 * Real.pi * δ * X') *
      (C_ap * Real.sqrt ((N0 : ℝ) ^ 2 / y) * (lg (2 * Q * (N0 : ℝ))) ^ 2 +
        Real.sqrt ((N0 : ℝ) ^ 2 / y) * (2 * lg (N0 : ℝ) + 2))
    2 * δ * Q ^ 2 * (4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg) ≤ (X : ℝ) / L ^ M1 := by
  intro L L' y Q δ Ef Eg
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (show 0 < N0 by omega)
  have hLpos : 0 < L := by linarith only [hL100]
  have hL'le : L' ≤ L := Real.log_le_log (by linarith only [hX'100]) hX'X
  have hL'1 : 1 ≤ L' := by linarith only [hL', hL100]
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hL'1 hUpos
  have hQle : Q ≤ L ^ U := Real.rpow_le_rpow (by linarith only [hL'1]) hL'le hUpos
  have hy10 : 10 ≤ y := by
    have hsq : 10 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith only [hL100]
    dsimp only [y]; linarith only [hsq, Real.add_one_le_exp (Real.sqrt L)]
  have hy1 : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hy10])
  have hlg2 : lg 2 ≤ 1 := by dsimp only [lg]; rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hlg2X : lg (2 * (X : ℝ)) ≤ 2 * L := by dsimp only [L, lg]; rw [Real.log_mul (by norm_num) hXpos.ne']; linarith only [hlg2, hL100]
  have hlg2X' : lg (2 * X') ≤ 2 * L := (Real.log_le_log (by linarith only [hX'100]) (by linarith only [hX'X])).trans hlg2X
  have hlgN0 : lg (N0 : ℝ) ≤ 2 * L := (Real.log_le_log hN0pos (by exact_mod_cast hN02X)).trans hlg2X
  have hlgL : lg L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hLpos]
  have hlg4LUX : lg (4 * L ^ U * (X : ℝ)) ≤ (U + 3) * L := by
    have h2 : lg (4 * L ^ U * (X : ℝ)) = lg 4 + U * lg L + L := by
      dsimp only [L, lg]
      rw [Real.log_mul (by positivity) hXpos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLpos]
    have h4 : lg 4 ≤ 2 * L := by
      dsimp only [lg]; rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith only [hlg2, hL100]
    nlinarith only [h2, h4, hlgL, hUpos]
  have hlg4QX' : lg (4 * Q * X') ≤ (U + 3) * L :=
    (Real.log_le_log (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hQle (by norm_num)) hX'X (by linarith only [hX'100]) (by positivity))).trans hlg4LUX
  have hlg2QN0 : lg (2 * Q * (N0 : ℝ)) ≤ (U + 3) * L := by
    have hN0R : (N0 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN02X
    have hle1 : 2 * Q * (N0 : ℝ) ≤ 4 * L ^ U * (X : ℝ) := by
      calc 2 * Q * (N0 : ℝ) ≤ 2 * L ^ U * (2 * (X : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQle zero_le_two) hN0R hN0pos.le (by positivity)
        _ = 4 * L ^ U * (X : ℝ) := by ring
    exact (Real.log_le_log (by positivity) hle1).trans hlg4LUX
  have hsq2X' : Real.sqrt (2 * X') ≤ 2 * Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_le_sqrt hX'X) (Real.sqrt_nonneg _) (by norm_num)
  have hδX' : δ * X' ≤ L ^ V := by
    dsimp only [δ]; rw [div_mul_cancel₀ _ (by linarith only [hX'100])]; exact Real.rpow_le_rpow (by linarith only [hL'1]) hL'le hVpos
  have hLV1 : 1 ≤ L ^ V := Real.one_le_rpow (by linarith only [hL100]) hVpos
  have hLU1 : 1 ≤ L ^ U := Real.one_le_rpow (by linarith only [hL100]) hUpos
  have hL2 : L ^ (2 : ℝ) = L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsqX1 : 1 ≤ Real.sqrt (X : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ X by omega))
  have hEf_bd : Ef ≤ (20 * C_ap * (U + 3) ^ 2 + 20) * L ^ (U + V + 2) * Real.sqrt (X : ℝ) := by
    dsimp only [Ef]
    have h0a : 0 ≤ lg (2 * X') := Real.log_nonneg (by linarith only [hX'100])
    have h0b : 0 ≤ lg (4 * Q * X') := Real.log_nonneg (by nlinarith only [hQ1, hX'100])
    have ht1 : Q * (2 * lg (2 * X') + 1) * lg (2 * X') ≤ 10 * L ^ (U + V + 2) * Real.sqrt (X : ℝ) := by
      have ha : (2 * lg (2 * X') + 1) * lg (2 * X') ≤ 10 * L ^ 2 := by nlinarith only [h0a, hlg2X', hL100]
      have hb : L ^ (U + V + 2) = L ^ U * L ^ V * L ^ 2 := by rw [Real.rpow_add hLpos, Real.rpow_add hLpos, hL2]
      have hc : Q * ((2 * lg (2 * X') + 1) * lg (2 * X')) ≤ L ^ U * (10 * L ^ 2) := mul_le_mul hQle ha (by positivity) (by positivity)
      have hd1 : L ^ U * L ^ 2 ≤ L ^ U * L ^ V * L ^ 2 := by
        have := mul_le_mul_of_nonneg_left hLV1 (show 0 ≤ L ^ U by positivity)
        have := mul_le_mul_of_nonneg_right this (sq_nonneg L); linarith only [this]
      have hd2 := mul_le_mul_of_nonneg_left hsqX1 (show 0 ≤ 10 * (L ^ U * L ^ V * L ^ 2) by positivity)
      rw [hb]; linarith only [hc, hd1, hd2]
    have ht2 : Q * (2 + 2 * Real.pi * δ * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * Q * X')) ^ 2 + 1) ≤
        (20 * C_ap * (U + 3) ^ 2 + 10) * L ^ (U + V + 2) * Real.sqrt (X : ℝ) := by
      have hpi : 2 + 2 * Real.pi * δ * X' ≤ 10 * L ^ V := by
        have h1 : 2 * Real.pi * (δ * X') ≤ 8 * L ^ V := by
          have := mul_le_mul (show 2 * Real.pi ≤ 8 by linarith only [Real.pi_lt_four]) hδX' (by positivity) (by norm_num)
          linarith only [this]
        linarith only [h1, hLV1]
      have hlg_sq : (lg (4 * Q * X')) ^ 2 ≤ (U + 3) ^ 2 * L ^ 2 := by
        have := pow_le_pow_left₀ h0b hlg4QX' 2; linarith only [this]
      have hbr : C_ap * Real.sqrt (2 * X') * (lg (4 * Q * X')) ^ 2 + 1 ≤
          (2 * C_ap * (U + 3) ^ 2 + 1) * L ^ 2 * Real.sqrt (X : ℝ) := by
        have h1 : C_ap * Real.sqrt (2 * X') * (lg (4 * Q * X')) ^ 2 ≤
            C_ap * (2 * Real.sqrt (X : ℝ)) * ((U + 3) ^ 2 * L ^ 2) := by gcongr
        have h2 : (1 : ℝ) ≤ L ^ 2 * Real.sqrt (X : ℝ) := by nlinarith only [hL100, hsqX1]
        linarith only [h1, h2]
      have hqpi : Q * (2 + 2 * Real.pi * δ * X') ≤ L ^ U * (10 * L ^ V) :=
        mul_le_mul hQle hpi (by positivity) (by positivity)
      have hprod := mul_le_mul hqpi hbr (by positivity) (by positivity)
      have hpow : L ^ (U + V + 2) = L ^ U * L ^ V * L ^ 2 := by rw [Real.rpow_add hLpos, Real.rpow_add hLpos, hL2]
      rw [hpow]; linarith only [hprod]
    linarith only [ht1, ht2]
  have hEg_bd : Eg ≤ (150 * C_ap * (U + 3) ^ 2 + 900) * L ^ (U + V + 2) * ((X : ℝ) / Real.sqrt y) := by
    dsimp only [Eg]
    have hN0R : (N0 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN02X
    have hsqN0 : Real.sqrt ((N0 : ℝ) ^ 2 / y) ≤ 2 * (X : ℝ) / Real.sqrt y := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
      exact div_le_div_of_nonneg_right hN0R (Real.sqrt_nonneg y)
    have hN0y : (N0 : ℝ) / y ≤ 2 * (X : ℝ) / Real.sqrt y := by
      have hys : Real.sqrt y ≤ y := by nlinarith only [hy1, Real.mul_self_sqrt (show 0 ≤ y by linarith only [hy10])]
      calc (N0 : ℝ) / y ≤ 2 * (X : ℝ) / y := div_le_div_of_nonneg_right hN0R (by linarith only [hy10])
        _ ≤ 2 * (X : ℝ) / Real.sqrt y := div_le_div_of_nonneg_left (by positivity) (by linarith only [hy1]) hys
    have h0b : 0 ≤ lg (2 * Q * (N0 : ℝ)) := by
      have hN2 : (2 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (show 2 ≤ N0 by omega)
      exact Real.log_nonneg (by nlinarith only [hQ1, hN2])
    have hpi : 4 + 8 * Real.pi * δ * X' ≤ 36 * L ^ V := by
      have h1 : 8 * Real.pi * (δ * X') ≤ 32 * L ^ V := by
        have := mul_le_mul (show 8 * Real.pi ≤ 32 by linarith only [Real.pi_lt_four]) hδX' (by positivity) (by norm_num)
        linarith only [this]
      linarith only [h1, hLV1]
    have hlg_sq : (lg (2 * Q * (N0 : ℝ))) ^ 2 ≤ (U + 3) ^ 2 * L ^ 2 := by
      have := pow_le_pow_left₀ h0b hlg2QN0 2; linarith only [this]
    have hbr : C_ap * Real.sqrt ((N0 : ℝ) ^ 2 / y) * (lg (2 * Q * (N0 : ℝ))) ^ 2 +
        Real.sqrt ((N0 : ℝ) ^ 2 / y) * (2 * lg (N0 : ℝ) + 2) ≤
        (2 * C_ap * (U + 3) ^ 2 + 12) * L ^ 2 * ((X : ℝ) / Real.sqrt y) := by
      have h1 : C_ap * Real.sqrt ((N0 : ℝ) ^ 2 / y) * (lg (2 * Q * (N0 : ℝ))) ^ 2 ≤
          C_ap * (2 * (X : ℝ) / Real.sqrt y) * ((U + 3) ^ 2 * L ^ 2) := by gcongr
      have h2 : Real.sqrt ((N0 : ℝ) ^ 2 / y) * (2 * lg (N0 : ℝ) + 2) ≤
          (2 * (X : ℝ) / Real.sqrt y) * (6 * L ^ 2) := by
        have hlg0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
        have h6 : 2 * lg (N0 : ℝ) + 2 ≤ 6 * L ^ 2 := by nlinarith only [hlgN0, hL100]
        exact mul_le_mul hsqN0 h6 (by linarith only [hlg0]) (by positivity)
      have heq : 2 * (X : ℝ) / Real.sqrt y = 2 * ((X : ℝ) / Real.sqrt y) := by ring
      rw [heq] at h1 h2; linarith only [h1, h2]
    have hqpi : 2 * Q * (4 + 8 * Real.pi * δ * X') ≤ 2 * L ^ U * (36 * L ^ V) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQle zero_le_two) hpi (by positivity) (by positivity)
    have hprod := mul_le_mul hqpi hbr (by positivity) (by positivity)
    have hpow : L ^ (U + V + 2) = L ^ U * L ^ V * L ^ 2 := by rw [Real.rpow_add hLpos, Real.rpow_add hLpos, hL2]
    have h1 : 2 * (X : ℝ) / Real.sqrt y ≤ 2 * L ^ (U + V + 2) * ((X : ℝ) / Real.sqrt y) := by
      have hL1 : 1 ≤ L ^ (U + V + 2) := Real.one_le_rpow (by linarith only [hL100]) (by linarith only [hUpos, hVpos])
      have hmul := mul_le_mul_of_nonneg_right (show 2 ≤ 2 * L ^ (U + V + 2) by linarith only [hL1]) (show 0 ≤ (X : ℝ) / Real.sqrt y by positivity)
      linarith only [hmul, show 2 * (X : ℝ) / Real.sqrt y = 2 * ((X : ℝ) / Real.sqrt y) by ring]
    have hbr_eq : 2 * L ^ U * (36 * L ^ V) * ((2 * C_ap * (U + 3) ^ 2 + 12) * L ^ 2 * ((X : ℝ) / Real.sqrt y)) =
        (144 * C_ap * (U + 3) ^ 2 + 864) * L ^ (U + V + 2) * ((X : ℝ) / Real.sqrt y) := by rw [hpow]; ring
    have hC_nn : 0 ≤ C_ap * (U + 3) ^ 2 * L ^ (U + V + 2) * ((X : ℝ) / Real.sqrt y) := by positivity
    have hL_nn : 0 ≤ L ^ (U + V + 2) * ((X : ℝ) / Real.sqrt y) := by positivity
    linarith only [hN0y, hprod, h1, hbr_eq, hC_nn, hL_nn]
  have hpre : 2 * δ * Q ^ 2 * (4 * X') ≤ 8 * L ^ (2 * U + V) := by
    have hQ2 : Q ^ 2 ≤ L ^ (2 * U) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hL'1] : 0 ≤ L'), Nat.cast_ofNat, mul_comm U 2]
      exact Real.rpow_le_rpow (by linarith only [hL'1]) hL'le (by linarith only [hUpos])
    have h1 : 2 * δ * Q ^ 2 * (4 * X') = 8 * (δ * X') * Q ^ 2 := by ring
    rw [h1, Real.rpow_add hLpos]
    have := mul_le_mul hδX' hQ2 (by positivity) (by positivity)
    linarith only [this]
  have hp1 : (2 * δ * Q ^ 2 * (4 * X')) * ((lg (N0 : ℝ) + 1) * Ef) ≤ (X : ℝ) / (2 * L ^ M1) := by
    have h3L : lg (N0 : ℝ) + 1 ≤ 3 * L := by linarith only [hlgN0, hL100]
    have hEf0 : 0 ≤ Ef := by dsimp only [Ef]; have : 0 ≤ lg (2 * X') := Real.log_nonneg (by linarith only [hX'100]); positivity
    have hlg0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
    have h1 : (2 * δ * Q ^ 2 * (4 * X')) * ((lg (N0 : ℝ) + 1) * Ef) ≤
        (8 * L ^ (2 * U + V)) * ((3 * L) * ((20 * C_ap * (U + 3) ^ 2 + 20) * L ^ (U + V + 2) * Real.sqrt (X : ℝ))) :=
      mul_le_mul hpre (mul_le_mul h3L hEf_bd hEf0 (by linarith only [hL100])) (by positivity) (by positivity)
    have hpow : L ^ (3 * U + 2 * V + 3 + M1) = L ^ (2 * U + V) * L * L ^ (U + V + 2) * L ^ M1 := by
      rw [← Real.rpow_add_one hLpos.ne', ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    rw [le_div_iff₀ (by positivity)]
    have hmul : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hcoef : 2 * (8 * 3 * (20 * C_ap * (U + 3) ^ 2 + 20)) ≤ 2000 * (C_ap * (U + 3) ^ 2 + 10) := by
      nlinarith only [hCap, sq_nonneg (U + 3)]
    have hLnn : 0 ≤ L ^ (3 * U + 2 * V + 3 + M1) * Real.sqrt (X : ℝ) := by positivity
    have h2 : 2 * ((8 * L ^ (2 * U + V)) * ((3 * L) * ((20 * C_ap * (U + 3) ^ 2 + 20) * L ^ (U + V + 2) * Real.sqrt (X : ℝ)))) * L ^ M1 =
        (2 * (8 * 3 * (20 * C_ap * (U + 3) ^ 2 + 20))) * (L ^ (3 * U + 2 * V + 3 + M1) * Real.sqrt (X : ℝ)) := by rw [hpow]; ring
    have h3 := mul_le_mul_of_nonneg_right hcoef hLnn
    have h4 := mul_le_mul_of_nonneg_right hasymp1 (Real.sqrt_nonneg (X : ℝ))
    have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * L ^ M1 by positivity)
    linarith only [h2, h3, h4, h5, hmul]
  have hp2 : (2 * δ * Q ^ 2 * (4 * X')) * Eg ≤ (X : ℝ) / (2 * L ^ M1) := by
    have hEg0 : 0 ≤ Eg := by dsimp only [Eg]; have : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega)); positivity
    have h1 : (2 * δ * Q ^ 2 * (4 * X')) * Eg ≤
        (8 * L ^ (2 * U + V)) * ((150 * C_ap * (U + 3) ^ 2 + 900) * L ^ (U + V + 2) * ((X : ℝ) / Real.sqrt y)) :=
      mul_le_mul hpre hEg_bd hEg0 (by positivity)
    have hpow : L ^ (3 * U + 2 * V + 2 + M1) = L ^ (2 * U + V) * L ^ (U + V + 2) * L ^ M1 := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    have hpow_le : L ^ (3 * U + 2 * V + 2 + M1) ≤ L ^ (3 * U + 2 * V + 4 + M1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by norm_num)
    have hcoef : 2 * (8 * (150 * C_ap * (U + 3) ^ 2 + 900)) ≤ 20000 * (C_ap * (U + 3) ^ 2 + 20) := by
      nlinarith only [hCap, sq_nonneg (U + 3)]
    rw [le_div_iff₀ (by positivity)]
    have h2 : (2 * (8 * (150 * C_ap * (U + 3) ^ 2 + 900))) * L ^ (3 * U + 2 * V + 2 + M1) ≤ Real.sqrt y :=
      (mul_le_mul hcoef hpow_le (by positivity) (by positivity)).trans hasymp2
    have h3 : ((8 * L ^ (2 * U + V)) * ((150 * C_ap * (U + 3) ^ 2 + 900) * L ^ (U + V + 2) * ((X : ℝ) / Real.sqrt y))) * (2 * L ^ M1) =
        ((2 * (8 * (150 * C_ap * (U + 3) ^ 2 + 900))) * L ^ (3 * U + 2 * V + 2 + M1)) / Real.sqrt y * (X : ℝ) := by rw [hpow]; ring
    have h4 : ((2 * (8 * (150 * C_ap * (U + 3) ^ 2 + 900))) * L ^ (3 * U + 2 * V + 2 + M1)) / Real.sqrt y ≤ 1 :=
      (div_le_one (by linarith only [hy1])).mpr h2
    have h5 := mul_le_mul_of_nonneg_right h4 hXpos.le
    have h6 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * L ^ M1 by positivity)
    linarith only [h3, h5, h6]
  have hsplit : 2 * δ * Q ^ 2 * (4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg) =
      (2 * δ * Q ^ 2 * (4 * X')) * ((lg (N0 : ℝ) + 1) * Ef) + (2 * δ * Q ^ 2 * (4 * X')) * Eg := by ring
  have hhalf : (X : ℝ) / (2 * L ^ M1) + (X : ℝ) / (2 * L ^ M1) = (X : ℝ) / L ^ M1 := by ring
  linarith only [hp1, hp2, hsplit, hhalf]

end
end MAM
end KcAAS
