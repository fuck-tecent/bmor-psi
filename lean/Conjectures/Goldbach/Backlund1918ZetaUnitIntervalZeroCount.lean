import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/-!
# Backlund (1918): Unit-interval zero count for the Riemann zeta function

Deduces `Nat.card {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1 ∧ riemannZeta s = 0} ≤ C * log T`
for all `T ≥ 2` directly from `Conjectures.Goldbach.ZetaZeroCountExplicit`.
-/

noncomputable section

open Complex Set
open scoped BigOperators

namespace Backlund1918

private lemma analyticOrderNatAt_zeta_pos {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    1 ≤ analyticOrderNatAt riemannZeta s := by
  have han : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hne0 : analyticOrderAt riemannZeta s ≠ 0 := by
    intro h0
    exact (han.analyticOrderAt_eq_zero.mp h0) hz
  have hneTop : analyticOrderAt riemannZeta s ≠ ⊤ := by
    intro htop
    have hev : riemannZeta =ᶠ[nhds s] 0 := analyticOrderAt_eq_top.mp htop
    have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
      have hrank : 1 < Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
      exact (isConnected_compl_singleton_of_one_lt_rank (by simp [hrank]) (1 : ℂ)).isPreconnected
    have hEqOn : Set.EqOn riemannZeta 0 ({(1 : ℂ)}ᶜ : Set ℂ) :=
      analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hs1 hev
    have h2 : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by simp
    have hz2 : riemannZeta 2 = 0 := hEqOn h2
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) hz2
  unfold analyticOrderNatAt
  cases h : analyticOrderAt riemannZeta s using ENat.recTopCoe with
  | top => exact absurd h hneTop
  | coe n =>
    simp only [h, ENat.toNat_coe]
    cases n with
    | zero => exact absurd h hne0
    | succ k => omega

private lemma finset_card_le_sum_mult {Z : Finset ℂ}
    (hZ : ∀ s ∈ Z, s ≠ 1 ∧ riemannZeta s = 0) :
    (Z.card : ℝ) ≤ ((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
  exact_mod_cast (by
    calc Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ ∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ :=
          Finset.sum_le_sum fun ρ hρ => analyticOrderNatAt_zeta_pos (hZ ρ hρ).1 (hZ ρ hρ).2)

private lemma nat_card_unit_strip_le_finset_card {T : ℝ} {W : Finset ℂ}
    (hW : ∀ s : ℂ, 0 < s.re → s.re < 1 → T ≤ s.im → s.im ≤ T + 1 → riemannZeta s = 0 → s ∈ W) :
    (Nat.card {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1 ∧ riemannZeta s = 0} : ℝ) ≤
      (W.card : ℝ) := by
  let f : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1 ∧ riemannZeta s = 0} →
      {s : ℂ // s ∈ W} := fun x => ⟨x.1, hW x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2⟩
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (congr_arg (fun x : {s : ℂ // s ∈ W} => x.1) hab)
  have hle := Nat.card_le_card_of_injective f hinj
  have hWcard : Nat.card {s : ℂ // s ∈ W} = W.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hWcard] at hle
  exact_mod_cast hle

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) he

end Backlund1918

theorem Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ T : ℝ, 2 ≤ T →
    (Nat.card {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1 ∧
      riemannZeta s = 0} : ℝ) ≤
      C * Real.log T) := by
  classical
  refine ⟨100, by norm_num, fun T hT => ?_⟩
  have hlogT_ge : (1 / 2 : ℝ) ≤ Real.log T :=
    Backlund1918.half_le_log_two.trans (Real.log_le_log (by norm_num) hT)
  have hc_ge12 : (12 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  by_cases hT4 : T < 4
  · obtain ⟨Z5, hZ5mem, hZ5bd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit 5 (by norm_num)
    have hcard : (Nat.card {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1 ∧
        riemannZeta s = 0} : ℝ) ≤ (Z5.card : ℝ) :=
      Backlund1918.nat_card_unit_strip_le_finset_card fun s h1 h2 h3 h4 h5 =>
        (hZ5mem s).mpr ⟨h1, h2, by linarith, by linarith, h5⟩
    have hsum := Backlund1918.finset_card_le_sum_mult fun s hs => by
      have hm := (hZ5mem s).mp hs
      exact ⟨fun h => by rw [h, Complex.one_re] at hm; linarith [hm.2.1], hm.2.2.2.2⟩
    have hM5 : (5 / (2 * Real.pi)) * Real.log (5 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
      have hlog_neg : Real.log (5 / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
        Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_neg
    have hlog5 : Real.log 5 ≤ 5 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have hup := (abs_le.mp hZ5bd).2
    linarith
  · push_neg at hT4
    obtain ⟨Zhi, hZhimem, hZhibd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T + 1) (by linarith)
    obtain ⟨Zlo, hZlomem, hZlobd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T - 1) (by linarith)
    have hsub : Zlo ⊆ Zhi := fun s hs => by
      have hm := (hZlomem s).mp hs
      exact (hZhimem s).mpr ⟨hm.1, hm.2.1, hm.2.2.1, by linarith [hm.2.2.2.1], hm.2.2.2.2⟩
    have hcard : (Nat.card {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1 ∧
        riemannZeta s = 0} : ℝ) ≤ ((Zhi \ Zlo).card : ℝ) :=
      Backlund1918.nat_card_unit_strip_le_finset_card fun s h1 h2 h3 h4 h5 =>
        Finset.mem_sdiff.mpr ⟨(hZhimem s).mpr ⟨h1, h2, by linarith, h4, h5⟩,
          fun hlo => by linarith [((hZlomem s).mp hlo).2.2.2.1]⟩
    have hsum_diff : ((Zhi \ Zlo).card : ℝ) ≤
        ((∑ ρ ∈ Zhi, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
        ((∑ ρ ∈ Zlo, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
      have h1 := Backlund1918.finset_card_le_sum_mult (Z := Zhi \ Zlo) fun s hs => by
        have hm := (hZhimem s).mp (Finset.mem_sdiff.mp hs).1
        exact ⟨fun h => by rw [h, Complex.one_re] at hm; linarith [hm.2.1], hm.2.2.2.2⟩
      have hadd : ∑ ρ ∈ Zhi \ Zlo, analyticOrderNatAt riemannZeta ρ +
          ∑ ρ ∈ Zlo, analyticOrderNatAt riemannZeta ρ =
          ∑ ρ ∈ Zhi, analyticOrderNatAt riemannZeta ρ :=
        Finset.sum_sdiff hsub
      have haddR : ((∑ ρ ∈ Zhi \ Zlo, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) +
          ((∑ ρ ∈ Zlo, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) =
          ((∑ ρ ∈ Zhi, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by exact_mod_cast hadd
      linarith
    set c : ℝ := 2 * Real.pi * Real.exp 1
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hMdiff : ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / c) -
        ((T - 1) / (2 * Real.pi)) * Real.log ((T - 1) / c) ≤ Real.log (T + 1) + 1 := by
      have hlog_eq : Real.log ((T + 1) / c) - Real.log ((T - 1) / c) = Real.log ((T + 1) / (T - 1)) := by
        rw [← Real.log_div (ne_of_gt (div_pos (by linarith) hc_pos)) (ne_of_gt (div_pos (by linarith) hc_pos))]
        congr 1; field_simp [hc_pos.ne']
      have hlog_rat : Real.log ((T + 1) / (T - 1)) ≤ 2 / (T - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < T + 1) (by linarith : 0 < T - 1))
        have h2 : (T + 1) / (T - 1) - 1 = 2 / (T - 1) := by field_simp [show T - 1 ≠ 0 by linarith]; ring
        linarith
      have hid : ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / c) -
          ((T - 1) / (2 * Real.pi)) * Real.log ((T - 1) / c) =
          (2 * Real.log ((T + 1) / c) + (T - 1) * (Real.log ((T + 1) / c) - Real.log ((T - 1) / c))) /
            (2 * Real.pi) := by ring
      rw [hid, hlog_eq]
      have hterm1 : Real.log ((T + 1) / c) ≤ Real.log (T + 1) :=
        Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith))
      have hterm2 : (T - 1) * Real.log ((T + 1) / (T - 1)) ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hlog_rat (by linarith : 0 ≤ T - 1)
        have hcancel : (T - 1) * (2 / (T - 1)) = 2 := by field_simp [show T - 1 ≠ 0 by linarith]
        linarith
      have hnum : 2 * Real.log ((T + 1) / c) + (T - 1) * Real.log ((T + 1) / (T - 1)) ≤
          2 * Real.log (T + 1) + 2 := by linarith
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hlog_nn : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
      calc (2 * Real.log ((T + 1) / c) + (T - 1) * Real.log ((T + 1) / (T - 1))) / (2 * Real.pi)
          ≤ (2 * Real.log (T + 1) + 2) / (2 * Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * Real.log (T + 1) + 2) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) h2pi
        _ = Real.log (T + 1) + 1 := by ring
    have hlog_hi : Real.log (T + 1) ≤ 2 * Real.log T := by
      have hsq : T + 1 ≤ T ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by linarith) hsq
      rw [Real.log_pow] at h1; norm_num at h1; exact h1
    have hlog_lo : Real.log (T - 1) ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
    have hup := (abs_le.mp hZhibd).2
    have hlo := (abs_le.mp hZlobd).1
    linarith
