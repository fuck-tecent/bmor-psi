import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
# GRH prime counting and weighted arithmetic progression estimates

Clean helpers derived from `Main` (GRH), `GrhProgressionError`, `RhSchoenfeldPsi`,
and `ExplicitPsiSubTheta` for Section 10 and Section 15 of Karalis--Cleveland v4.
-/

namespace KcShiftSec10

open scoped BigOperators
open Finset Filter

noncomputable def theta (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

noncomputable def psi (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n

noncomputable def thetaNat (X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log (p : ℝ)

noncomputable def psiNat (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt n

noncomputable def thetaAP (X q a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q), Real.log (p : ℝ)

noncomputable def psiAP (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

lemma thetaNat_eq_theta (X : ℕ) : thetaNat X = theta (X : ℝ) := by
  unfold thetaNat theta
  rw [Nat.floor_natCast]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.2.one_lt.le, by omega⟩, hp.2⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, not_and] at hp hnot
    exact absurd hp.2 (hnot (by omega))

lemma psiNat_eq_psi (X : ℕ) : psiNat X = psi (X : ℝ) := by
  unfold psiNat psi
  rw [Nat.floor_natCast]
  have hsplit : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

lemma theta_le_psi_sub (y : ℝ) (hy : 2 ≤ y) :
    0 ≤ psi y - theta y ∧
      psi y - theta y ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
  exact Conjectures.Goldbach.ExplicitPsiSubTheta y hy

lemma psiAP_sub_thetaAP_nonneg (X q a : ℕ) : 0 ≤ psiAP X q a - thetaAP X q a := by
  unfold psiAP thetaAP
  have hsub : (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q) ⊆
      (Finset.range (X + 1)).filter (fun n => n % q = a % q) := by
    intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
  have hrew : ∑ p ∈ (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q),
        Real.log (p : ℝ) =
      ∑ p ∈ (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q),
        ArithmeticFunction.vonMangoldt p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1]
  rw [hrew, sub_nonneg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma psiAP_sub_thetaAP_le (X q a : ℕ) :
    psiAP X q a - thetaAP X q a ≤ psiNat X - thetaNat X := by
  unfold psiAP thetaAP psiNat thetaNat
  have h1 : ∀ S : Finset ℕ,
      (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ S.filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
    intro S
    have hs := (Finset.sum_filter_add_sum_filter_not S Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n)).symm
    have hp : ∑ p ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ S.filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_congr rfl fun p hp =>
        ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    linarith
  have hf1 : ((Finset.range (X + 1)).filter (fun n => n % q = a % q)).filter Nat.Prime =
      (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q) := by
    ext p; simp only [Finset.mem_filter]; tauto
  rw [← hf1, h1, h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1.1, hn.2⟩

lemma theta_err_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 4 ≤ y →
      |theta y - y| ≤ C * Real.sqrt y * (Real.log y) ^ 2 := by
  have hz (z : ℂ) (hz : 1 / 2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz₁))
  refine ⟨100, by norm_num, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hlog4 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  have hsq : 2 ≤ Real.sqrt y := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt hy
  by_cases h73 : (73.2 : ℝ) ≤ y
  · have hψ : |psi y - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) :=
      Conjectures.Goldbach.RhSchoenfeldPsi hz y h73
    have hgap := theta_le_psi_sub y (by linarith)
    have hdiff : |theta y - psi y| ≤
        Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
      rw [abs_of_nonpos (by linarith [hgap.1])]
      linarith [hgap.2]
    have htri : |theta y - y| ≤ |theta y - psi y| + |psi y - y| := abs_sub_le _ _ _
    have hy13 : y ^ (1 / 3 : ℝ) ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hl4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]; nlinarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
    have hpi : 1 ≤ 8 * Real.pi := by have := Real.pi_gt_three; linarith
    have hdiv : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt y * (Real.log y) ^ 2 := by
      exact div_le_self (by positivity) hpi
    have hlog_sq : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
    have h1_sq : 1 ≤ (Real.log y) ^ 2 := by nlinarith
    have hterm1 : Real.log 4 * Real.sqrt y ≤ 2 * Real.sqrt y * (Real.log y) ^ 2 := by
      have : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
      nlinarith
    have hterm2 : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * Real.sqrt y * (Real.log y) ^ 2 := by
      have : 0 ≤ Real.log y := by linarith
      nlinarith
    linarith
  · have hlt73 : y < (73.2 : ℝ) := lt_of_not_ge h73
    have hth0 : 0 ≤ theta y := Finset.sum_nonneg fun p hp =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    have hth_le : theta y ≤ y * Real.log y := by
      unfold theta
      calc ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ∑ _p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log y := by
            refine Finset.sum_le_sum fun p hp => Real.log_le_log ?_ ?_
            · exact_mod_cast (Finset.mem_filter.mp hp).2.pos
            · exact le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
                (Nat.floor_le hy0.le)
        _ = (((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card : ℝ) * Real.log y := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ y * Real.log y := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            have hc : ((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card ≤ ⌊y⌋₊ := by
              calc _ ≤ (Finset.Icc 1 ⌊y⌋₊).card := Finset.card_filter_le _ _
                _ = ⌊y⌋₊ := by rw [Nat.card_Icc]; omega
            exact le_trans (by exact_mod_cast hc) (Nat.floor_le hy0.le)
    have habs : |theta y - y| ≤ y * Real.log y + y := by
      rw [abs_le]; constructor <;> linarith
    have hysq : y ≤ 10 * Real.sqrt y := by
      have : Real.sqrt y ≤ 10 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      have hmul : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy0.le).symm
      nlinarith
    nlinarith

lemma thetaAP_err_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 4 ≤ X →
      |thetaAP X q a - (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨Cg, hCg, hG⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨Cg + 5, by positivity, fun q a X hq hcop hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hXR : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpsi := hG q a X hq hcop hX2
  change |psiAP X q a - (X : ℝ) / (q.totient : ℝ)| ≤
    Cg * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 at hpsi
  have hgap0 := psiAP_sub_thetaAP_nonneg X q a
  have hgap1 := psiAP_sub_thetaAP_le X q a
  rw [psiNat_eq_psi, thetaNat_eq_theta] at hgap1
  have hgap2 := (theta_le_psi_sub (X : ℝ) (by linarith)).2
  have habs_gap : |thetaAP X q a - psiAP X q a| ≤
      Real.log 4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) ^ (1 / 3 : ℝ) * Real.log (X : ℝ) := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hlogX : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) :=
    Real.log_le_log hX0 (by nlinarith)
  have hlog1 : 1 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
    have : (Real.exp 1 : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) := by
      have := Real.exp_one_lt_d9; nlinarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hX13 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hl4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
  have hL : Real.log (X : ℝ) ≤ (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by nlinarith
  have hL0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have h1L : 1 ≤ (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by nlinarith
  have hsq0 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have htri : |thetaAP X q a - (X : ℝ) / (q.totient : ℝ)| ≤
      |thetaAP X q a - psiAP X q a| + |psiAP X q a - (X : ℝ) / (q.totient : ℝ)| := abs_sub_le _ _ _
  nlinarith

lemma abel_sum_Ioc (g E : ℕ → ℝ) (M₁ M₂ : ℕ) (hM : M₁ ≤ M₂) :
    ∑ k ∈ Finset.Ioc M₁ M₂, g k * (E k - E (k - 1)) =
      (if M₁ < M₂ then
        g M₂ * E M₂ - g (M₁ + 1) * E M₁ -
          ∑ k ∈ Finset.Ico (M₁ + 1) M₂, (g (k + 1) - g k) * E k
      else 0) := by
  induction M₂, hM using Nat.le_induction with
  | base =>
    simp [Finset.Ioc_eq_empty_of_le]
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih]
    by_cases hlt : M₁ < m
    · rw [if_pos hlt, if_pos (by omega : M₁ < m + 1)]
      have hIco : Finset.Ico (M₁ + 1) (m + 1) = insert m (Finset.Ico (M₁ + 1) m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      ring
    · have hm_eq : m = M₁ := by omega
      rw [hm_eq]
      rw [if_neg (lt_irrefl M₁), if_pos (Nat.lt_succ_self M₁)]
      simp only [Finset.Ico_self, Finset.sum_empty, Nat.add_sub_cancel]
      ring

lemma thetaAP_step (q a k : ℕ) (hk : 1 ≤ k) :
    thetaAP k q a - thetaAP (k - 1) q a =
      if Nat.Prime k ∧ k % q = a % q then Real.log (k : ℝ) else 0 := by
  unfold thetaAP
  have h1 : k - 1 + 1 = k := by omega
  rw [h1, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_sub_cancel_right]
  · simp

lemma thetaNat_step (k : ℕ) (hk : 1 ≤ k) :
    thetaNat k - thetaNat (k - 1) = if Nat.Prime k then Real.log (k : ℝ) else 0 := by
  unfold thetaNat
  have h1 : k - 1 + 1 = k := by omega
  rw [h1, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_sub_cancel_right]
  · simp

/-- Weighted prime sum in an arithmetic progression over `(M₁, M₂]` under GRH. -/
lemma weighted_primeAP_Ioc_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a M₁ M₂ : ℕ), 0 < q → Nat.Coprime a q → 4 ≤ M₁ → M₁ ≤ M₂ →
      ∀ (w : ℕ → ℝ) (M V : ℝ), 0 ≤ M → 0 ≤ V →
        (∀ k ∈ Finset.Ioc M₁ M₂, |w k| ≤ M) →
        (∑ k ∈ Finset.Ico (M₁ + 1) M₂, |w (k + 1) - w k| ≤ V) →
        |(∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => Nat.Prime p ∧ p % q = a % q), w p) -
            (1 / (q.totient : ℝ)) *
              ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, w p| ≤
          C * (M + V) * Real.sqrt (M₂ : ℝ) *
            (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 / Real.log (M₁ : ℝ) := by
  obtain ⟨C1, hC1, hAP⟩ := thetaAP_err_grh
  obtain ⟨C2, hC2, hTh⟩ := theta_err_grh
  refine ⟨3 * (C1 + C2), by positivity, fun q a M₁ M₂ hq hcop hM₁ hM₁₂ w M V hM0 hV0 hwM hwV => ?_⟩
  let E : ℕ → ℝ := fun k => thetaAP k q a - thetaNat k / (q.totient : ℝ)
  let g : ℕ → ℝ := fun k => w k / Real.log (k : ℝ)
  have hM₁0 : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (show 0 < M₁ by omega)
  have hlogM₁ : 0 < Real.log (M₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M₁ by omega))
  have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hE_bd : ∀ k : ℕ, M₁ ≤ k → k ≤ M₂ →
      |E k| ≤ (C1 + C2) * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 := by
    intro k hk1 hk2
    have hk4 : 4 ≤ k := by omega
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have h1 := hAP q a k hq hcop hk4
    have h2 := hTh (k : ℝ) hkR
    rw [← thetaNat_eq_theta] at h2
    have hsplit : E k = (thetaAP k q a - (k : ℝ) / (q.totient : ℝ)) -
        (thetaNat k - (k : ℝ)) / (q.totient : ℝ) := by
      dsimp only [E]; ring
    rw [hsplit]
    have htri := abs_sub (thetaAP k q a - (k : ℝ) / (q.totient : ℝ))
      ((thetaNat k - (k : ℝ)) / (q.totient : ℝ))
    have hdiv : |(thetaNat k - (k : ℝ)) / (q.totient : ℝ)| ≤ |thetaNat k - (k : ℝ)| := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (q.totient : ℝ) by linarith)]
      exact div_le_self (abs_nonneg _) hphi1
    have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt (M₂ : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hk2)
    have hlog1 : Real.log (k : ℝ) ≤ Real.log (2 * (q : ℝ) * (M₂ : ℝ)) := by
      apply Real.log_le_log (by linarith)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hkM : (k : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hlog2 : Real.log (2 * (q : ℝ) * (k : ℝ)) ≤ Real.log (2 * (q : ℝ) * (M₂ : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have hkM : (k : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hk2
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
      nlinarith
    have hlk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hlqk0 : 0 ≤ Real.log (2 * (q : ℝ) * (k : ℝ)) := by
      apply Real.log_nonneg
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have hsq1 : (Real.log (2 * (q : ℝ) * (k : ℝ))) ^ 2 ≤ (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlqk0 hlog2 2
    have hsq2 : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlk0 hlog1 2
    have hb1 : |thetaAP k q a - (k : ℝ) / (q.totient : ℝ)| ≤
        C1 * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 := by
      calc _ ≤ C1 * Real.sqrt (k : ℝ) * (Real.log (2 * (q : ℝ) * (k : ℝ))) ^ 2 := h1
        _ ≤ C1 * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsq hC1.le) hsq1 (by positivity) (by positivity)
    have hb2 : |thetaNat k - (k : ℝ)| ≤
        C2 * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 := by
      calc _ ≤ C2 * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := h2
        _ ≤ C2 * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsq hC2.le) hsq2 (by positivity) (by positivity)
    linarith
  have hlhs_eq :
      (∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => Nat.Prime p ∧ p % q = a % q), w p) -
        (1 / (q.totient : ℝ)) * ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, w p =
      ∑ k ∈ Finset.Ioc M₁ M₂, g k * (E k - E (k - 1)) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by rw [Finset.mem_Ioc] at hk; omega
    have hklog : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < k by rw [Finset.mem_Ioc] at hk; omega))).ne'
    have hstep : E k - E (k - 1) =
        (if Nat.Prime k ∧ k % q = a % q then Real.log (k : ℝ) else 0) -
        (1 / (q.totient : ℝ)) * (if Nat.Prime k then Real.log (k : ℝ) else 0) := by
      have h1 := thetaAP_step q a k hk1
      have h2 := thetaNat_step k hk1
      dsimp only [E]
      calc (thetaAP k q a - thetaNat k / (q.totient : ℝ)) -
            (thetaAP (k - 1) q a - thetaNat (k - 1) / (q.totient : ℝ))
          = (thetaAP k q a - thetaAP (k - 1) q a) -
            (1 / (q.totient : ℝ)) * (thetaNat k - thetaNat (k - 1)) := by ring
        _ = _ := by rw [h1, h2]
    rw [hstep]
    dsimp only [g]
    split_ifs <;> field_simp [hklog] <;> ring
  rw [hlhs_eq, abel_sum_Ioc g E M₁ M₂ hM₁₂]
  set B : ℝ := (C1 + C2) * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  by_cases hlt : M₁ < M₂
  · rw [if_pos hlt]
    have hg_bd : ∀ k ∈ Finset.Ioc M₁ M₂, |g k| ≤ M / Real.log (M₁ : ℝ) := by
      intro k hk
      have hkM : (M₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1.le
      have hlk : Real.log (M₁ : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hM₁0 hkM
      dsimp only [g]
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hlogM₁ hlk)]
      exact div_le_div₀ hM0 (hwM k hk) hlogM₁ hlk
    have hvar : ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |g (k + 1) - g k| ≤
        (M + V) / Real.log (M₁ : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico (M₁ + 1) M₂,
          |g (k + 1) - g k| ≤
            |w (k + 1) - w k| / Real.log (M₁ : ℝ) +
              M * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hk_mem : k ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hlk0 : 0 < Real.log (k : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < k by omega))
        have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
        have hlkM : Real.log (M₁ : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log hM₁0 (by exact_mod_cast (show M₁ ≤ k + 1 by omega))
        have hdiff_eq : g (k + 1) - g k =
            (w (k + 1) - w k) / Real.log ((k + 1 : ℕ) : ℝ) -
              w k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          dsimp only [g]; ring
        rw [hdiff_eq]
        have htri := abs_sub ((w (k + 1) - w k) / Real.log ((k + 1 : ℕ) : ℝ))
          (w k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)))
        have h1 : |(w (k + 1) - w k) / Real.log ((k + 1 : ℕ) : ℝ)| ≤
            |w (k + 1) - w k| / Real.log (M₁ : ℝ) := by
          rw [abs_div, abs_of_pos (lt_of_lt_of_le hlogM₁ hlkM)]
          exact div_le_div₀ (abs_nonneg _) le_rfl hlogM₁ hlkM
        have hinv_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hlk0 hlk1
        have h2 : |w k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤
            M * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          rw [abs_mul, abs_of_nonneg hinv_nn]
          exact mul_le_mul_of_nonneg_right (hwM k hk_mem) hinv_nn
        linarith
      have htel : ∑ k ∈ Finset.Ico (M₁ + 1) M₂,
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          1 / Real.log (M₁ : ℝ) := by
        have hle : M₁ + 1 ≤ M₂ := hlt
        have htsum : ∑ k ∈ Finset.Ico (M₁ + 1) M₂,
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
            1 / Real.log ((M₁ + 1 : ℕ) : ℝ) - 1 / Real.log (M₂ : ℝ) := by
          have aux : ∀ a b : ℕ, a ≤ b →
              ∑ k ∈ Finset.Ico a b, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
                1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco, Finset.sum_insert (by simp), ih]; ring
          exact aux (M₁ + 1) M₂ hle
        rw [htsum]
        have h1 : 1 / Real.log ((M₁ + 1 : ℕ) : ℝ) ≤ 1 / Real.log (M₁ : ℝ) :=
          one_div_le_one_div_of_le hlogM₁
            (Real.log_le_log hM₁0 (by exact_mod_cast Nat.le_succ M₁))
        have h2 : 0 ≤ 1 / Real.log (M₂ : ℝ) := by
          have : 0 < Real.log (M₂ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M₂ by omega))
          positivity
        linarith
      calc ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |g (k + 1) - g k|
          ≤ ∑ k ∈ Finset.Ico (M₁ + 1) M₂,
              (|w (k + 1) - w k| / Real.log (M₁ : ℝ) +
                M * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.Ico (M₁ + 1) M₂, |w (k + 1) - w k|) / Real.log (M₁ : ℝ) +
              M * ∑ k ∈ Finset.Ico (M₁ + 1) M₂,
                (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ V / Real.log (M₁ : ℝ) + M * (1 / Real.log (M₁ : ℝ)) := add_le_add (div_le_div_of_nonneg_right hwV hlogM₁.le)
              (mul_le_mul_of_nonneg_left htel hM0)
        _ = (M + V) / Real.log (M₁ : ℝ) := by ring
    have ht1 : |g M₂ * E M₂| ≤ (M / Real.log (M₁ : ℝ)) * B := by
      rw [abs_mul]
      exact mul_le_mul (hg_bd M₂ (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩))
        (hE_bd M₂ hM₁₂ le_rfl) (abs_nonneg _) (by positivity)
    have ht2 : |g (M₁ + 1) * E M₁| ≤ (M / Real.log (M₁ : ℝ)) * B := by
      rw [abs_mul]
      exact mul_le_mul (hg_bd (M₁ + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self M₁, hlt⟩))
        (hE_bd M₁ le_rfl hM₁₂) (abs_nonneg _) (by positivity)
    have ht3 : |∑ k ∈ Finset.Ico (M₁ + 1) M₂, (g (k + 1) - g k) * E k| ≤
        ((M + V) / Real.log (M₁ : ℝ)) * B := by
      calc _ ≤ ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |(g (k + 1) - g k) * E k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |g (k + 1) - g k| * B := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hE_bd k (by omega) (by omega)) (abs_nonneg _)
        _ = (∑ k ∈ Finset.Ico (M₁ + 1) M₂, |g (k + 1) - g k|) * B := by rw [← Finset.sum_mul]
        _ ≤ ((M + V) / Real.log (M₁ : ℝ)) * B := mul_le_mul_of_nonneg_right hvar hB0
    have htri : |g M₂ * E M₂ - g (M₁ + 1) * E M₁ -
          ∑ k ∈ Finset.Ico (M₁ + 1) M₂, (g (k + 1) - g k) * E k| ≤
        |g M₂ * E M₂| + |g (M₁ + 1) * E M₁| +
          |∑ k ∈ Finset.Ico (M₁ + 1) M₂, (g (k + 1) - g k) * E k| := by
      calc _ ≤ |g M₂ * E M₂ - g (M₁ + 1) * E M₁| +
              |∑ k ∈ Finset.Ico (M₁ + 1) M₂, (g (k + 1) - g k) * E k| := abs_sub _ _
        _ ≤ _ := by linarith [abs_sub (g M₂ * E M₂) (g (M₁ + 1) * E M₁)]
    have hfin : (M / Real.log (M₁ : ℝ)) * B + (M / Real.log (M₁ : ℝ)) * B +
          ((M + V) / Real.log (M₁ : ℝ)) * B ≤
        3 * (C1 + C2) * (M + V) * Real.sqrt (M₂ : ℝ) *
          (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 / Real.log (M₁ : ℝ) := by
      rw [hBdef]
      have : (M / Real.log (M₁ : ℝ)) * ((C1 + C2) * Real.sqrt (M₂ : ℝ) *
              (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2) +
            (M / Real.log (M₁ : ℝ)) * ((C1 + C2) * Real.sqrt (M₂ : ℝ) *
              (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2) +
            ((M + V) / Real.log (M₁ : ℝ)) * ((C1 + C2) * Real.sqrt (M₂ : ℝ) *
              (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2) =
          (3 * M + V) * ((C1 + C2) * Real.sqrt (M₂ : ℝ) *
            (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 / Real.log (M₁ : ℝ)) := by ring
      rw [this]
      have hfac_nn : 0 ≤ (C1 + C2) * Real.sqrt (M₂ : ℝ) *
          (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 / Real.log (M₁ : ℝ) := by positivity
      have hcoef : 3 * M + V ≤ 3 * (M + V) := by linarith
      calc (3 * M + V) * ((C1 + C2) * Real.sqrt (M₂ : ℝ) *
              (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 / Real.log (M₁ : ℝ))
          ≤ (3 * (M + V)) * ((C1 + C2) * Real.sqrt (M₂ : ℝ) *
              (Real.log (2 * (q : ℝ) * (M₂ : ℝ))) ^ 2 / Real.log (M₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef hfac_nn
        _ = _ := by ring
    linarith
  · rw [if_neg hlt, abs_zero]
    positivity

/-- Prime count in a dyadic interval `(Y, 2Y]` under GRH. -/
lemma pi_dyadic_bounds :
    ∃ Y₀ : ℝ, 10 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (1 / 2 : ℝ) * Y / Real.log Y ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).card : ℝ) ∧
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).card : ℝ) ≤
        2 * Y / Real.log Y := by
  obtain ⟨C, hC, hTh⟩ := theta_err_grh
  have hlim : ∀ᶠ Y : ℝ in atTop,
      C * Real.sqrt (2 * Y) * (Real.log (2 * Y)) ^ 2 ≤ (1 / 16 : ℝ) * Y := by
    have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show (0 : ℝ) < 1 / (32 * C) by positivity)
    filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually ho,
      eventually_ge_atTop (10 : ℝ)] with Y hY h10
    have h2Y1 : 1 ≤ 2 * Y := by linarith
    simp only [id_eq, Real.norm_eq_abs, Real.rpow_two,
      abs_of_nonneg (sq_nonneg (Real.log (2 * Y))),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * Y) _)] at hY
    have hsq : Real.sqrt (2 * Y) * (2 * Y) ^ (1 / 2 : ℝ) = 2 * Y := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hY (show 0 ≤ C * Real.sqrt (2 * Y) by positivity)
    calc C * Real.sqrt (2 * Y) * (Real.log (2 * Y)) ^ 2
        ≤ C * Real.sqrt (2 * Y) * (1 / (32 * C) * (2 * Y) ^ (1 / 2 : ℝ)) := hmul
      _ = (1 / 32) * (Real.sqrt (2 * Y) * (2 * Y) ^ (1 / 2 : ℝ)) := by field_simp [hC.ne']
      _ = (1 / 16 : ℝ) * Y := by rw [hsq]; ring
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hlim
  refine ⟨max 100 Y1, by linarith [le_max_left (100 : ℝ) Y1], fun Y hY => ?_⟩
  have hY100 : 100 ≤ Y := le_trans (le_max_left _ _) hY
  have hY1' := hY1 Y (le_trans (le_max_right _ _) hY)
  have hY0 : 0 < Y := by linarith
  have hlogY : 4 ≤ Real.log Y := by
    have : Real.exp 4 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have h10 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have h20 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
      have h2le : Real.exp 2 ≤ 8 := by rw [h2]; nlinarith
      rw [h4]; nlinarith
    exact (Real.le_log_iff_exp_le hY0).mpr (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog2Y : Real.log (2 * Y) ≤ (5 / 4 : ℝ) * Real.log Y := by
    rw [Real.log_mul (by norm_num) hY0.ne']
    linarith
  have h1 := hTh Y (by linarith)
  have h2 := hTh (2 * Y) (by linarith)
  have h1' : |theta Y - Y| ≤ (1 / 16 : ℝ) * Y := by
    refine le_trans h1 (le_trans ?_ hY1')
    have hsq : Real.sqrt Y ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt (by linarith)
    have hl : (Real.log Y) ^ 2 ≤ (Real.log (2 * Y)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (Real.log_le_log hY0 (by linarith)) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hC.le) hl (by positivity) (by positivity)
  have hdiff : (7 / 8 : ℝ) * Y ≤ theta (2 * Y) - theta Y ∧
      theta (2 * Y) - theta Y ≤ (9 / 8 : ℝ) * Y := by
    rw [abs_le] at h1' h2
    constructor <;> linarith
  have hth_eq : theta (2 * Y) - theta Y =
      ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold theta
    have hsub : Finset.Icc 1 ⌊Y⌋₊ ⊆ Finset.Icc 1 ⌊2 * Y⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
    have hsplit : (Finset.Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime =
        (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      have hfl : 1 ≤ ⌊Y⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
      have hfl2 : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
      constructor
      · intro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ ⌊Y⌋₊
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  set S := (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime
  have hlo : (S.card : ℝ) * Real.log Y ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => Real.log_le_log hY0 ?_
    have hp1 : ⌊Y⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (Nat.lt_floor_add_one Y).le.trans (by exact_mod_cast hp1)
  have hhi : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * Real.log (2 * Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => Real.log_le_log ?_ ?_
    · exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    · have hp2 : p ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      exact le_trans (by exact_mod_cast hp2) (Nat.floor_le (by linarith))
  rw [hth_eq] at hdiff
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have : (7 / 8 : ℝ) * Y ≤ (S.card : ℝ) * ((5 / 4 : ℝ) * Real.log Y) :=
      le_trans hdiff.1 (le_trans hhi (mul_le_mul_of_nonneg_left hlog2Y (Nat.cast_nonneg _)))
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    linarith [hdiff.2, hlo]

/-- Prime count `π(Y)` bounds under GRH. -/
lemma pi_bounds :
    ∃ Y₀ : ℝ, 10 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (1 / 2 : ℝ) * Y / Real.log Y ≤
        (((Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime).card : ℝ) ∧
      (((Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤
        2 * Y / Real.log Y := by
  obtain ⟨C, hC, hTh⟩ := theta_err_grh
  have hlim1 : ∀ᶠ Y : ℝ in atTop,
      C * Real.sqrt Y * (Real.log Y) ^ 2 ≤ (1 / 8 : ℝ) * Y := by
    have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show (0 : ℝ) < 1 / (8 * C) by positivity)
    filter_upwards [ho, eventually_ge_atTop (10 : ℝ)] with Y hY h10
    simp only [Real.norm_eq_abs, Real.rpow_two,
      abs_of_nonneg (sq_nonneg (Real.log Y)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) _)] at hY
    have hsq : Real.sqrt Y * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hY (show 0 ≤ C * Real.sqrt Y by positivity)
    calc C * Real.sqrt Y * (Real.log Y) ^ 2
        ≤ C * Real.sqrt Y * (1 / (8 * C) * Y ^ (1 / 2 : ℝ)) := hmul
      _ = (1 / 8 : ℝ) * (Real.sqrt Y * Y ^ (1 / 2 : ℝ)) := by field_simp [hC.ne']
      _ = (1 / 8 : ℝ) * Y := by rw [hsq]
  have hlim2 : ∀ᶠ Y : ℝ in atTop,
      Y ^ (3 / 4 : ℝ) * Real.log Y ≤ (1 / 4 : ℝ) * Y := by
    have ho := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [ho, eventually_ge_atTop (10 : ℝ)] with Y hY h10
    simp only [Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) _)] at hY
    have hpow : Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < Y)]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (3 / 4 : ℝ))
    calc Y ^ (3 / 4 : ℝ) * Real.log Y
        ≤ Y ^ (3 / 4 : ℝ) * ((1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) := hmul
      _ = (1 / 4 : ℝ) * (Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * Y := by rw [hpow]
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp (hlim1.and hlim2)
  refine ⟨max 100 Y1, by linarith [le_max_left (100 : ℝ) Y1], fun Y hY => ?_⟩
  have hY100 : 100 ≤ Y := le_trans (le_max_left _ _) hY
  have ⟨he1, he2⟩ := hY1 Y (le_trans (le_max_right _ _) hY)
  have hY0 : 0 < Y := by linarith
  have hlogY : 1 ≤ Real.log Y := by
    have : Real.exp 1 ≤ 100 := by have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le hY0).mpr (by linarith)
  have hth := hTh Y (by linarith)
  have hth_lo : (7 / 8 : ℝ) * Y ≤ theta Y := by rw [abs_le] at hth; linarith
  have hth_hi : theta Y ≤ (9 / 8 : ℝ) * Y := by rw [abs_le] at hth; linarith
  set P := (Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime
  have hPeq : P = (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
    ext p; simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
    · intro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
  constructor
  · have hle : theta Y ≤ (P.card : ℝ) * Real.log Y := by
      unfold theta
      rw [← hPeq, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => Real.log_le_log ?_ ?_
      · exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      · have hp1 : p ≤ ⌊Y⌋₊ := by
          have := (Finset.mem_filter.mp hp).1; rw [Finset.mem_range] at this; omega
        exact le_trans (by exact_mod_cast hp1) (Nat.floor_le hY0.le)
    rw [div_le_iff₀ (by linarith)]
    linarith
  · set M : ℕ := ⌊Y ^ (3 / 4 : ℝ)⌋₊
    set P1 := P.filter (fun p => p ≤ M)
    set P2 := P.filter (fun p => M < p)
    have hcard_eq : P.card = P1.card + P2.card := by
      have hu : P = P1 ∪ P2 := by
        ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp; by_cases h : p ≤ M
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, by omega⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hd : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
      rw [hu, Finset.card_union_of_disjoint hd]
    have hP1_le : (P1.card : ℝ) ≤ Y ^ (3 / 4 : ℝ) := by
      have hsub : P1 ⊆ Finset.Icc 1 M := by
        intro p hp
        simp only [P1, P, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.2.one_lt.le, hp.2⟩
      have hc : P1.card ≤ M := by
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        simpa only [Nat.add_sub_cancel] using h1
      exact le_trans (by exact_mod_cast hc) (Nat.floor_le (Real.rpow_nonneg hY0.le _))
    have hP2_le : (P2.card : ℝ) * ((3 / 4 : ℝ) * Real.log Y) ≤ theta Y := by
      unfold theta
      rw [← hPeq]
      have hsub : P2 ⊆ P := Finset.filter_subset _ _
      calc (P2.card : ℝ) * ((3 / 4 : ℝ) * Real.log Y)
          = ∑ _p ∈ P2, (3 / 4 : ℝ) * Real.log Y := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P2, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hMp : M < p := (Finset.mem_filter.mp hp).2
            have hpR : Y ^ (3 / 4 : ℝ) ≤ (p : ℝ) :=
              (Nat.lt_floor_add_one (Y ^ (3 / 4 : ℝ))).le.trans (by exact_mod_cast hMp)
            have hl := Real.log_le_log (Real.rpow_pos_of_pos hY0 _) hpR
            rw [Real.log_rpow hY0] at hl
            exact hl
        _ ≤ ∑ p ∈ P, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    rw [le_div_iff₀ (by linarith)]
    have hP_cast : (P.card : ℝ) = (P1.card : ℝ) + (P2.card : ℝ) := by exact_mod_cast hcard_eq
    rw [hP_cast, add_mul]
    have h1 : (P1.card : ℝ) * Real.log Y ≤ (1 / 4 : ℝ) * Y :=
      le_trans (mul_le_mul_of_nonneg_right hP1_le (by linarith)) he2
    have h2 : (P2.card : ℝ) * Real.log Y ≤ (3 / 2 : ℝ) * Y := by linarith
    linarith

end KcShiftSec10
