import Statements
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor.ErrorBounds

/-!
Uniform explicit bound `|thetaAP m d r - m / phi(d)| <= 3e11` for
`1 <= d <= 105`, `Nat.Coprime r d`, and `H / 2 <= m <= C`, and final assembly
of `Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor` from GRH,
`GmUnsmoothPsiAp`, `RhSchoenfeldPsi`, and `ExplicitPsiSubTheta`.
-/

open scoped BigOperators
open Finset

namespace Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux

abbrev GmUnsmoothPsiApType : Prop :=
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d →
    |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a),
      ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)| ≤
    Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))

abbrev RhSchoenfeldPsiType : Prop :=
  (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
  ∀ x : ℝ, (73.2 : ℝ) ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
    Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

private noncomputable def psiAP_nat (m d r : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 m).filter (fun n => Nat.ModEq d n r), ArithmeticFunction.vonMangoldt n

private noncomputable def psi_nat (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n

private noncomputable def theta_nat (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log (p : ℝ)

private lemma riemannZeta_ne_zero_of_grh (hGRH : DirichletLNonvanishingRightOfHalf)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  have hL := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at hL

private lemma log_le_of_le_pow_271 {x : ℝ} (hx : 0 < x) {k : ℕ} (hle : x ≤ (271 / 100 : ℝ) ^ k) :
    Real.log x ≤ (k : ℝ) := by
  have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hpow : (271 / 100 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp]
    exact pow_le_pow_left₀ (by norm_num) he k
  have hle_exp : x ≤ Real.exp (k : ℝ) := hle.trans hpow
  calc
    Real.log x ≤ Real.log (Real.exp (k : ℝ)) := Real.log_le_log hx hle_exp
    _ = (k : ℝ) := Real.log_exp (k : ℝ)

private lemma psiAP_sub_thetaAP_bounds (m d r : ℕ) :
    0 ≤ psiAP_nat m d r - thetaAP m d r ∧
      psiAP_nat m d r - thetaAP m d r ≤ psi_nat m - theta_nat m := by
  have htheta_eq : thetaAP m d r =
      ∑ n ∈ (Finset.Icc 1 m).filter (fun n => Nat.ModEq d n r),
        if n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    unfold thetaAP
    rw [← Finset.sum_filter]
    have hfilt : ((Finset.Icc 1 m).filter (fun n => Nat.ModEq d n r)).filter Nat.Prime =
        (Finset.Icc 1 m).filter (fun p => p.Prime ∧ Nat.ModEq d p r) := by
      ext p
      simp only [Finset.mem_filter]
      tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
  have htheta_tot_eq : theta_nat m =
      ∑ n ∈ Finset.Icc 1 m,
        if n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    unfold theta_nat
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  have hdiff_ap : psiAP_nat m d r - thetaAP m d r =
      ∑ n ∈ (Finset.Icc 1 m).filter (fun n => Nat.ModEq d n r),
        (ArithmeticFunction.vonMangoldt n -
          if n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold psiAP_nat
    rw [htheta_eq, ← Finset.sum_sub_distrib]
  have hdiff_tot : psi_nat m - theta_nat m =
      ∑ n ∈ Finset.Icc 1 m,
        (ArithmeticFunction.vonMangoldt n -
          if n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold psi_nat
    rw [htheta_tot_eq, ← Finset.sum_sub_distrib]
  have hterm_nn : ∀ n : ℕ,
      0 ≤ ArithmeticFunction.vonMangoldt n -
        if n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    intro n
    split_ifs
    · linarith
    · rw [sub_zero]
      exact ArithmeticFunction.vonMangoldt_nonneg
  constructor
  · rw [hdiff_ap]
    exact Finset.sum_nonneg fun n _ => hterm_nn n
  · rw [hdiff_ap, hdiff_tot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => hterm_nn n

private lemma psi_sub_theta_le {m : ℕ} (hm_lo : H / 2 ≤ m) (hm_hi : m ≤ C) :
    psi_nat m - theta_nat m ≤ 6 * 10 ^ 9 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
    have : 2 ≤ m := by dsimp only [H] at hm_lo; omega
    exact_mod_cast this
  have hspec := Conjectures.Goldbach.ExplicitPsiSubTheta (m : ℝ) hm2
  have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  simp only [hfl] at hspec
  have hdiff_le : psi_nat m - theta_nat m ≤
      Real.log 4 * Real.sqrt (m : ℝ) + 2 * (m : ℝ) ^ (1 / 3 : ℝ) * Real.log (m : ℝ) := hspec.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_le_C : (m : ℝ) ≤ 4 * 10 ^ 18 := by
    have hC : (C : ℝ) = 4 * 10 ^ 18 := by norm_num [C]
    rw [← hC]
    exact_mod_cast hm_hi
  have hsqrt : Real.sqrt (m : ℝ) ≤ 2 * 10 ^ 9 := by
    have hsq : (m : ℝ) ≤ (2 * 10 ^ 9 : ℝ) ^ 2 := by
      have : (2 * 10 ^ 9 : ℝ) ^ 2 = 4 * 10 ^ 18 := by norm_num
      linarith
    calc
      Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 * 10 ^ 9 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * 10 ^ 9 := Real.sqrt_sq (by norm_num)
  have hcbrt : (m : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * 10 ^ 6 := by
    have hcu : (m : ℝ) ≤ (2 * 10 ^ 6 : ℝ) ^ (3 : ℝ) := by
      have : (2 * 10 ^ 6 : ℝ) ^ (3 : ℝ) = 8 * 10 ^ 18 := by norm_num
      linarith
    calc
      (m : ℝ) ^ (1 / 3 : ℝ) ≤ ((2 * 10 ^ 6 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hm_pos.le hcu (by norm_num)
      _ = (2 * 10 ^ 6 : ℝ) ^ ((3 : ℝ) * (1 / 3 : ℝ)) :=
        (Real.rpow_mul (by norm_num) _ _).symm
      _ = 2 * 10 ^ 6 := by norm_num
  have hlogm : Real.log (m : ℝ) ≤ 43 :=
    log_le_of_le_pow_271 hm_pos (hm_le_C.trans (by norm_num))
  have hlog4 : Real.log 4 ≤ 2 :=
    log_le_of_le_pow_271 (by norm_num) (by norm_num)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hsqrt_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have h1 : Real.log 4 * Real.sqrt (m : ℝ) ≤ 2 * (2 * 10 ^ 9) :=
    mul_le_mul hlog4 hsqrt hsqrt_nn (by norm_num)
  have h2 : 2 * (m : ℝ) ^ (1 / 3 : ℝ) * Real.log (m : ℝ) ≤ 2 * (2 * 10 ^ 6) * 43 := by
    have hmul : (m : ℝ) ^ (1 / 3 : ℝ) * Real.log (m : ℝ) ≤ (2 * 10 ^ 6) * 43 :=
      mul_le_mul hcbrt hlogm hlogm_nn (by norm_num)
    linarith
  linarith

private lemma psi_nat_err_le (hGRH : DirichletLNonvanishingRightOfHalf)
    (hSch : RhSchoenfeldPsiType) {m : ℕ} (hm_lo : H / 2 ≤ m) (hm_hi : m ≤ C) :
    |psi_nat m - (m : ℝ)| ≤ 2 * 10 ^ 11 := by
  have hm73 : (73.2 : ℝ) ≤ (m : ℝ) := by
    have : 74 ≤ m := by dsimp only [H] at hm_lo; omega
    have hR : (74 : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have hsch := hSch (riemannZeta_ne_zero_of_grh hGRH) (m : ℝ) hm73
  have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  rw [hfl] at hsch
  change |psi_nat m - (m : ℝ)| ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) at hsch
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_le_C : (m : ℝ) ≤ 4 * 10 ^ 18 := by
    have hC : (C : ℝ) = 4 * 10 ^ 18 := by norm_num [C]
    rw [← hC]
    exact_mod_cast hm_hi
  have hsqrt : Real.sqrt (m : ℝ) ≤ 2 * 10 ^ 9 := by
    have hsq : (m : ℝ) ≤ (2 * 10 ^ 9 : ℝ) ^ 2 := by
      have : (2 * 10 ^ 9 : ℝ) ^ 2 = 4 * 10 ^ 18 := by norm_num
      linarith
    calc
      Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 * 10 ^ 9 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * 10 ^ 9 := Real.sqrt_sq (by norm_num)
  have hlogm : Real.log (m : ℝ) ≤ 43 :=
    log_le_of_le_pow_271 hm_pos (hm_le_C.trans (by norm_num))
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hrhs : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤ 2 * 10 ^ 11 := by
    rw [div_le_iff₀ (by positivity)]
    have hlogsq : (Real.log (m : ℝ)) ^ 2 ≤ 43 ^ 2 := by nlinarith
    have hnum : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤ (2 * 10 ^ 9) * 43 ^ 2 :=
      mul_le_mul hsqrt hlogsq (sq_nonneg _) (by norm_num)
    nlinarith
  exact hsch.trans hrhs

private lemma psi_mod2_diff_le {m : ℕ} (hm_hi : m ≤ C) :
    0 ≤ psi_nat m - psiAP_nat m 2 1 ∧ psi_nat m - psiAP_nat m 2 1 ≤ 64 * Real.log 2 := by
  have hsplit : psi_nat m - psiAP_nat m 2 1 =
      ∑ n ∈ (Finset.Icc 1 m).filter (fun n => ¬ Nat.ModEq 2 n 1),
        ArithmeticFunction.vonMangoldt n := by
    unfold psi_nat psiAP_nat
    have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m)
      (fun n => Nat.ModEq 2 n 1) ArithmeticFunction.vonMangoldt
    linarith
  constructor
  · rw [hsplit]
    exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  · rw [hsplit]
    let pows2 : Finset ℕ := (Finset.range 64).image (fun k => 2 ^ k)
    have hsub : ((Finset.Icc 1 m).filter (fun n => ¬ Nat.ModEq 2 n 1)).filter
        (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ pows2 := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hn2 := Finset.mem_filter.mp hn1.1
      have hIcc := Finset.mem_Icc.mp hn2.1
      have hpp : IsPrimePow n := by
        by_contra hnot
        exact hn1.2 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := hpp
      have hp : p.Prime := hp_nat.nat_prime
      have h2dvd : 2 ∣ p ^ k := by
        have hnot1 := hn2.2
        rw [Nat.ModEq] at hnot1
        omega
      have hp2 : p = 2 := by
        have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
        exact (((Nat.dvd_prime hp).mp h2p).resolve_left (by decide)).symm
      subst hp2
      have hk64 : k < 64 := by
        by_contra hge
        have h64 : 64 ≤ k := by omega
        have hpow_le : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h64
        have hC_lt : C < 2 ^ 64 := by decide
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk64, rfl⟩
    have hsum_eq :
        ∑ n ∈ (Finset.Icc 1 m).filter (fun n => ¬ Nat.ModEq 2 n 1),
          ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ ((Finset.Icc 1 m).filter (fun n => ¬ Nat.ModEq 2 n 1)).filter
          (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h
      · rfl
      · exact (not_ne_iff.mp h).symm
    rw [hsum_eq]
    calc
      _ ≤ ∑ n ∈ pows2, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ _n ∈ pows2, Real.log 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
        cases k with
        | zero =>
          simp [ArithmeticFunction.vonMangoldt_apply_one]
          exact Real.log_nonneg (by norm_num)
        | succ j =>
          rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero j),
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
          norm_num
      _ = (pows2.card : ℝ) * Real.log 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * Real.log 2 := by
        have hcard_gen : ∀ k : ℕ, (((Finset.range k).image (fun j => 2 ^ j)).card : ℝ) ≤ (k : ℝ) :=
          fun k => Nat.cast_le.mpr ((Finset.card_image_le).trans (by rw [Finset.card_range]))
        have hcardR : (pows2.card : ℝ) ≤ ((64 : ℕ) : ℝ) := hcard_gen 64
        have h64 : ((64 : ℕ) : ℝ) = (64 : ℝ) := Nat.cast_ofNat
        rw [h64] at hcardR
        exact mul_le_mul_of_nonneg_right hcardR (Real.log_nonneg (by norm_num))

theorem thetaAP_error_bound_of_inputs
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hGm : GmUnsmoothPsiApType)
    (hSch : RhSchoenfeldPsiType) : ThetaBoundProp := by
  intro d r m hd1 hd105 hcop hm_lo hm_hi
  have hpt := psiAP_sub_thetaAP_bounds m d r
  have hsub_le := psi_sub_theta_le hm_lo hm_hi
  have hdiff_le : |psiAP_nat m d r - thetaAP m d r| ≤ 6 * 10 ^ 9 := by
    rw [abs_of_nonneg hpt.1]
    exact hpt.2.trans hsub_le
  have hpsi_ap_err : |psiAP_nat m d r - (m : ℝ) / (d.totient : ℝ)| ≤ 294 * 10 ^ 9 := by
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have htot : (1 : ℕ).totient = 1 := by decide
      have hap1 : psiAP_nat m 1 r = psi_nat m := by
        unfold psiAP_nat psi_nat
        rw [Finset.filter_true_of_mem fun _ _ => Nat.modEq_one]
      rw [hap1, htot, Nat.cast_one, div_one]
      exact (psi_nat_err_le hGRH hSch hm_lo hm_hi).trans (by norm_num)
    · by_cases hd_eq2 : d = 2
      · subst hd_eq2
        have htot : (2 : ℕ).totient = 1 := by decide
        have hr_mod : Nat.ModEq 2 r 1 := by
          have hnot2 : ¬ 2 ∣ r := by
            intro h2
            have hgcd : 2 ∣ Nat.gcd r 2 := Nat.dvd_gcd h2 dvd_rfl
            rw [hcop.gcd_eq_one] at hgcd
            omega
          rw [Nat.ModEq]
          omega
        have hap2 : psiAP_nat m 2 r = psiAP_nat m 2 1 := by
          unfold psiAP_nat
          congr 1
          ext n
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hn, hmod⟩; exact ⟨hn, hmod.trans hr_mod⟩
          · rintro ⟨hn, hmod⟩; exact ⟨hn, hmod.trans hr_mod.symm⟩
        rw [hap2, htot, Nat.cast_one, div_one]
        have hpsi1 := psi_nat_err_le hGRH hSch hm_lo hm_hi
        have hmod2 := psi_mod2_diff_le hm_hi
        have hlog2 : Real.log 2 ≤ 1 := log_le_of_le_pow_271 (by norm_num) (by norm_num)
        have htri : |psiAP_nat m 2 1 - (m : ℝ)| ≤
            |psi_nat m - (m : ℝ)| + |psi_nat m - psiAP_nat m 2 1| := by
          have heq : psiAP_nat m 2 1 - (m : ℝ) =
              (psi_nat m - (m : ℝ)) - (psi_nat m - psiAP_nat m 2 1) := by ring
          rw [heq]
          exact abs_sub _ _
        have h2abs : |psi_nat m - psiAP_nat m 2 1| ≤ 64 := by
          rw [abs_of_nonneg hmod2.1]
          linarith [hmod2.2]
        linarith
      · have hd3 : 3 ≤ d := by omega
        have hm100 : (100 : ℝ) ≤ (m : ℝ) := by
          have : 100 ≤ m := by dsimp only [H] at hm_lo; omega
          exact_mod_cast this
        have hgm := hGm hGRH (m : ℝ) d r hm100 hd3 hcop
        have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
        rw [hfl] at hgm
        change |psiAP_nat m d r - (m : ℝ) / (d.totient : ℝ)| ≤
          Real.sqrt (m : ℝ) * ((Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
            Real.log (d : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (d : ℝ)) at hgm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have hm_le_C : (m : ℝ) ≤ 4 * 10 ^ 18 := by
          have hC : (C : ℝ) = 4 * 10 ^ 18 := by norm_num [C]
          rw [← hC]
          exact_mod_cast hm_hi
        have hsqrt : Real.sqrt (m : ℝ) ≤ 2 * 10 ^ 9 := by
          have hsq : (m : ℝ) ≤ (2 * 10 ^ 9 : ℝ) ^ 2 := by
            have : (2 * 10 ^ 9 : ℝ) ^ 2 = 4 * 10 ^ 18 := by norm_num
            linarith
          calc
            Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 * 10 ^ 9 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 2 * 10 ^ 9 := Real.sqrt_sq (by norm_num)
        have hlogm : Real.log (m : ℝ) ≤ 43 :=
          log_le_of_le_pow_271 hm_pos (hm_le_C.trans (by norm_num))
        have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hd_le : (d : ℝ) ≤ 105 := by exact_mod_cast hd105
        have hlogd : Real.log (d : ℝ) ≤ 5 :=
          log_le_of_le_pow_271 hd_pos (hd_le.trans (by norm_num))
        have hlogd_nn : 0 ≤ Real.log (d : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
        have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hterm1 : (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤ 43 ^ 2 / (8 * 3.14) := by
          have hsq : (Real.log (m : ℝ)) ^ 2 ≤ 43 ^ 2 := by nlinarith
          have h1 : (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤ 43 ^ 2 / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          have h2 : 43 ^ 2 / (8 * Real.pi) ≤ 43 ^ 2 / (8 * 3.14) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          exact h1.trans h2
        have hterm2 : Real.log (d : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) ≤ 5 * 43 / (2 * 3.14) := by
          have hmul : Real.log (d : ℝ) * Real.log (m : ℝ) ≤ 5 * 43 :=
            mul_le_mul hlogd hlogm hlogm_nn (by norm_num)
          have h1 : Real.log (d : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) ≤ 5 * 43 / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hmul (by positivity)
          have h2 : 5 * 43 / (2 * Real.pi) ≤ 5 * 43 / (2 * 3.14) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          exact h1.trans h2
        have hbracket :
            (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
              Real.log (d : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
              (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ 147 := by
          linarith
        have hbracket_nn :
            0 ≤ (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
              Real.log (d : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
              (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (d : ℝ) := by
          positivity
        have hprod :
            Real.sqrt (m : ℝ) * ((Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
              Real.log (d : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
              (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤
              (2 * 10 ^ 9) * 147 :=
          mul_le_mul hsqrt hbracket hbracket_nn (by norm_num)
        exact hgm.trans (hprod.trans (by norm_num))
  have htri : |thetaAP m d r - (m : ℝ) / (d.totient : ℝ)| ≤
      |psiAP_nat m d r - (m : ℝ) / (d.totient : ℝ)| + |psiAP_nat m d r - thetaAP m d r| := by
    have heq : thetaAP m d r - (m : ℝ) / (d.totient : ℝ) =
        (psiAP_nat m d r - (m : ℝ) / (d.totient : ℝ)) - (psiAP_nat m d r - thetaAP m d r) := by
      ring
    rw [heq]
    exact abs_sub _ _
  linarith

theorem finiteCircleMixedPrimeMajorFloor_of_inputs
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hGm : GmUnsmoothPsiApType)
    (hSch : RhSchoenfeldPsiType) :
    (by
      classical
      exact
        let H : ℕ := 10^18
        let L : ℕ := 13*2^58
        let C : ℕ := 4*10^18
        let I := Finset.Ioc (H/2) H
        let J := Finset.Icc (L-H) (C-H/2-1)
        let e := fun (u : ℝ) => Complex.exp (((2*Real.pi*u : ℝ) : ℂ)*Complex.I)
        let S := fun (W : Finset ℕ) (t : ℝ) =>
          ∑ p ∈ W.filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ)*e ((p : ℝ)*t)
        let arcs := fun (B : ℕ) => {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
          ∃ d ∈ Finset.Icc 1 B, ∃ a ∈ Finset.Icc 0 d, a.Coprime d ∧
            |t - (a : ℝ)/(d : ℝ)| ≤ (B : ℝ)/((d : ℝ)*(H : ℝ))}
        let coeff := fun (U : Set ℝ) (n : ℕ) =>
          (∫ t in U, S I t * S J t * e (-(n : ℝ)*t)).re
        ∀ n ∈ Finset.Icc L C, Even n → (H : ℝ)/4 ≤ coeff (arcs 105) n) := by
  intro H' L' C' I' J' e' S' arcs' coeff' n hn heven
  have hS_eq : ∀ (W : Finset ℕ) (t : ℝ), S' W t = S W t := by
    intro W t
    dsimp only [S', e']
    unfold S e
    refine Finset.sum_congr ?_ fun _ _ => rfl
    exact congrArg (fun inst => @Finset.filter ℕ Nat.Prime inst W) (Subsingleton.elim _ _)
  have hcoeff_eq : coeff' (arcs' 105) n = coeff (arcs 105) n := by
    dsimp only [coeff']
    unfold coeff
    refine congrArg Complex.re ?_
    have hfun : (fun t : ℝ => S' I' t * S' J' t * e' (-(n : ℝ) * t)) =
        (fun t : ℝ => S I t * S J t * e (-(n : ℝ) * t)) :=
      funext fun t => by rw [hS_eq, hS_eq]; rfl
    exact congrArg (fun f : ℝ → ℂ => ∫ t in arcs 105, f t) hfun
  rw [hcoeff_eq]
  have hn' : n ∈ Finset.Icc L C := hn
  change (H : ℝ) / 4 ≤ coeff (arcs 105) n
  rw [coeff_arcs_decomp n]
  have hmain := main_term_floor hn' heven
  have herr_norm := arcErrorTerm_norm_le (thetaAP_error_bound_of_inputs hGRH hGm hSch) n
  have herr_re : |(arcErrorTerm n).re| ≤ (8 / 100 : ℝ) * (H : ℝ) :=
    (Complex.abs_re_le_norm _).trans herr_norm
  have herr_lb : -((8 / 100 : ℝ) * (H : ℝ)) ≤ (arcErrorTerm n).re := (abs_le.mp herr_re).1
  have hH_pos : (0 : ℝ) < (H : ℝ) := H_pos
  linarith

end Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux
