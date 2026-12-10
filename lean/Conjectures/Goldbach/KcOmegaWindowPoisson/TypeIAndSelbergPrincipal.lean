import Mathlib
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIAndSelbergBase

/-!
# Signed-Shift Principal-Character Evaluation for Type I Sums

Generalizes `principal_T1_eval_shift2` and `principal_T2_eval_shift2` to any fixed
nonzero integer shift `b : ℤ` (`b ≠ 0`) with `P1 z (2 * |b|)` Bonferroni truncation
and `S0 (|b| * u)` singular-series evaluation.
-/

namespace KcOmegaWindowPoisson

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.PrincipalRoughBounds
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-! ### 1. Euler Factor, Totient, and Linear-Logarithmic `S0` Bounds -/

private lemma inv_E1_le_exp_three {z M : ℕ} (hMeven : Even M) :
    (E1 z M)⁻¹ ≤ Real.exp (3 * ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)) := by
  rw [E1_inv_eq_prod hMeven]
  have hsub : P1 z M ⊆ P1 z 2 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hcop⟩
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ M := even_iff_two_dvd.mp hMeven
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) h2
      omega
    exact mem_P1_two_iff.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hpr, by have := hpr.two_le; omega⟩
  have h1 : ∏ p ∈ P1 z M, (1 + (1 : ℝ) / ((p : ℝ) - 2)) ≤
      Real.exp (∑ p ∈ P1 z M, (1 : ℝ) / ((p : ℝ) - 2)) := by
    refine prod_one_add_le_exp_sum fun p hp => ?_
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp (hsub hp)).2.2.2
    exact div_nonneg zero_le_one (by linarith)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  calc ∑ p ∈ P1 z M, (1 : ℝ) / ((p : ℝ) - 2)
      ≤ ∑ p ∈ P1 z M, 3 * ((1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp (hsub hp)).2.2.2
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
    _ = 3 * ∑ p ∈ P1 z M, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)

lemma sum_bonf_inv_totient_le_exp_two_h {z h R₁ : ℕ} :
    ∑ s ∈ (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁),
        (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) ≤
      Real.exp (2 * ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)) := by
  have hsub2 : P1 z (2 * h) ⊆ P1 z 2 := P1_two_mul_subset_P1_two z h
  have hrew : ∀ s ∈ (P1 z 2).powerset,
      (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) := by
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_P1_two_iff.mp (hsub hp)).2.2.1
    have hsqf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hpr
    rw [KcOmegaTargetModmV2.PrincipalMuPhi.totient_eq_prod_primeFactors_sub_one hsqf,
      primeFactors_prod_primes hpr, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hpr p hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one, one_div]
  have hfilt_sub : (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁) ⊆ (P1 z 2).powerset :=
    (Finset.filter_subset _ _).trans (Finset.powerset_mono.mpr hsub2)
  calc ∑ s ∈ (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁),
          (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)
      ≤ ∑ s ∈ (P1 z 2).powerset, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun _ _ _ => by positivity
    _ = ∑ s ∈ (P1 z 2).powerset, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) :=
        Finset.sum_congr rfl hrew
    _ = ∏ p ∈ P1 z 2, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := (Finset.prod_one_add (P1 z 2)).symm
    _ ≤ Real.exp (∑ p ∈ P1 z 2, (1 : ℝ) / ((p : ℝ) - 1)) := by
        refine prod_one_add_le_exp_sum fun p hp => ?_
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp hp).2.2.2
        exact div_nonneg zero_le_one (by linarith)
    _ ≤ Real.exp (2 * ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp hp).2.2.2
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

lemma rough_div_totient_le_three {z N q : ℕ} (hz : 8 ≤ z) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hrough : ∀ p ∈ q.primeFactors, z < p) (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) ≤ 3 := by
  have hinv := KcOmegaTargetModmV2.PrincipalMuPhi.totient_div_eq_prod hq1
  have heq : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [← inv_div, hinv, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [one_sub_div h1, inv_div]; field_simp [h1, h2]; ring
  rw [heq]
  have h1 : ∏ p ∈ q.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (∑ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine prod_one_add_le_exp_sum fun p hp => ?_
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg zero_le_one (by linarith)
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2pow : 2 ^ q.primeFactors.card ≤ N := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd hq1 (Nat.prod_primeFactors_dvd q)
        _ ≤ N := hqN
    have h2R : (2 : ℝ) ^ q.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h2pow
    have hlog2 := Real.log_le_log (by positivity) h2R
    rw [Real.log_pow] at hlog2
    have hlt2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) q.primeFactors.card]
  have hsum_le : ∑ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
    have hzR : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    calc ∑ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)
        ≤ ∑ _p ∈ q.primeFactors, (1 : ℝ) / (z : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : z < p := hrough p hp
          have hle : (z : ℝ) ≤ (p : ℝ) - 1 := by
            have : (z : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
            linarith
          exact one_div_le_one_div_of_le (by linarith) hle
      _ = (q.primeFactors.card : ℝ) / (z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (2 * Real.log (N : ℝ)) / (z : ℝ) := div_le_div_of_nonneg_right hcard_le (by linarith)
      _ ≤ 1 := (div_le_one (by linarith)).mpr hlog
  exact h1.trans ((Real.exp_le_exp.mpr hsum_le).trans (by linarith [Real.exp_one_lt_d9]))

private lemma sum_rough_inv_totient_le {z N W : ℕ} (hz : 8 ≤ z) (hW1 : 1 ≤ W) (hWN : W ≤ N)
    (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ)) :
    ∑ r ∈ (Finset.Icc 1 W).filter (fun r => isRoughZ z r), (1 : ℝ) / (r.totient : ℝ) ≤
      3 * (1 + Real.log (W : ℝ)) := by
  calc _ ≤ ∑ r ∈ (Finset.Icc 1 W).filter (fun r => isRoughZ z r), 3 * ((1 : ℝ) / (r : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rcases Finset.mem_filter.mp hr with ⟨hrI, hr1, hr_rough⟩
        have hrN : r ≤ N := (Finset.mem_Icc.mp hrI).2.trans hWN
        have hratio := rough_div_totient_le_three hz hr1 hrN hr_rough hlog
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        have hphi_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
        rw [mul_one_div, div_le_div_iff₀ hphi_pos hr_pos, one_mul]
        exact (div_le_iff₀ hphi_pos).mp hratio
    _ = 3 * ∑ r ∈ (Finset.Icc 1 W).filter (fun r => isRoughZ z r), (1 : ℝ) / (r : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 3 * (1 + Real.log (W : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        simpa only [Nat.max_eq_right hW1] using KcOmegaTargetModmV2.PrincipalMuPhiRough.sum_Icc_inv_le W

private lemma bonf_inv_totient_approx_E1_h {z h u R₁ : ℕ} :
    let S1 := (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)
    |(∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
        (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) - E1 z (2 * h * u)| ≤
      Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) := by
  intro S1 S_P1
  set P_u := P1 z (2 * h * u)
  have hPu_eq : P_u = (P1 z (2 * h)).filter (fun p => p.Coprime u) := by
    ext p
    simp only [P_u, P1, Finset.mem_filter, Nat.coprime_mul_iff_right]
    tauto
  have hPu_sub_h : P_u ⊆ P1 z (2 * h) := hPu_eq ▸ Finset.filter_subset _ _
  have hPu_sub : P_u ⊆ P1 z 2 := hPu_sub_h.trans (P1_two_mul_subset_P1_two z h)
  have hS1_eq : S1.filter (fun s => u.Coprime (∏ p ∈ s, p)) =
      P_u.powerset.filter (fun s => s.card ≤ 2 * R₁) := by
    ext s
    simp only [S1, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsP1, hcard⟩, hucop⟩
      refine ⟨fun p hp => ?_, hcard⟩
      rw [hPu_eq]
      exact Finset.mem_filter.mpr ⟨hsP1 hp, (hucop.coprime_dvd_right (Finset.dvd_prod_of_mem id hp)).symm⟩
    · rintro ⟨hsPu, hcard⟩
      refine ⟨⟨hsPu.trans hPu_sub_h, hcard⟩, Nat.Coprime.prod_right fun p hp => ?_⟩
      exact (Finset.mem_filter.mp (hPu_eq ▸ hsPu hp)).2.symm
  have hterm_eq : ∀ s ∈ P_u.powerset,
      (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) =
        ∏ p ∈ s, (-(1 : ℝ) / ((p : ℝ) - 1)) := by
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_P1_two_iff.mp (hPu_sub (hsub hp))).2.2.1
    have hsqf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hpr
    rw [KcOmegaTargetModmV2.PrincipalMuPhi.totient_eq_prod_primeFactors_sub_one hsqf,
      primeFactors_prod_primes hpr, Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hpr p hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]; ring
  have hE1_sum : E1 z (2 * h * u) = ∑ s ∈ P_u.powerset, (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := by
    unfold E1
    have h1 : ∏ p ∈ P_u, (1 - (1 : ℝ) / ((p : ℝ) - 1)) = ∏ p ∈ P_u, (1 + (-(1 : ℝ) / ((p : ℝ) - 1))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [h1, Finset.prod_one_add]
    exact (Finset.sum_congr rfl hterm_eq).symm
  rw [hS1_eq, hE1_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not P_u.powerset (fun s => s.card ≤ 2 * R₁)
    (fun s => (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ))).symm
  have hdiff : (∑ s ∈ P_u.powerset.filter (fun s => s.card ≤ 2 * R₁), (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) -
      (∑ s ∈ P_u.powerset, (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) =
      -(∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁), (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) := by
    linarith
  rw [hdiff, abs_neg]
  set S_phi := ∑ p ∈ P_u, (1 : ℝ) / ((p : ℝ) - 1)
  have hSphi_le : S_phi ≤ 2 * S_P1 := by
    calc S_phi = ∑ p ∈ P_u, (1 : ℝ) / ((p : ℝ) - 1) := rfl
      _ ≤ ∑ p ∈ P_u, 2 * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp (hPu_sub hp)).2.2.2
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * ∑ p ∈ P_u, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * S_P1 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hPu_sub fun _ _ _ => by positivity) (by norm_num)
  have hSphi_nn : 0 ≤ S_phi := Finset.sum_nonneg fun p hp => by
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp (hPu_sub hp)).2.2.2
    exact div_nonneg zero_le_one (by linarith)
  have hSP1_nn : 0 ≤ 2 * S_P1 := hSphi_nn.trans hSphi_le
  have hgroup : (∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁),
        |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)|) =
      ∑ r ∈ Finset.Ioc (2 * R₁) P_u.card,
        ∑ s ∈ P_u.powersetCard r, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) := by
    have hbiu : P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁) =
        (Finset.Ioc (2 * R₁) P_u.card).biUnion (fun r => P_u.powersetCard r) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hs, hgt⟩; exact ⟨s.card, ⟨by omega, Finset.card_le_card hs⟩, hs, rfl⟩
      · rintro ⟨r, ⟨hgt, _⟩, hs, rfl⟩; exact ⟨hs, by omega⟩
    rw [hbiu, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s hs => ?_
      have hsP := (Finset.mem_powersetCard.mp hs).1
      rw [hterm_eq s (Finset.mem_powerset.mpr hsP), Finset.abs_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp (hPu_sub (hsP hp))).2.2.2
      rw [abs_div, abs_neg, abs_one, abs_of_nonneg (by linarith)]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  calc |∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁), (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)|
      ≤ ∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁),
          |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.Ioc (2 * R₁) P_u.card,
          ∑ s ∈ P_u.powersetCard r, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) := hgroup
    _ ≤ ∑ r ∈ Finset.Ioc (2 * R₁) P_u.card, (2 * S_P1) ^ r / (Nat.factorial r : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 : (Nat.factorial r : ℝ) * ∑ s ∈ P_u.powersetCard r, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ S_phi ^ r :=
          sum_powersetCard_prod_le (fun p hp => by
            have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_P1_two_iff.mp (hPu_sub hp)).2.2.2
            exact div_nonneg zero_le_one (by linarith)) r
        have h2 : ∑ s ∈ P_u.powersetCard r, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ S_phi ^ r / (Nat.factorial r : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)), mul_comm]; exact h1
        exact h2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hSphi_nn hSphi_le r) (Nat.cast_nonneg _))
    _ ≤ ∑ j ∈ Finset.range (P_u.card + 1),
          ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) * ((2 * S_P1) ^ j / (Nat.factorial j : ℝ)) := by
        have hstep : ∑ r ∈ Finset.Ioc (2 * R₁) P_u.card, (2 * S_P1) ^ r / (Nat.factorial r : ℝ) ≤
            ∑ r ∈ Finset.Ioc (2 * R₁) P_u.card,
              ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
                ((2 * S_P1) ^ (r - 2 * R₁) / (Nat.factorial (r - 2 * R₁) : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hgt : 2 * R₁ < r := (Finset.mem_Ioc.mp hr).1
          have hadd : 2 * R₁ + (r - 2 * R₁) = r := by omega
          have hfac : Nat.factorial (2 * R₁) * Nat.factorial (r - 2 * R₁) ≤ Nat.factorial r := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * R₁ ≤ r by omega)
            have hch : 1 ≤ r.choose (2 * R₁) := Nat.choose_pos (by omega)
            nlinarith
          have hfacR : (Nat.factorial (2 * R₁) : ℝ) * (Nat.factorial (r - 2 * R₁) : ℝ) ≤ (Nat.factorial r : ℝ) := by
            exact_mod_cast hfac
          rw [← mul_div_mul_comm, ← pow_add, hadd]
          exact div_le_div_of_nonneg_left (pow_nonneg hSP1_nn r)
            (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hfacR
        refine hstep.trans ?_
        have hinj : ∀ r₁ ∈ Finset.Ioc (2 * R₁) P_u.card, ∀ r₂ ∈ Finset.Ioc (2 * R₁) P_u.card,
            r₁ - 2 * R₁ = r₂ - 2 * R₁ → r₁ = r₂ := fun r₁ hr₁ r₂ hr₂ heq => by
          have := (Finset.mem_Ioc.mp hr₁).1; have := (Finset.mem_Ioc.mp hr₂).1; omega
        have himg : (∑ r ∈ Finset.Ioc (2 * R₁) P_u.card,
              ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
                ((2 * S_P1) ^ (r - 2 * R₁) / (Nat.factorial (r - 2 * R₁) : ℝ))) =
            ∑ j ∈ (Finset.Ioc (2 * R₁) P_u.card).image (fun r => r - 2 * R₁),
              ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) * ((2 * S_P1) ^ j / (Nat.factorial j : ℝ)) :=
          (Finset.sum_image (f := fun j => ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
            ((2 * S_P1) ^ j / (Nat.factorial j : ℝ))) hinj).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
        have := (Finset.mem_Ioc.mp hr).2
        exact Finset.mem_range.mpr (by omega)
    _ = ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
          ∑ j ∈ Finset.range (P_u.card + 1), (2 * S_P1) ^ j / (Nat.factorial j : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) * Real.exp (2 * S_P1) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hSP1_nn _) (by positivity)
    _ = _ := mul_comm _ _

private lemma prod_le_one_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsp : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    have hsl := ih hs0 hs1
    nlinarith only [ha0, ha1, hsp, hsl]

private lemma one_le_prod_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    nlinarith only [ha1, hs1]

private lemma prod_le_prod_of_subset_real {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hsub : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hsub]
  have hs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => by linarith [h1 i (hsub hi)]
  have hd : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real fun i hi => h1 i (Finset.mem_sdiff.mp hi).1
  nlinarith only [hs, hd]

private lemma C2_le_one : C2 ≤ 1 := by
  have hhas := KcOmegaTargetModmV2.PrincipalMuPhiRough.multipliable_twin_prime_factor.hasProd
  have htend : Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ Finset.range N, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)
      Filter.atTop (nhds C2) := hhas.tendsto_prod_nat
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
  refine prod_le_one_real (fun p _ => ?_) (fun p _ => ?_)
  · split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
      linarith
    · norm_num
  · split_ifs
    · have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · exact le_rfl

private lemma prod_Icc_sub_one_div_sub_two {m : ℕ} (hm : 3 ≤ m) :
    ∏ n ∈ Finset.Icc 3 m, (((n : ℝ) - 1) / ((n : ℝ) - 2)) = (m : ℝ) - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; norm_num
    · have hk3 : 3 ≤ k := by omega
      have hset : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 3 k := by simp
      rw [hset, Finset.prod_insert hnot, ih hk3]
      have hkR : (k : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      push_cast
      have h1 : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
      have h2 : (k : ℝ) + 1 - 2 = (k : ℝ) - 1 := by ring
      rw [h1, h2]
      field_simp [hkR]

lemma S0_two_mul_eq_S0 {K : ℕ} (hK : 1 ≤ K) : S0 (2 * K) = S0 K := by
  unfold S0 KcOmegaTargetModmV2.PrincipalMuPhi.S0
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  rw [Nat.primeFactors_mul (by norm_num) (by omega), Finset.filter_union]
  simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro (⟨⟨_, hd2, _⟩, hgt⟩ | h)
    · have := Nat.le_of_dvd (by norm_num) hd2; omega
    · exact h
  · intro h; right; exact h

lemma S0_le_linear_log_cube {x K : ℕ} (hL : 10 ≤ Real.log (x : ℝ))
    (hK1 : 1 ≤ K) (hK3 : K ≤ x * x * x) :
    S0 K ≤ 60 * Real.log (x : ℝ) := by
  have hS0_eq : S0 K = 2 * C2 * rho K := rfl
  rw [hS0_eq]
  set L : ℝ := Real.log (x : ℝ)
  set M : ℕ := ⌊5 * L⌋₊
  have hM3 : 3 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hM_le : (M : ℝ) ≤ 5 * L := Nat.floor_le (by linarith)
  have hM_ge : 5 * L - 1 < (M : ℝ) := by
    dsimp only [M]; linarith [Nat.lt_floor_add_one (5 * L)]
  set P_odd := K.primeFactors.filter (fun p => 2 < p)
  have hsplit : rho K =
      (∏ p ∈ P_odd.filter (fun p => p ≤ M), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ P_odd.filter (fun p => ¬ p ≤ M), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    unfold rho
    exact (Finset.prod_filter_mul_prod_filter_not P_odd (fun p => p ≤ M) _).symm
  have hsm : ∏ p ∈ P_odd.filter (fun p => p ≤ M), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 5 * L := by
    have hsub : P_odd.filter (fun p => p ≤ M) ⊆ Finset.Icc 3 M := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpodd, hpM⟩
      have hgt2 : 2 < p := (Finset.mem_filter.mp hpodd).2
      exact Finset.mem_Icc.mpr ⟨by omega, hpM⟩
    have h1 : ∏ p ∈ P_odd.filter (fun p => p ≤ M), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
        ∏ n ∈ Finset.Icc 3 M, ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
      refine prod_le_prod_of_subset_real hsub fun n hn => ?_
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [one_le_div (by linarith)]; linarith
    rw [prod_Icc_sub_one_div_sub_two hM3] at h1
    linarith
  have hlg : ∏ p ∈ P_odd.filter (fun p => ¬ p ≤ M), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 6 := by
    have hrew : ∏ p ∈ P_odd.filter (fun p => ¬ p ≤ M), ((p : ℝ) - 1) / ((p : ℝ) - 2) =
        ∏ p ∈ P_odd.filter (fun p => ¬ p ≤ M), (1 + (1 : ℝ) / ((p : ℝ) - 2)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hrew]
    have hexp : ∏ p ∈ P_odd.filter (fun p => ¬ p ≤ M), (1 + (1 : ℝ) / ((p : ℝ) - 2)) ≤
        Real.exp (∑ p ∈ P_odd.filter (fun p => ¬ p ≤ M), (1 : ℝ) / ((p : ℝ) - 2)) := by
      refine prod_one_add_le_exp_sum fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact div_nonneg zero_le_one (by linarith)
    have hcard : ((P_odd.filter (fun p => ¬ p ≤ M)).card : ℝ) ≤ 6 * L := by
      have h2pow : 2 ^ K.primeFactors.card ≤ x * x * x := by
        calc 2 ^ K.primeFactors.card = ∏ _p ∈ K.primeFactors, 2 := (Finset.prod_const 2).symm
          _ ≤ ∏ p ∈ K.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ K := Nat.le_of_dvd hK1 (Nat.prod_primeFactors_dvd K)
          _ ≤ x * x * x := hK3
      have h2R : (2 : ℝ) ^ K.primeFactors.card ≤ (x : ℝ) ^ 3 := by
        rw [show (x : ℝ) ^ 3 = (x : ℝ) * (x : ℝ) * (x : ℝ) by ring]; exact_mod_cast h2pow
      have hlog := Real.log_le_log (by positivity) h2R
      rw [Real.log_pow, Real.log_pow] at hlog
      have hlog' : (K.primeFactors.card : ℝ) * Real.log 2 ≤ 3 * L := by simpa [L] using hlog
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hsub_c : ((P_odd.filter (fun p => ¬ p ≤ M)).card : ℝ) ≤ (K.primeFactors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      nlinarith [Nat.cast_nonneg (α := ℝ) K.primeFactors.card]
    have hsum_tight : ∑ p ∈ P_odd.filter (fun p => ¬ p ≤ M), (1 : ℝ) / ((p : ℝ) - 2) ≤ 8 / 5 := by
      calc _ ≤ ∑ _p ∈ P_odd.filter (fun p => ¬ p ≤ M), (1 : ℝ) / (4 * L) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hgt : M < p := by have := (Finset.mem_filter.mp hp).2; omega
            have hpR : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = ((P_odd.filter (fun p => ¬ p ≤ M)).card : ℝ) / (4 * L) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (6 * L) / (4 * L) := div_le_div_of_nonneg_right hcard (by linarith)
        _ = 3 / 2 := by field_simp [show L ≠ 0 by linarith]; ring
        _ ≤ 8 / 5 := by norm_num
    have he85 : Real.exp (8 / 5 : ℝ) ≤ 6 := by
      have h1 : Real.exp (8 / 5 : ℝ) ^ 5 = Real.exp 8 := by
        rw [← Real.exp_nat_mul]; push_cast; congr 1; norm_num
      have h2 : Real.exp 8 ≤ (2.72 : ℝ) ^ 8 := by
        calc Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 8
      have h3 : (2.72 : ℝ) ^ 8 ≤ (6 : ℝ) ^ 5 := by norm_num
      have hpow5 : Real.exp (8 / 5 : ℝ) ^ 5 ≤ (6 : ℝ) ^ 5 := by linarith
      by_contra hgt
      push Not at hgt
      have hlt : (6 : ℝ) ^ 5 < Real.exp (8 / 5 : ℝ) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    exact hexp.trans ((Real.exp_le_exp.mpr hsum_tight).trans he85)
  have hrho_le : rho K ≤ 30 * L := by
    rw [hsplit]
    have hlg_nn : 0 ≤ ∏ p ∈ P_odd.filter (fun p => ¬ p ≤ M), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact div_nonneg (by linarith) (by linarith)
    calc _ ≤ (5 * L) * 6 := mul_le_mul hsm hlg hlg_nn (by linarith)
      _ = 30 * L := by ring
  have hC2_1 : C2 ≤ 1 := C2_le_one
  have hC2_nn : 0 ≤ C2 := C2_pos.le
  calc 2 * C2 * rho K ≤ 2 * 1 * (30 * L) := mul_le_mul (by linarith) hrho_le (rho_nonneg K) (by norm_num)
    _ = 60 * L := by ring

private lemma rough_moebius_div_totient_mul_primePow_le {z N W M r : ℕ} {E_r : ℝ}
    (hz : 8 ≤ z) (hW1 : 1 ≤ W) (hWN : W ≤ N)
    (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ))
    (hr_pp : IsPrimePow r) (hr_rough : isRoughZ z r)
    (hOff : |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (M * r) ∧ isRoughZ z d),
        (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ E_r) :
    |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
        (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ)| ≤
      (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
  obtain ⟨p, k, hpr_nat, hk_pos, rfl⟩ := (isPrimePow_nat_iff r).mp hr_pp
  have hpr : Nat.Prime p := hpr_nat
  have hr1 : 1 ≤ p ^ k := Nat.one_le_pow k p hpr.pos
  have hphi_r_pos : (0 : ℝ) < ((p ^ k).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have hp_gt_z : z < p := by
    have hmem : p ∈ (p ^ k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr, dvd_pow_self p (by omega), by omega⟩
    exact hr_rough.2 p hmem
  set D_M := (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d)
  have hsplit : (∑ d ∈ D_M, (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)) =
      (∑ d ∈ D_M.filter (fun d => d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)) +
      (∑ d ∈ D_M.filter (fun d => ¬ d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not D_M (fun d => d.Coprime (p ^ k)) _).symm
  rw [hsplit]
  have hoff_eq : (∑ d ∈ D_M.filter (fun d => d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)) =
      (1 / ((p ^ k).totient : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (M * p ^ k) ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ) := by
    have hfilt : D_M.filter (fun d => d.Coprime (p ^ k)) =
        (Finset.Icc 1 W).filter (fun d => d.Coprime (M * p ^ k) ∧ isRoughZ z d) := by
      ext d; simp only [D_M, Finset.mem_filter, Nat.coprime_mul_iff_right]; tauto
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_cop_r : d.Coprime (p ^ k) := (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd).2.1).2
    rw [Nat.totient_mul hd_cop_r, Nat.cast_mul]; ring
  have hoff_bd : |∑ d ∈ D_M.filter (fun d => d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| ≤
      (1 / ((p ^ k).totient : ℝ)) * E_r := by
    rw [hoff_eq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hOff (by positivity)
  have hdiag_bd : |∑ d ∈ D_M.filter (fun d => ¬ d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| ≤
      (1 / ((p ^ k).totient : ℝ)) * (3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
    set D_diag := (D_M.filter (fun d => ¬ d.Coprime (p ^ k))).filter Squarefree
    have hdrop : (∑ d ∈ D_M.filter (fun d => ¬ d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)) =
        ∑ d ∈ D_diag, (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ) := by
      dsimp only [D_diag]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsq : Squarefree d
      · rw [ite_eq_left hsq]
      · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_div]
    rw [hdrop]
    have hterm_le : ∀ d ∈ D_diag, |(μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| ≤
        (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (1 / ((d / p).totient : ℝ)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd1, hsq⟩
      rcases Finset.mem_filter.mp hd1 with ⟨hdM, hncop⟩
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdM).1).1
      have hpd : p ∣ d := by
        by_contra hnp
        have hcop_p : d.Coprime p := (hpr.coprime_iff_not_dvd.mpr hnp).symm
        exact hncop (hcop_p.pow_right k)
      have hcop_dp : (d / p).Coprime p := by
        by_contra hnc
        have hdiv : p ∣ d / p := by
          by_contra hnp
          exact hnc (hpr.coprime_iff_not_dvd.mpr hnp).symm
        have hp2 : p * p ∣ d := by
          obtain ⟨t, ht⟩ := hdiv
          exact ⟨t, by rw [← Nat.mul_div_cancel' hpd, ht]; ring⟩
        have hunit := hsq p hp2
        exact hpr.ne_one (Nat.isUnit_iff.mp hunit)
      have hmul_eq : d * p ^ k = (d / p) * p ^ (k + 1) := by
        calc d * p ^ k = (p * (d / p)) * p ^ k := by rw [Nat.mul_div_cancel' hpd]
          _ = (d / p) * (p ^ k * p) := by ring
          _ = (d / p) * p ^ (k + 1) := by rw [pow_succ]
      have htot_eq : (d * p ^ k).totient = p * (p ^ k).totient * (d / p).totient := by
        rw [hmul_eq, Nat.totient_mul (hcop_dp.pow_right (k + 1)),
          Nat.totient_prime_pow hpr (by omega : 0 < k + 1),
          Nat.totient_prime_pow hpr hk_pos]
        have hpow : p ^ k = p * p ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [show k + 1 - 1 = k by omega, hpow]; ring
      have hd'_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hpr.pos
      have hphi_d'_pos : (0 : ℝ) < ((d / p).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd'_pos)
      have hmu1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hz_le_p : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt_z.le
      have habs_tot : |(((d * p ^ k).totient : ℕ) : ℝ)| = (((d * p ^ k).totient : ℕ) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, habs_tot, htot_eq, Nat.cast_mul, Nat.cast_mul]
      calc |(μ d : ℝ)| / ((p : ℝ) * ((p ^ k).totient : ℝ) * ((d / p).totient : ℝ))
          ≤ 1 / ((p : ℝ) * ((p ^ k).totient : ℝ) * ((d / p).totient : ℝ)) :=
            div_le_div_of_nonneg_right hmu1 (by positivity)
        _ ≤ 1 / ((z : ℝ) * ((p ^ k).totient : ℝ) * ((d / p).totient : ℝ)) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz_le_p hphi_r_pos.le) hphi_d'_pos.le)
        _ = (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (1 / ((d / p).totient : ℝ)) := by ring
    calc |∑ d ∈ D_diag, (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)|
        ≤ ∑ d ∈ D_diag, |(μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D_diag, (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (1 / ((d / p).totient : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * ∑ d ∈ D_diag, (1 : ℝ) / ((d / p).totient : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) *
            ∑ d' ∈ (Finset.Icc 1 W).filter (fun d' => isRoughZ z d'), (1 : ℝ) / (d'.totient : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hinj : ∀ d₁ ∈ D_diag, ∀ d₂ ∈ D_diag, d₁ / p = d₂ / p → d₁ = d₂ := by
            intro d₁ hd₁ d₂ hd₂ heq
            have hpd₁ : p ∣ d₁ := by
              by_contra hnp
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
                ((hpr.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
            have hpd₂ : p ∣ d₂ := by
              by_contra hnp
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
                ((hpr.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
            rw [← Nat.mul_div_cancel' hpd₁, ← Nat.mul_div_cancel' hpd₂, heq]
          have himg : ∑ d ∈ D_diag, (1 : ℝ) / ((d / p).totient : ℝ) =
              ∑ d' ∈ D_diag.image (fun d => d / p), (1 : ℝ) / (d'.totient : ℝ) :=
            (Finset.sum_image (f := fun d' => (1 : ℝ) / (d'.totient : ℝ)) hinj).symm
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro d' hd'
          rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
          have hdM := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
          rcases Finset.mem_filter.mp hdM with ⟨hdI, _, hd1, hd_rough⟩
          have hpd : p ∣ d := by
            by_contra hnp
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
              ((hpr.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
          have hd'_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hd1 hpd) hpr.pos
          have hd'_le : d / p ≤ W := (Nat.div_le_self d p).trans (Finset.mem_Icc.mp hdI).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd'_pos, hd'_le⟩, hd'_pos, fun q hq => ?_⟩
          have hqd : q ∣ d := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hpd)
          exact hd_rough q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, by omega⟩)
      _ ≤ (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (3 * (1 + Real.log (W : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_rough_inv_totient_le hz hW1 hWN hlog) (by positivity)
      _ = (1 / ((p ^ k).totient : ℝ)) * (3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by ring
  exact (abs_add_le _ _).trans ((add_le_add hoff_bd hdiag_bd).trans_eq (by ring))

private lemma sum_Ioc_sub_Ioc_eq {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hmid : a₂ ≤ b₁) (hb : b₁ ≤ b₂)
    (g : ℕ → ℂ) :
    (∑ u ∈ Finset.Ioc a₁ b₁, g u) - (∑ u ∈ Finset.Ioc a₂ b₂, g u) =
      (∑ u ∈ Finset.Ioc a₁ a₂, g u) - (∑ u ∈ Finset.Ioc b₁ b₂, g u) := by
  have h1 : Finset.Ioc a₁ b₂ = Finset.Ioc a₁ b₁ ∪ Finset.Ioc b₁ b₂ := by
    ext u; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have h2 : Finset.Ioc a₁ b₂ = Finset.Ioc a₁ a₂ ∪ Finset.Ioc a₂ b₂ := by
    ext u; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Ioc a₁ b₁) (Finset.Ioc b₁ b₂) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 => by
      have := (Finset.mem_Ioc.mp hu1).2; have := (Finset.mem_Ioc.mp hu2).1; omega
  have hd2 : Disjoint (Finset.Ioc a₁ a₂) (Finset.Ioc a₂ b₂) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 => by
      have := (Finset.mem_Ioc.mp hu1).2; have := (Finset.mem_Ioc.mp hu2).1; omega
  have hs1 : ∑ u ∈ Finset.Ioc a₁ b₂, g u = (∑ u ∈ Finset.Ioc a₁ b₁, g u) + ∑ u ∈ Finset.Ioc b₁ b₂, g u := by
    rw [h1, Finset.sum_union hd1]
  have hs2 : ∑ u ∈ Finset.Ioc a₁ b₂, g u = (∑ u ∈ Finset.Ioc a₁ a₂, g u) + ∑ u ∈ Finset.Ioc a₂ b₂, g u := by
    rw [h2, Finset.sum_union hd2]
  have heq : (∑ u ∈ Finset.Ioc a₁ b₁, g u) + ∑ u ∈ Finset.Ioc b₁ b₂, g u =
      (∑ u ∈ Finset.Ioc a₁ a₂, g u) + ∑ u ∈ Finset.Ioc a₂ b₂, g u := hs1.symm.trans hs2
  exact sub_eq_sub_iff_add_eq_add.mpr heq

/-! ### 2. Principal-Character Evaluation for Signed-Shift `T1` and `T2` -/

lemma principal_T1_eval_signed {b : ℤ} (hb : b ≠ 0) {z x U R₁ : ℕ} {E_r S0_max : ℝ}
    (hz : max 8 (Int.natAbs b) ≤ z) (hU : 16 ≤ U) (h2Ux : 2 * U + 2 * Int.natAbs b ≤ x)
    (hxh : 6 * Int.natAbs b * x ≤ x * x * x)
    (hlog : 2 * Real.log ((3 * x : ℕ) : ℝ) ≤ (z : ℝ))
    (hEr_nn : 0 ≤ E_r) (hS0_nn : 0 ≤ S0_max)
    (hS0_bd : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ x * x * x → S0 M ≤ S0_max)
    (hRough : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ x * x * x →
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ E_r ∧
      |(∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) - S0 M / E1 z M| ≤
        (1 + S0 M) * E_r)
    (F : ℕ → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) :
    let h := Int.natAbs b
    let S1 := (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)
    let L2 := Real.log ((2 * x : ℕ) : ℝ)
    let E_bonf := Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ))
    ‖(∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRoughZ z d),
        (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (shiftNat b (d * (x / d))) (shiftNat b (d * (2 * x / d)))).filter
            (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (d * ∏ p ∈ s, p)),
            ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
      ∑ u ∈ (shiftIoc b x).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ))),
        (S0 (h * u) : ℂ) * F u‖ ≤
      6 * (U : ℝ) * L2 * Real.exp (2 * S_P1) +
      (x : ℝ) * (L2 * Real.exp (2 * S_P1) * E_r +
        Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
        S0_max * Real.exp (3 * S_P1) * E_bonf) := by
  intro h S1 S_P1 L2 E_bonf
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  have hz8 : 8 ≤ z := le_trans (le_max_left 8 h) hz
  have hhz : h ≤ z := le_trans (le_max_right 8 h) hz
  have hx16 : 16 ≤ x := by omega
  have hL2_nn : 0 ≤ L2 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * x))
  have hcast_x := shiftNat_cast_of_gt (b := b) (n := x) (by omega)
  have hcast_2x := shiftNat_cast_of_gt (b := b) (n := 2 * x) (by omega)
  set D_set := (Finset.Icc 1 U).filter (fun d => isRoughZ z d)
  set U_fix := (shiftIoc b x).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)))
  let P_fix : ℂ := ∑ d ∈ D_set,
      (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
          ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u
  have hd_cop_s : ∀ d ∈ D_set, ∀ s ∈ S1, d.Coprime (∏ p ∈ s, p) := by
    intro d hd s hs
    have hd_rough := (Finset.mem_filter.mp hd).2
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    refine Nat.Coprime.prod_right fun p hp => ?_
    rcases mem_P1_two_mul_iff.mp (hsP hp) with ⟨_, hpz, hpr, _, _⟩
    refine (hpr.coprime_iff_not_dvd.mpr fun hpd => ?_).symm
    have hgt := hd_rough.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by have := hd_rough.1; omega⟩)
    omega
  have hshift :
      ‖(∑ d ∈ D_set, (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (shiftNat b (d * (x / d))) (shiftNat b (d * (2 * x / d)))).filter
            (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (d * ∏ p ∈ s, p)),
            ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) - P_fix‖ ≤
      6 * (U : ℝ) * L2 * Real.exp (2 * S_P1) := by
    dsimp only [P_fix]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ D_set, ‖_‖
        ≤ ∑ _d ∈ D_set, 6 * L2 * Real.exp (2 * S_P1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_filter.mp hd with ⟨hdI, hd1, hd_rough⟩
          have hdU : d ≤ U := (Finset.mem_Icc.mp hdI).2
          have hd_pos : 0 < d := by omega
          rw [← mul_sub, norm_mul]
          have hmu1 : ‖(μ d : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          refine (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans ?_
          rw [one_mul, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          have hdx_le : d * (x / d) ≤ x := Nat.mul_div_le x d
          have hdx_ge : x < d * (x / d) + d := by
            have := Nat.lt_div_mul_add (a := x) hd_pos; linarith
          have hd2x_le : d * (2 * x / d) ≤ 2 * x := Nat.mul_div_le (2 * x) d
          have hd2x_ge : 2 * x < d * (2 * x / d) + d := by
            have := Nat.lt_div_mul_add (a := 2 * x) hd_pos; linarith
          have hcast_Ad := shiftNat_cast_of_gt (b := b) (n := d * (x / d)) (by omega)
          have hcast_Bd := shiftNat_cast_of_gt (b := b) (n := d * (2 * x / d)) (by omega)
          set Ad := shiftNat b (d * (x / d))
          set Bd := shiftNat b (d * (2 * x / d))
          have hAd_le : Ad ≤ shiftNat b x := by omega
          have hAd_gap : shiftNat b x - Ad ≤ d := by omega
          have hBd_le : Bd ≤ shiftNat b (2 * x) := by omega
          have hBd_gap : shiftNat b (2 * x) - Bd ≤ d := by omega
          have hBd_ge : shiftNat b x ≤ Bd := by omega
          have hdiff_s : ∀ s ∈ S1,
              ‖((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                  (∑ u ∈ (Finset.Ioc Ad Bd).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (d * ∏ p ∈ s, p)),
                    ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
                ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                  (∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
                    ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u)‖ ≤
              (6 * L2) * ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) := by
            intro s hs
            rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
            set q := ∏ p ∈ s, p
            have hphi_eq : ((d * q).totient : ℝ) = (d.totient : ℝ) * (q.totient : ℝ) := by
              exact_mod_cast Nat.totient_mul (hd_cop_s d hd s hs)
            let P_u : ℕ → Prop := fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (d * q)
            have hUfix_eq : U_fix.filter (fun u => u.Coprime (d * q)) =
                (Finset.Ioc (shiftNat b x) (shiftNat b (2 * x))).filter P_u := by
              ext u; simp only [U_fix, shiftIoc, P_u, Finset.mem_filter, and_assoc]
            rw [hUfix_eq]
            let g : ℕ → ℂ := fun u =>
              if P_u u then ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u else 0
            have hsub_eq : (∑ u ∈ (Finset.Ioc Ad Bd).filter P_u,
                  ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
                (∑ u ∈ (Finset.Ioc (shiftNat b x) (shiftNat b (2 * x))).filter P_u,
                  ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) =
                (∑ u ∈ Finset.Ioc Ad (shiftNat b x), g u) - (∑ u ∈ Finset.Ioc Bd (shiftNat b (2 * x)), g u) := by
              rw [Finset.sum_filter, Finset.sum_filter]
              exact sum_Ioc_sub_Ioc_eq hAd_le hBd_ge hBd_le g
            have hg_bd : ∀ u, Ad < u → u ≤ shiftNat b (2 * x) → ‖g u‖ ≤ L2 := by
              intro u hu1 hu2
              dsimp only [g]; split_ifs
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hn_pos : 1 ≤ Int.toNat ((u : ℤ) + b) := by omega
                have hn_le : Int.toNat ((u : ℤ) + b) ≤ 2 * x := by omega
                have h1 : 0 ≤ Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
                have h2 : Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) ≤ L2 :=
                  Real.log_le_log (Nat.cast_pos.mpr hn_pos) (by exact_mod_cast hn_le)
                have h3 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
                have h4 : Real.log (d : ℝ) ≤ L2 := Real.log_le_log (Nat.cast_pos.mpr hd_pos) (by exact_mod_cast (by omega : d ≤ 2 * x))
                have habs : |Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ)| ≤ L2 :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                exact (mul_le_mul habs (hF u) (norm_nonneg _) hL2_nn).trans_eq (mul_one L2)
              · simp [hL2_nn]
            have hsum_diff_bd : ‖(∑ u ∈ Finset.Ioc Ad (shiftNat b x), g u) -
                (∑ u ∈ Finset.Ioc Bd (shiftNat b (2 * x)), g u)‖ ≤ 2 * (d : ℝ) * L2 := by
              have hA_bd : ‖∑ u ∈ Finset.Ioc Ad (shiftNat b x), g u‖ ≤ (d : ℝ) * L2 := by
                calc _ ≤ ∑ u ∈ Finset.Ioc Ad (shiftNat b x), ‖g u‖ := norm_sum_le _ _
                  _ ≤ ∑ _u ∈ Finset.Ioc Ad (shiftNat b x), L2 := Finset.sum_le_sum fun u hu =>
                      hg_bd u (Finset.mem_Ioc.mp hu).1 ((Finset.mem_Ioc.mp hu).2.trans (by omega))
                  _ = ((Finset.Ioc Ad (shiftNat b x)).card : ℝ) * L2 := by simp
                  _ ≤ (d : ℝ) * L2 := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast hAd_gap) hL2_nn
              have hB_bd : ‖∑ u ∈ Finset.Ioc Bd (shiftNat b (2 * x)), g u‖ ≤ (d : ℝ) * L2 := by
                calc _ ≤ ∑ u ∈ Finset.Ioc Bd (shiftNat b (2 * x)), ‖g u‖ := norm_sum_le _ _
                  _ ≤ ∑ _u ∈ Finset.Ioc Bd (shiftNat b (2 * x)), L2 := Finset.sum_le_sum fun u hu =>
                      hg_bd u (by have := (Finset.mem_Ioc.mp hu).1; omega) (Finset.mem_Ioc.mp hu).2
                  _ = ((Finset.Ioc Bd (shiftNat b (2 * x))).card : ℝ) * L2 := by simp
                  _ ≤ (d : ℝ) * L2 := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast hBd_gap) hL2_nn
              exact (norm_sub_le _ _).trans (by linarith)
            rw [hsub_eq, hphi_eq]
            have hratio := rough_div_totient_le_three hz8 hd1 (by omega : d ≤ 3 * x) hd_rough hlog
            calc (1 / ((d.totient : ℝ) * (q.totient : ℝ))) * ‖_‖
                ≤ (1 / ((d.totient : ℝ) * (q.totient : ℝ))) * (2 * (d : ℝ) * L2) :=
                  mul_le_mul_of_nonneg_left hsum_diff_bd (by positivity)
              _ = (2 * ((d : ℝ) / (d.totient : ℝ)) * L2) * ((1 : ℝ) / (q.totient : ℝ)) := by ring
              _ ≤ (6 * L2) * ((1 : ℝ) / (q.totient : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          calc ∑ s ∈ S1, ‖_‖ ≤ ∑ s ∈ S1, (6 * L2) * ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) :=
                Finset.sum_le_sum hdiff_s
            _ = (6 * L2) * ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ (6 * L2) * Real.exp (2 * S_P1) := mul_le_mul_of_nonneg_left sum_bonf_inv_totient_le_exp_two_h (by positivity)
      _ = (D_set.card : ℝ) * (6 * L2 * Real.exp (2 * S_P1)) := by simp
      _ ≤ (U : ℝ) * (6 * L2 * Real.exp (2 * S_P1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      _ = 6 * (U : ℝ) * L2 * Real.exp (2 * S_P1) := by ring
  have hPfix_swap : P_fix = ∑ u ∈ U_fix,
      ((∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
          (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ) *
      (((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) *
          (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d), (μ d : ℝ) / (Nat.totient d : ℝ)) +
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) : ℝ) : ℂ) * F u := by
    dsimp only [P_fix]
    have h1 : ∀ d ∈ D_set,
        (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
            ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u =
        ∑ u ∈ U_fix, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (((μ d : ℝ) / (Nat.totient d : ℝ)) * (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ))) : ℂ) * F u
          else 0 := by
      intro d hd
      rw [Finset.mul_sum]
      have hs_rew : ∀ s ∈ S1,
          (μ d : ℂ) * (((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
              ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) =
          ∑ u ∈ U_fix, if u.Coprime d ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (((μ d : ℝ) / (Nat.totient d : ℝ)) * (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ))) : ℂ) * F u
          else 0 := by
        intro s hs
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := U_fix)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hphi : ((d * ∏ p ∈ s, p).totient : ℂ) = (d.totient : ℂ) * (((∏ p ∈ s, p).totient : ℕ) : ℂ) := by
          exact_mod_cast Nat.totient_mul (hd_cop_s d hd s hs)
        simp only [Nat.coprime_mul_iff_right]
        split_ifs
        · rw [hphi]; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hs_rew, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hD_filt : (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d) =
        D_set.filter (fun d => u.Coprime d) := by
      ext d
      simp only [D_set, Finset.mem_filter, Nat.coprime_mul_iff_right]
      constructor
      · rintro ⟨hdI, ⟨⟨_, _⟩, hdu⟩, hdr⟩; exact ⟨⟨hdI, hdr⟩, hdu.symm⟩
      · rintro ⟨⟨hdI, hdr⟩, hud⟩
        exact ⟨hdI, ⟨⟨(coprime_two_iff_odd d).mpr (odd_of_isRoughZ (by omega) hdr),
          coprime_of_isRoughZ hh1 hhz hdr⟩, hud.symm⟩, hdr⟩
    rw [hD_filt]
    have hlin : Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) *
          (∑ d ∈ D_set.filter (fun d => u.Coprime d), (μ d : ℝ) / (Nat.totient d : ℝ)) +
        ∑ d ∈ D_set.filter (fun d => u.Coprime d), -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) =
        ∑ d ∈ D_set.filter (fun d => u.Coprime d),
          ((μ d : ℝ) / (Nat.totient d : ℝ)) * (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hlin, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_filter (s := S1), Finset.sum_filter (s := D_set), Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hvs : u.Coprime (∏ p ∈ s, p)
    · rw [ite_eq_left hvs, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by
        by_cases hvd : u.Coprime d
        · rw [ite_eq_left ⟨hvd, hvs⟩, ite_eq_left hvd]; push_cast; ring
        · rw [ite_eq_right (fun h => hvd h.1), ite_eq_right hvd]; ring
    · rw [ite_eq_right hvs]
      exact Finset.sum_eq_zero fun d _ => by simp [hvs]
  have hmain_err : ‖P_fix - ∑ u ∈ U_fix, (S0 (h * u) : ℂ) * F u‖ ≤
      (x : ℝ) * (L2 * Real.exp (2 * S_P1) * E_r +
        Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
        S0_max * Real.exp (3 * S_P1) * E_bonf) := by
    rw [hPfix_swap, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ U_fix, ‖_‖
        ≤ ∑ _u ∈ U_fix, (L2 * Real.exp (2 * S_P1) * E_r +
            Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
            S0_max * Real.exp (3 * S_P1) * E_bonf) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
          have hu1 : 1 ≤ u := by omega
          have hM_ge2 : 2 ≤ 2 * h * u := by nlinarith only [hh1, hu1]
          have hM_ev : Even (2 * h * u) := by rw [mul_assoc]; exact even_two_mul (h * u)
          have hu_le3x : u ≤ 3 * x := by omega
          have hM_le : 2 * h * u ≤ x * x * x := by
            have h1 : 2 * h * u ≤ 6 * h * x := by nlinarith only [hu_le3x]
            exact h1.trans hxh
          have hS0_eq : S0 (2 * h * u) = S0 (h * u) := by
            rw [mul_assoc]; exact S0_two_mul_eq_S0 (Nat.mul_pos hh1 hu1)
          have hR := hRough (2 * h * u) hM_ge2 hM_ev hM_le
          have hS0u : S0 (2 * h * u) ≤ S0_max := hS0_bd (2 * h * u) hM_ge2 hM_ev hM_le
          set A_s := ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
            (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)
          set B_d := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d),
            (μ d : ℝ) / (Nat.totient d : ℝ)
          set C_d := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d),
            -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)
          have hrew : ((A_s : ℂ) * (((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) * B_d + C_d : ℝ) : ℂ)) * F u) -
                (S0 (h * u) : ℂ) * F u =
              (((A_s * (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) * B_d + C_d) - S0 (2 * h * u) : ℝ) : ℂ)) * F u := by
            rw [hS0_eq]; push_cast; ring
          rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left (hF u) (abs_nonneg _)).trans ?_
          rw [mul_one]
          have hE1_pos : 0 < E1 z (2 * h * u) := E1_pos hM_ev
          have hAs_le : |A_s| ≤ Real.exp (2 * S_P1) := by
            calc |A_s| ≤ ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
                  |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)), (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                  Finset.sum_congr rfl fun s _ => by
                    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
              _ ≤ ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
              _ ≤ Real.exp (2 * S_P1) := sum_bonf_inv_totient_le_exp_two_h
          have hAs_err : |A_s - E1 z (2 * h * u)| ≤ E_bonf := bonf_inv_totient_approx_E1_h
          have hinvE1 : (E1 z (2 * h * u))⁻¹ ≤ Real.exp (3 * S_P1) := inv_E1_le_exp_three hM_ev
          have hsplit_r : A_s * (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) * B_d + C_d) - S0 (2 * h * u) =
              (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) * A_s * B_d) +
              (A_s * (C_d - S0 (2 * h * u) / E1 z (2 * h * u))) +
              ((A_s - E1 z (2 * h * u)) * (S0 (2 * h * u) / E1 z (2 * h * u))) := by
            field_simp [hE1_pos.ne']; ring
          rw [hsplit_r]
          have hlog_u_nn : 0 ≤ Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ Int.toNat ((u : ℤ) + b) by omega))
          have hlog_u_le : Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) ≤ L2 :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show Int.toNat ((u : ℤ) + b) ≤ 2 * x by omega))
          have ht1 : |Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) * A_s * B_d| ≤ L2 * Real.exp (2 * S_P1) * E_r := by
            rw [abs_mul, abs_mul, abs_of_nonneg hlog_u_nn]
            exact mul_le_mul (mul_le_mul hlog_u_le hAs_le (abs_nonneg _) hL2_nn) hR.1 (abs_nonneg _) (by positivity)
          have ht2 : |A_s * (C_d - S0 (2 * h * u) / E1 z (2 * h * u))| ≤ Real.exp (2 * S_P1) * (1 + S0_max) * E_r := by
            rw [abs_mul]
            have h1 : |C_d - S0 (2 * h * u) / E1 z (2 * h * u)| ≤ (1 + S0_max) * E_r :=
              hR.2.trans (mul_le_mul_of_nonneg_right (by linarith) hEr_nn)
            exact (mul_le_mul hAs_le h1 (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
          have ht3 : |(A_s - E1 z (2 * h * u)) * (S0 (2 * h * u) / E1 z (2 * h * u))| ≤
              S0_max * Real.exp (3 * S_P1) * E_bonf := by
            rw [abs_mul, abs_div, abs_of_nonneg (S0_nonneg _), abs_of_pos hE1_pos, div_eq_mul_inv]
            have hS0_div : S0 (2 * h * u) * (E1 z (2 * h * u))⁻¹ ≤ S0_max * Real.exp (3 * S_P1) :=
              mul_le_mul hS0u hinvE1 (inv_nonneg.mpr hE1_pos.le) hS0_nn
            exact (mul_le_mul hAs_err hS0_div (mul_nonneg (S0_nonneg _) (inv_nonneg.mpr hE1_pos.le)) (by dsimp only [E_bonf]; positivity)).trans_eq (mul_comm _ _)
          have htri := abs_add_le (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) * A_s * B_d +
            A_s * (C_d - S0 (2 * h * u) / E1 z (2 * h * u)))
            ((A_s - E1 z (2 * h * u)) * (S0 (2 * h * u) / E1 z (2 * h * u)))
          have htri2 := abs_add_le (Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) * A_s * B_d)
            (A_s * (C_d - S0 (2 * h * u) / E1 z (2 * h * u)))
          linarith
      _ = (U_fix.card : ℝ) * (L2 * Real.exp (2 * S_P1) * E_r +
            Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
            S0_max * Real.exp (3 * S_P1) * E_bonf) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (x : ℝ) * _ := by
          have hcard : U_fix.card ≤ x :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [shiftIoc, Nat.card_Ioc]; omega)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have htri : (∑ d ∈ D_set, (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ (Finset.Ioc (shiftNat b (d * (x / d))) (shiftNat b (d * (2 * x / d)))).filter
          (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (d * ∏ p ∈ s, p)),
          ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
      ∑ u ∈ U_fix, (S0 (h * u) : ℂ) * F u =
      ((∑ d ∈ D_set, (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ (Finset.Ioc (shiftNat b (d * (x / d))) (shiftNat b (d * (2 * x / d)))).filter
          (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (d * ∏ p ∈ s, p)),
          ((Real.log ((Int.toNat ((u : ℤ) + b) : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) - P_fix) +
      (P_fix - ∑ u ∈ U_fix, (S0 (h * u) : ℂ) * F u) := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add hshift hmain_err)

lemma principal_T2_eval_signed {b : ℤ} (hb : b ≠ 0) {z x U R₁ : ℕ} {E_r : ℝ}
    (hz : max 8 (Int.natAbs b) ≤ z) (hU : 16 ≤ U) (h2U2x : 2 * U * U + 2 * Int.natAbs b ≤ x)
    (hxhU : 6 * Int.natAbs b * U * x ≤ x * x * x)
    (hlog : 2 * Real.log ((3 * x : ℕ) : ℝ) ≤ (z : ℝ))
    (hRough1 : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ x * x * x →
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ E_r)
    (F : ℕ → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) :
    let h := Int.natAbs b
    let S1 := (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)
    let L := Real.log (x : ℝ)
    ‖∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRoughZ z d),
      ∑ r ∈ (Finset.Icc 1 U).filter (fun r => isRoughZ z r),
        (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ (Finset.Ioc (shiftNat b ((d * r) * (x / (d * r))))
                (shiftNat b ((d * r) * (2 * x / (d * r))))).filter
              (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime ((d * r) * ∏ p ∈ s, p)), F u‖ ≤
      6 * (U : ℝ) ^ 2 * L * Real.exp (2 * S_P1) +
      (x : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
        (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) := by
  intro h S1 S_P1 L
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  have hz8 : 8 ≤ z := le_trans (le_max_left 8 h) hz
  have hhz : h ≤ z := le_trans (le_max_right 8 h) hz
  have h2U2_le : 2 * U * U ≤ x := Nat.le_trans (Nat.le_add_right _ _) h2U2x
  have hUx : U ≤ x := by nlinarith only [hU, h2U2_le]
  have hU2x : U * U ≤ x := by nlinarith only [hU, h2U2_le]
  have hx16 : 16 ≤ x := by nlinarith only [hU, h2U2_le]
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hcast_x := shiftNat_cast_of_gt (b := b) (n := x) (by omega)
  have hcast_2x := shiftNat_cast_of_gt (b := b) (n := 2 * x) (by omega)
  set D_set := (Finset.Icc 1 U).filter (fun d => isRoughZ z d)
  set U_fix := (shiftIoc b x).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)))
  have hdr_rough : ∀ d ∈ D_set, ∀ r ∈ D_set, isRoughZ z (d * r) := by
    intro d hd r hr
    rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hdr⟩
    rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, hrr⟩
    refine ⟨Nat.mul_pos hd1 hr1, fun p hp => ?_⟩
    rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
    exact (Finset.mem_union.mp hp).elim (hdr p) (hrr p)
  have hdr_cop_s : ∀ d ∈ D_set, ∀ r ∈ D_set, ∀ s ∈ S1, (d * r).Coprime (∏ p ∈ s, p) := by
    intro d hd r hr s hs
    have hrough := hdr_rough d hd r hr
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    refine Nat.Coprime.prod_right fun p hp => ?_
    rcases mem_P1_two_mul_iff.mp (hsP hp) with ⟨_, hpz, hpr, _, _⟩
    refine (hpr.coprime_iff_not_dvd.mpr fun hpd => ?_).symm
    have hgt := hrough.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by have := hrough.1; omega⟩)
    omega
  let P_fix : ℂ := ∑ d ∈ D_set, ∑ r ∈ D_set,
      (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u
  have hshift :
      ‖(∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ (Finset.Ioc (shiftNat b ((d * r) * (x / (d * r))))
                (shiftNat b ((d * r) * (2 * x / (d * r))))).filter
              (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime ((d * r) * ∏ p ∈ s, p)), F u) - P_fix‖ ≤
      6 * (U : ℝ) ^ 2 * L * Real.exp (2 * S_P1) := by
    dsimp only [P_fix]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ D_set, ‖_‖
        ≤ ∑ _d ∈ D_set, (U : ℝ) * (6 * L * Real.exp (2 * S_P1)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ r ∈ D_set, ‖_‖
              ≤ ∑ _r ∈ D_set, 6 * L * Real.exp (2 * S_P1) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
                have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
                rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
                have hmuL : |(μ d : ℝ)| * |ArithmeticFunction.vonMangoldt r| ≤ L := by
                  have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
                  have h2 : |ArithmeticFunction.vonMangoldt r| ≤ L := by
                    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                    exact ArithmeticFunction.vonMangoldt_le_log.trans
                      (Real.log_le_log (Nat.cast_pos.mpr hrI.1) (by exact_mod_cast hrI.2.trans hUx))
                  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul L)
                set q := d * r
                have hq1 : 1 ≤ q := Nat.mul_pos hdI.1 hrI.1
                have hq_le_U2 : q ≤ U * U := Nat.mul_le_mul hdI.2 hrI.2
                have h2qx : 2 * q + 2 * h ≤ x := by
                  have h2q : 2 * q ≤ 2 * U * U := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hq_le_U2
                  exact (Nat.add_le_add_right h2q (2 * h)).trans h2U2x
                have hq_rough := hdr_rough d hd r hr
                have hratio := rough_div_totient_le_three hz8 hq1 (by omega : q ≤ 3 * x) hq_rough.2 hlog
                have hqx_le : q * (x / q) ≤ x := Nat.mul_div_le x q
                have hqx_ge : x < q * (x / q) + q := by
                  have := Nat.lt_div_mul_add (a := x) hq1; linarith
                have hq2x_le : q * (2 * x / q) ≤ 2 * x := Nat.mul_div_le (2 * x) q
                have hq2x_ge : 2 * x < q * (2 * x / q) + q := by
                  have := Nat.lt_div_mul_add (a := 2 * x) hq1; linarith
                have hcast_Aq := shiftNat_cast_of_gt (b := b) (n := q * (x / q)) (by omega)
                have hcast_Bq := shiftNat_cast_of_gt (b := b) (n := q * (2 * x / q)) (by omega)
                set Aq := shiftNat b (q * (x / q))
                set Bq := shiftNat b (q * (2 * x / q))
                have hAq_le : Aq ≤ shiftNat b x := by omega
                have hAq_gap : shiftNat b x - Aq ≤ q := by omega
                have hBq_le : Bq ≤ shiftNat b (2 * x) := by omega
                have hBq_gap : shiftNat b (2 * x) - Bq ≤ q := by omega
                have hBq_ge : shiftNat b x ≤ Bq := by omega
                have hinner_s : ‖(∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                      ∑ u ∈ (Finset.Ioc Aq Bq).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * ∏ p ∈ s, p)), F u) -
                    ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                      ∑ u ∈ U_fix.filter (fun u => u.Coprime (q * ∏ p ∈ s, p)), F u‖ ≤ 6 * Real.exp (2 * S_P1) := by
                  rw [← Finset.sum_sub_distrib]
                  refine (norm_sum_le _ _).trans ?_
                  calc ∑ s ∈ S1, ‖_‖
                      ≤ ∑ s ∈ S1, 6 * ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) := by
                        refine Finset.sum_le_sum fun s hs => ?_
                        rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
                        set t := ∏ p ∈ s, p
                        have hphi_eq : ((q * t).totient : ℝ) = (q.totient : ℝ) * (t.totient : ℝ) := by
                          exact_mod_cast Nat.totient_mul (hdr_cop_s d hd r hr s hs)
                        let P_u : ℕ → Prop := fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * t)
                        have hUfix_eq : U_fix.filter (fun u => u.Coprime (q * t)) =
                            (Finset.Ioc (shiftNat b x) (shiftNat b (2 * x))).filter P_u := by
                          ext u; simp only [U_fix, shiftIoc, P_u, Finset.mem_filter, and_assoc]
                        rw [hUfix_eq]
                        let g : ℕ → ℂ := fun u => if P_u u then F u else 0
                        have hsub_eq : (∑ u ∈ (Finset.Ioc Aq Bq).filter P_u, F u) -
                            (∑ u ∈ (Finset.Ioc (shiftNat b x) (shiftNat b (2 * x))).filter P_u, F u) =
                            (∑ u ∈ Finset.Ioc Aq (shiftNat b x), g u) - (∑ u ∈ Finset.Ioc Bq (shiftNat b (2 * x)), g u) := by
                          rw [Finset.sum_filter, Finset.sum_filter]
                          exact sum_Ioc_sub_Ioc_eq hAq_le hBq_ge hBq_le g
                        have hdiff_bd : ‖(∑ u ∈ Finset.Ioc Aq (shiftNat b x), g u) -
                            (∑ u ∈ Finset.Ioc Bq (shiftNat b (2 * x)), g u)‖ ≤ 2 * (q : ℝ) := by
                          have hg1 : ∀ u, ‖g u‖ ≤ 1 := fun u => by dsimp only [g]; split_ifs; exact hF u; simp
                          have hA : ‖∑ u ∈ Finset.Ioc Aq (shiftNat b x), g u‖ ≤ (q : ℝ) := by
                            calc _ ≤ ∑ u ∈ Finset.Ioc Aq (shiftNat b x), ‖g u‖ := norm_sum_le _ _
                              _ ≤ ∑ _u ∈ Finset.Ioc Aq (shiftNat b x), (1 : ℝ) := Finset.sum_le_sum fun u _ => hg1 u
                              _ = ((Finset.Ioc Aq (shiftNat b x)).card : ℝ) := by simp
                              _ ≤ (q : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast hAq_gap
                          have hB : ‖∑ u ∈ Finset.Ioc Bq (shiftNat b (2 * x)), g u‖ ≤ (q : ℝ) := by
                            calc _ ≤ ∑ u ∈ Finset.Ioc Bq (shiftNat b (2 * x)), ‖g u‖ := norm_sum_le _ _
                              _ ≤ ∑ _u ∈ Finset.Ioc Bq (shiftNat b (2 * x)), (1 : ℝ) := Finset.sum_le_sum fun u _ => hg1 u
                              _ = ((Finset.Ioc Bq (shiftNat b (2 * x))).card : ℝ) := by simp
                              _ ≤ (q : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast hBq_gap
                          exact (norm_sub_le _ _).trans (by linarith)
                        rw [hsub_eq, hphi_eq]
                        calc (1 / ((q.totient : ℝ) * (t.totient : ℝ))) * ‖_‖
                            ≤ (1 / ((q.totient : ℝ) * (t.totient : ℝ))) * (2 * (q : ℝ)) :=
                              mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
                          _ = (2 * ((q : ℝ) / (q.totient : ℝ))) * ((1 : ℝ) / (t.totient : ℝ)) := by ring
                          _ ≤ 6 * ((1 : ℝ) / (t.totient : ℝ)) :=
                              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                    _ = 6 * ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
                    _ ≤ 6 * Real.exp (2 * S_P1) := mul_le_mul_of_nonneg_left sum_bonf_inv_totient_le_exp_two_h (by norm_num)
                calc _ ≤ L * (6 * Real.exp (2 * S_P1)) := mul_le_mul hmuL hinner_s (norm_nonneg _) hL_nn
                  _ = 6 * L * Real.exp (2 * S_P1) := by ring
            _ = (D_set.card : ℝ) * (6 * L * Real.exp (2 * S_P1)) := by simp
            _ ≤ (U : ℝ) * (6 * L * Real.exp (2 * S_P1)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
                  (by positivity)
      _ = (D_set.card : ℝ) * ((U : ℝ) * (6 * L * Real.exp (2 * S_P1))) := by simp
      _ ≤ (U : ℝ) * ((U : ℝ) * (6 * L * Real.exp (2 * S_P1))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
            (by positivity)
      _ = 6 * (U : ℝ) ^ 2 * L * Real.exp (2 * S_P1) := by ring
  have hPfix_swap : P_fix = ∑ u ∈ U_fix,
      ((∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
          (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ) *
      ((∑ r ∈ D_set.filter (fun r => u.Coprime r),
          ArithmeticFunction.vonMangoldt r *
            ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d),
              (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ) : ℝ) : ℂ) * F u := by
    dsimp only [P_fix]
    have h1 : ∀ d ∈ D_set, ∀ r ∈ D_set,
        (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u =
        ∑ u ∈ U_fix, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
      intro d hd r hr
      rw [Finset.mul_sum]
      have hs_rew : ∀ s ∈ S1,
          (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            (((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u) =
          ∑ u ∈ U_fix, if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
        intro s hs
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := U_fix)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hphi : (((d * r) * ∏ p ∈ s, p).totient : ℂ) =
            ((d * r).totient : ℂ) * (((∏ p ∈ s, p).totient : ℕ) : ℂ) := by
          exact_mod_cast Nat.totient_mul (hdr_cop_s d hd r hr s hs)
        have hiff : u.Coprime ((d * r) * ∏ p ∈ s, p) ↔ u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) := by
          simp only [Nat.coprime_mul_iff_right, and_assoc]
        simp only [hiff]
        split_ifs
        · rw [hphi]; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hs_rew, Finset.sum_comm]
    have h2 : ∑ d ∈ D_set, ∑ r ∈ D_set,
          (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u =
        ∑ d ∈ D_set, ∑ u ∈ U_fix, ∑ r ∈ D_set, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_congr rfl (fun r hr => h1 d hd r hr), Finset.sum_comm]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hD_filt : (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d) =
        D_set.filter (fun d => u.Coprime d) := by
      ext d
      simp only [D_set, Finset.mem_filter, Nat.coprime_mul_iff_right]
      constructor
      · rintro ⟨hdI, ⟨⟨_, _⟩, hdu⟩, hdr⟩; exact ⟨⟨hdI, hdr⟩, hdu.symm⟩
      · rintro ⟨⟨hdI, hdr⟩, hud⟩
        exact ⟨hdI, ⟨⟨(coprime_two_iff_odd d).mpr (odd_of_isRoughZ (by omega) hdr),
          coprime_of_isRoughZ hh1 hhz hdr⟩, hud.symm⟩, hdr⟩
    rw [hD_filt, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_filter (s := S1), Finset.sum_filter (s := D_set)]
    have hr_swap : (∑ d ∈ D_set, ∑ r ∈ D_set, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0) =
        ∑ s ∈ S1, ∑ r ∈ D_set, ∑ d ∈ D_set,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
      rw [Finset.sum_comm]
      have hmid : ∀ r ∈ D_set, (∑ d ∈ D_set, ∑ s ∈ S1,
            if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
            else 0) =
          ∑ s ∈ S1, ∑ d ∈ D_set,
            if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
            else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hmid, Finset.sum_comm]
    rw [hr_swap]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hvs : u.Coprime (∏ p ∈ s, p)
    · rw [ite_eq_left hvs, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hvr : u.Coprime r
      · rw [ite_eq_left hvr, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_filter (s := D_set),
          Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by
          by_cases hvd : u.Coprime d
          · rw [ite_eq_left ⟨hvd, hvr, hvs⟩, ite_eq_left hvd]; push_cast; ring
          · rw [ite_eq_right (fun h => hvd h.1), ite_eq_right hvd]; ring
      · rw [ite_eq_right hvr, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun d _ => by simp only [hvr, false_and, and_false, ite_false]
    · rw [ite_eq_right hvs]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun d _ => by simp [hvs]
  have hPfix_bd : ‖P_fix‖ ≤
      (x : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
        (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) := by
    rw [hPfix_swap]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ U_fix, ‖_‖
        ≤ ∑ _u ∈ U_fix, Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
          have hu1 : 1 ≤ u := by omega
          have hu_le3x : u ≤ 3 * x := by omega
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left (hF u) (by positivity)).trans ?_
          rw [mul_one]
          have hEapp : |∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
              (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| ≤ Real.exp (2 * S_P1) := by
            calc _ ≤ ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
                    |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
                    (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                  Finset.sum_congr rfl fun s _ => by
                    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
              _ ≤ ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
              _ ≤ Real.exp (2 * S_P1) := sum_bonf_inv_totient_le_exp_two_h
          have hr_sum : |∑ r ∈ D_set.filter (fun r => u.Coprime r),
              ArithmeticFunction.vonMangoldt r *
                ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d),
                  (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ)| ≤
              (3 * L * (1 + Real.log (U : ℝ))) * (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) := by
            have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
            have hEr_nn : 0 ≤ E_r := by
              have h0 := hRough1 2 le_rfl (even_two_mul 1) (by nlinarith only [hx16])
              exact (abs_nonneg _).trans h0
            calc _ ≤ ∑ r ∈ D_set.filter (fun r => u.Coprime r),
                    |ArithmeticFunction.vonMangoldt r *
                      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime (2 * h * u) ∧ isRoughZ z d),
                        (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ r ∈ D_set.filter (fun r => u.Coprime r),
                    (L * (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))) * ((1 : ℝ) / (r.totient : ℝ)) := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hrD := (Finset.mem_filter.mp hr).1
                  rcases Finset.mem_filter.mp hrD with ⟨hrI, hr_rough⟩
                  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                  by_cases hLr0 : ArithmeticFunction.vonMangoldt r = 0
                  · rw [hLr0, zero_mul]; positivity
                  · have hpp : IsPrimePow r := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLr0
                    have hLr_le : ArithmeticFunction.vonMangoldt r ≤ L :=
                      ArithmeticFunction.vonMangoldt_le_log.trans
                        (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hrI).1)
                          (by exact_mod_cast ((Finset.mem_Icc.mp hrI).2.trans hUx)))
                    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
                    have hrU : r ≤ U := (Finset.mem_Icc.mp hrI).2
                    have hM_ge2 : 2 ≤ 2 * h * u * r := by
                      have h2h : 2 ≤ 2 * h := by omega
                      have hur : 1 ≤ u * r := Nat.mul_pos hu1 hr1
                      nlinarith only [h2h, hur]
                    have hM_ev : Even (2 * h * u * r) := by
                      rw [show 2 * h * u * r = 2 * (h * u * r) by ring]; exact even_two_mul _
                    have hM_le : 2 * h * u * r ≤ x * x * x := by
                      have h1 : 2 * h * u * r ≤ 2 * h * (3 * x) * U := by
                        have hu3 := Nat.mul_le_mul_left (2 * h) hu_le3x
                        exact Nat.mul_le_mul hu3 hrU
                      have h2 : 2 * h * (3 * x) * U = 6 * h * U * x := by ring
                      exact (h1.trans_eq h2).trans hxhU
                    have hOff := hRough1 (2 * h * u * r) hM_ge2 hM_ev hM_le
                    have hd_bd := rough_moebius_div_totient_mul_primePow_le hz8 (by omega)
                      (by omega : U ≤ 3 * x) hlog hpp hr_rough hOff
                    calc ArithmeticFunction.vonMangoldt r * |∑ d ∈ _, _|
                        ≤ L * ((1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))) :=
                          mul_le_mul hLr_le hd_bd (abs_nonneg _) hL_nn
                      _ = _ := by ring
              _ = (L * (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))) *
                    ∑ r ∈ D_set.filter (fun r => u.Coprime r), (1 : ℝ) / (r.totient : ℝ) := (Finset.mul_sum _ _ _).symm
              _ ≤ (L * (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))) * (3 * (1 + Real.log (U : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
                    (sum_rough_inv_totient_le hz8 (by omega) (by omega : U ≤ 3 * x) hlog)
              _ = _ := by ring
          exact (mul_le_mul hEapp hr_sum (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
      _ = (U_fix.card : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (x : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) := by
          have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
          have hEr_nn : 0 ≤ E_r := (abs_nonneg _).trans (hRough1 2 le_rfl (even_two_mul 1) (by nlinarith only [hx16]))
          have hcard : U_fix.card ≤ x :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [shiftIoc, Nat.card_Ioc]; omega)
          have h1 := mul_le_mul_of_nonneg_right (show (U_fix.card : ℝ) ≤ (x : ℝ) by exact_mod_cast hcard)
            (show 0 ≤ Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
              (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) by positivity)
          linarith only [h1, show (x : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))) =
            (x : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (E_r + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) by ring]
  have htri : (∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (shiftNat b ((d * r) * (x / (d * r))))
              (shiftNat b ((d * r) * (2 * x / (d * r))))).filter
            (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime ((d * r) * ∏ p ∈ s, p)), F u) =
      ((∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (shiftNat b ((d * r) * (x / (d * r))))
              (shiftNat b ((d * r) * (2 * x / (d * r))))).filter
            (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime ((d * r) * ∏ p ∈ s, p)), F u) - P_fix) + P_fix := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add hshift hPfix_bd)

end

end KcOmegaWindowPoisson
