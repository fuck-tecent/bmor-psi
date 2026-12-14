import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropCertU6Safe
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound1
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound2a
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound2c

/-!
# Region 6 Dropped-Mass Bound (`droppedD6_le`) and Eventual Grand Total

Proves:
1. `droppedD6_le`: upper bound on `droppedD6 (maynardDecimalCutoffs X hX)` matching
   `DropCert.totalU6Safe` with 3- and 4-variable symmetry factors.
2. `eventually_harmanDroppedModelSum_le`: combining `droppedD1_le`..`droppedD9_le` with
   `DropCert.cert_grand_total_safe` and `eventually_dropEnv` yields
   `harmanDroppedModelSum (maynardDecimalCutoffs X hX) ≤ (999 / 1000) * X / log X`
   for all sufficiently large `X`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section Region6Helpers

lemma u6Pt_lt_succ {i : ℕ} (hi : i < 104) :
    DropCert.u6Pt i < DropCert.u6Pt (i + 1) := by
  unfold DropCert.u6Pt DropCert.u6M1 DropCert.u6M2 DropCert.u6M DropCert.u6Mid
    DropCert.GAP DropCert.TH1
  split_ifs <;> omega

lemma u6Pt_ge_GAP (i : ℕ) : DropCert.GAP ≤ DropCert.u6Pt i := by
  rw [← u6Pt_zero]; exact u6Pt_mono (Nat.zero_le i)

lemma u6Pt_le_TH1_sub_GAP {i : ℕ} (hi : i ≤ 104) :
    DropCert.u6Pt i ≤ DropCert.TH1 - DropCert.GAP := by
  rw [← u6Pt_end]; exact u6Pt_mono hi

lemma inT2Box_elim {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    {u0 u1 m : ℕ} (_hu1 : u1 ≤ DropCert.C)
    (hbox : DropCert.inT2Box u0 u1 = true)
    (hlo : (X : ℝ) ^ ((u0 : ℝ) / (DropCert.C : ℝ)) < (m : ℝ))
    (hhi : (m : ℝ) ≤ (X : ℝ) ^ ((u1 : ℝ) / (DropCert.C : ℝ))) :
    inTypeII (maynardDecimalCutoffs X hX) m := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  unfold DropCert.inT2Box at hbox
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbox
  unfold inTypeII
  rcases hbox with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [maynardDecimalCutoffs_z2, maynardDecimalCutoffs_z3]
    constructor
    · have hr1 : (natPowX X DropCert.TH1 : ℝ) ≤ (X : ℝ) ^ ((DropCert.TH1 : ℝ) / (DropCert.C : ℝ)) :=
        natPowX_le_rpow X DropCert.TH1
      have hr2 : (X : ℝ) ^ ((DropCert.TH1 : ℝ) / (DropCert.C : ℝ)) ≤
          (X : ℝ) ^ ((u0 : ℝ) / (DropCert.C : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1)
          (div_le_div_of_nonneg_right (by exact_mod_cast h1.le) hC_pos.le)
      have hlt : (natPowX X DropCert.TH1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans hr1 hr2) hlo
      exact le_of_lt (Nat.cast_lt.mp hlt)
    · have hm_le : m ≤ natPowX X u1 := by
        unfold natPowX; exact Nat.le_floor hhi
      exact lt_of_le_of_lt hm_le (env.hmono u1 DropCert.TH2 h2 (by unfold DropCert.TH2 DropCert.C; omega))
  · right
    rw [maynardDecimalCutoffs_z5, maynardDecimalCutoffs_z6]
    constructor
    · have hr1 : (natPowX X DropCert.Z5 : ℝ) ≤ (X : ℝ) ^ ((DropCert.Z5 : ℝ) / (DropCert.C : ℝ)) :=
        natPowX_le_rpow X DropCert.Z5
      have hr2 : (X : ℝ) ^ ((DropCert.Z5 : ℝ) / (DropCert.C : ℝ)) ≤
          (X : ℝ) ^ ((u0 : ℝ) / (DropCert.C : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1)
          (div_le_div_of_nonneg_right (by exact_mod_cast h1.le) hC_pos.le)
      have hlt : (natPowX X DropCert.Z5 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans hr1 hr2) hlo
      exact le_of_lt (Nat.cast_lt.mp hlt)
    · have hm_le : m ≤ natPowX X u1 := by
        unfold natPowX; exact Nat.le_floor hhi
      exact lt_of_le_of_lt hm_le (env.hmono u1 DropCert.Z6 h2 (by unfold DropCert.Z6 DropCert.C; omega))

/-- 3-variable symmetry bound on `∑_{r < q < p} 1 / (p * q * r)` over `u6Pt` intervals. -/
private lemma sum_inv_triple_sym1 {X : ℕ} {η : ℝ} (env : DropEnv X η)
    {ia ib ic : ℕ} (hic : ic ≤ ib) (hib : ib ≤ ia) (hia : ia < 104) :
    let a0 := DropCert.u6Pt ia
    let a1 := DropCert.u6Pt (ia + 1)
    let b0 := DropCert.u6Pt ib
    let b1 := DropCert.u6Pt (ib + 1)
    let c0 := DropCert.u6Pt ic
    let c1 := DropCert.u6Pt (ic + 1)
    let Ia := primeIoc (natPowX X a0) (natPowX X a1)
    let Ib := primeIoc (natPowX X b0) (natPowX X b1)
    let Ic := primeIoc (natPowX X c0) (natPowX X c1)
    let labc := DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
      (DropCert.logUbN c0 c1)
    let sym1 := if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1
    ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q),
        (1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ)) ≤
      (1 + η) ^ 3 * (((labc : ℝ) / (DropCert.V : ℝ)) / (sym1 : ℝ)) := by
  intro a0 a1 b0 b1 c0 c1 Ia Ib Ic labc sym1
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hη : 0 < η := env.hη
  have hinv_a := env.hprime_inv a0 a1 (u6Pt_ge_GAP ia) (u6Pt_lt_succ hia)
    (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  have hinv_b := env.hprime_inv b0 b1 (u6Pt_ge_GAP ib) (u6Pt_lt_succ (by omega))
    (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  have hinv_c := env.hprime_inv c0 c1 (u6Pt_ge_GAP ic) (u6Pt_lt_succ (by omega))
    (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  have hprod_le :
      ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
      ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
      ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) ≤
      (labc : ℝ) / (DropCert.V : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (mulV_ge _ _) (by positivity)) (mulV_ge _ _)
  have hfn : ∀ p q r : ℕ, (1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ)) =
      ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) := fun p q r => by ring
  simp_rw [hfn]
  have hf_nn : ∀ t : ℕ, 0 ≤ (1 : ℝ) / (t : ℝ) := fun t => by positivity
  by_cases hab : ia = ib
  · by_cases hbc : ib = ic
    · subst hab; subst hbc
      have hsym : sym1 = 6 := by dsimp [sym1]; simp
      rw [hsym]
      have h6 := six_mul_sum_strict3_le (S := Ia) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have hcube : (∑ t ∈ Ia, (1 : ℝ) / (t : ℝ)) ^ 3 ≤
          ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _) hinv_a 3
      have hrew : ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 3 =
          (1 + η) ^ 3 * (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) := by ring
      have hle : (∑ t ∈ Ia, (1 : ℝ) / (t : ℝ)) ^ 3 ≤ (1 + η) ^ 3 * ((labc : ℝ) / (DropCert.V : ℝ)) :=
        le_trans hcube (by rw [hrew]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity))
      change ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ia.filter (· < q),
          ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) ≤ _
      have h6' : 6 * ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ia.filter (· < q),
          ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) ≤
          (1 + η) ^ 3 * ((labc : ℝ) / (DropCert.V : ℝ)) := le_trans h6 hle
      push_cast; linarith
    · subst hab
      have hsym : sym1 = 2 := by dsimp [sym1]; simp [hbc]
      rw [hsym]
      have hstep : ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ic.filter (· < q),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) ≤
          (∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) *
            (∑ r ∈ Ic, (1 : ℝ) / (r : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hf_nn _)
          (by positivity)
      have h2 := two_mul_sum_strict2_le (S := Ia) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have hsq : (∑ t ∈ Ia, (1 : ℝ) / (t : ℝ)) ^ 2 ≤
          ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _) hinv_a 2
      have hmul : (∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) *
            (∑ r ∈ Ic, (1 : ℝ) / (r : ℝ)) ≤
          (((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 2 / 2) *
            ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) :=
        mul_le_mul (by linarith) hinv_c (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity)
      have hrew : (((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 2 / 2) *
            ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) =
          (1 + η) ^ 3 * ((((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) / 2) := by ring
      have hprod_le' : ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) ≤ (labc : ℝ) / (DropCert.V : ℝ) := by
        simpa [b0, b1] using hprod_le
      have hfin : ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ic.filter (· < q),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) ≤
          (1 + η) ^ 3 * (((labc : ℝ) / (DropCert.V : ℝ)) / 2) :=
        le_trans (le_trans hstep hmul) (by
          rw [hrew]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hprod_le' (by norm_num)) (by positivity))
      simpa [Ib, b0, b1] using hfin
  · by_cases hbc : ib = ic
    · subst hbc
      have hsym : sym1 = 2 := by dsimp [sym1]; simp [hab]
      rw [hsym]
      have hstep : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) ≤
          (∑ p ∈ Ia, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ Ib, ∑ r ∈ Ib.filter (· < q), ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        have hrew_in : ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q),
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) =
            ((1 : ℝ) / (p : ℝ)) * ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q),
              ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hrew_in]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (hf_nn p)
      have h2 := two_mul_sum_strict2_le (S := Ib) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have hsq : (∑ t ∈ Ib, (1 : ℝ) / (t : ℝ)) ^ 2 ≤
          ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _) hinv_b 2
      have hmul : (∑ p ∈ Ia, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ Ib, ∑ r ∈ Ib.filter (· < q), ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ))) ≤
          ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) *
            (((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) ^ 2 / 2) :=
        mul_le_mul hinv_a (by linarith)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrew : ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) *
            (((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) ^ 2 / 2) =
          (1 + η) ^ 3 * ((((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) / 2) := by ring
      have hprod_le' : ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) ≤ (labc : ℝ) / (DropCert.V : ℝ) := by
        simpa [c0, c1] using hprod_le
      have hfin : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) ≤
          (1 + η) ^ 3 * (((labc : ℝ) / (DropCert.V : ℝ)) / 2) :=
        le_trans (le_trans hstep hmul) (by
          rw [hrew]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hprod_le' (by norm_num)) (by positivity))
      simpa [Ic, c0, c1] using hfin
    · have hsym : sym1 = 1 := by dsimp [sym1]; simp [hab, hbc]
      rw [hsym, div_one]
      have hstep : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) ≤
          (∑ p ∈ Ia, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Ib, (1 : ℝ) / (q : ℝ)) *
            (∑ r ∈ Ic, (1 : ℝ) / (r : ℝ)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        have hrew_p : ((1 : ℝ) / (p : ℝ) * ∑ q ∈ Ib, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ Ic, (1 : ℝ) / (r : ℝ)) =
            ∑ q ∈ Ib, ((1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ))) * (∑ r ∈ Ic, (1 : ℝ) / (r : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hrew_p]
        refine le_trans (Finset.sum_le_sum fun q _ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hf_nn _))
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hf_nn _)
          (by positivity)
      have hmul := mul_le_mul
        (mul_le_mul hinv_a hinv_b (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity))
        hinv_c (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity)
      have hrew : ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) *
            ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) *
            ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) =
          (1 + η) ^ 3 * (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) := by ring
      exact le_trans (le_trans hstep hmul)
        (by rw [hrew]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity))

/-- 4-variable symmetry bound when `c0 ≤ p0 < c1` and `s ∈ (p0, c1]` (`p1 = c1`). -/
private lemma sum_inv_quad_sym2 {X : ℕ} (hX1 : 1 ≤ X) {η : ℝ} (env : DropEnv X η)
    {ia ib ic p0 : ℕ} (hic : ic ≤ ib) (hib : ib ≤ ia) (hia : ia < 104)
    (hp0_ge : DropCert.u6Pt ic ≤ p0) (hp0_lt : p0 < DropCert.u6Pt (ic + 1)) :
    let a0 := DropCert.u6Pt ia
    let a1 := DropCert.u6Pt (ia + 1)
    let b0 := DropCert.u6Pt ib
    let b1 := DropCert.u6Pt (ib + 1)
    let c0 := DropCert.u6Pt ic
    let c1 := DropCert.u6Pt (ic + 1)
    let Ia := primeIoc (natPowX X a0) (natPowX X a1)
    let Ib := primeIoc (natPowX X b0) (natPowX X b1)
    let Ic := primeIoc (natPowX X c0) (natPowX X c1)
    let Is := primeIoc (natPowX X p0) (natPowX X c1)
    let labc := DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
      (DropCert.logUbN c0 c1)
    let sym2 := if ia = ib ∧ ib = ic then 24 else if ib = ic then 6 else if ia = ib then 4 else 2
    ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
        (1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ)) ≤
      (1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
        ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / (sym2 : ℝ)) := by
  intro a0 a1 b0 b1 c0 c1 Ia Ib Ic Is labc sym2
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hη : 0 < η := env.hη
  have hinv_a := env.hprime_inv a0 a1 (u6Pt_ge_GAP ia) (u6Pt_lt_succ hia)
    (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  have hinv_b := env.hprime_inv b0 b1 (u6Pt_ge_GAP ib) (u6Pt_lt_succ (by omega))
    (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  have hinv_c := env.hprime_inv c0 c1 (u6Pt_ge_GAP ic) (u6Pt_lt_succ (by omega))
    (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  have hinv_s := env.hprime_inv p0 c1 (le_trans (u6Pt_ge_GAP ic) hp0_ge) hp0_lt
    (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  have hIs_sub : Is ⊆ Ic := by
    intro t ht
    rcases mem_primeIoc.mp ht with ⟨h1, h2, h3⟩
    exact mem_primeIoc.mpr ⟨lt_of_le_of_lt (natPowX_mono hX1 hp0_ge) h1, h2, h3⟩
  have hf_nn : ∀ t : ℕ, 0 ≤ (1 : ℝ) / (t : ℝ) := fun t => by positivity
  have hIs_le_Ic : ∑ t ∈ Is, (1 : ℝ) / (t : ℝ) ≤ ∑ t ∈ Ic, (1 : ℝ) / (t : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs_sub fun _ _ _ => hf_nn _
  have hprod_le :
      ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
      ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
      ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) ≤
      (labc : ℝ) / (DropCert.V : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (mulV_ge _ _) (by positivity)) (mulV_ge _ _)
  have hfn : ∀ p q r s : ℕ, (1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ)) =
      ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) :=
    fun p q r s => by ring
  simp_rw [hfn]
  -- Helper: if `t ∈ Ic` and `s ∈ Is` with `s < t`, then `t ∈ Is`
  have hmem_Is : ∀ {t s : ℕ}, t ∈ Ic → s ∈ Is → s < t → t ∈ Is := by
    intro t s ht hs hst
    rcases mem_primeIoc.mp ht with ⟨_, h2, h3⟩
    rcases mem_primeIoc.mp hs with ⟨h1, _, _⟩
    exact mem_primeIoc.mpr ⟨lt_trans h1 hst, h2, h3⟩
  by_cases hab : ia = ib
  · by_cases hbc : ib = ic
    · subst hab; subst hbc
      have hsym : sym2 = 24 := by dsimp [sym2]; simp
      rw [hsym]
      -- Every `(p, q, r, s)` with `s < r < q < p` and `s ∈ Is`, `p, q, r ∈ Ia = Ic` has `p, q, r ∈ Is`
      have hred : ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ia.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          ∑ p ∈ Is, ∑ q ∈ Is.filter (· < p), ∑ r ∈ Is.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
        have hstep1 : ∀ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ia.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
            if p ∈ Is then ∑ q ∈ Is.filter (· < p), ∑ r ∈ Is.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))
            else 0 := by
          intro p hp
          by_cases hpS : p ∈ Is
          · rw [if_pos hpS]
            have hq_eq : ∀ q ∈ Ia.filter (· < p),
                ∑ r ∈ Ia.filter (· < q), ∑ s ∈ Is.filter (· < r),
                  ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
                if q ∈ Is then ∑ r ∈ Is.filter (· < q), ∑ s ∈ Is.filter (· < r),
                  ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))
                else 0 := by
              intro q hq
              by_cases hqS : q ∈ Is
              · rw [if_pos hqS]
                have hr_eq : ∀ r ∈ Ia.filter (· < q),
                    ∑ s ∈ Is.filter (· < r),
                      ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
                    if r ∈ Is then ∑ s ∈ Is.filter (· < r),
                      ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))
                    else 0 := by
                  intro r hr
                  by_cases hrS : r ∈ Is
                  · rw [if_pos hrS]
                  · rw [if_neg hrS]
                    refine Finset.sum_eq_zero fun s hs => ?_
                    exact absurd (hmem_Is (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1
                      (Finset.mem_filter.mp hs).2) hrS
                rw [Finset.sum_congr rfl hr_eq, ← Finset.sum_filter]
                congr 1; ext r; simp only [Finset.mem_filter]
                exact ⟨fun ⟨⟨_, hlt⟩, hS⟩ => ⟨hS, hlt⟩, fun ⟨hS, hlt⟩ => ⟨⟨hIs_sub hS, hlt⟩, hS⟩⟩
              · rw [if_neg hqS]
                refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
                exact absurd (hmem_Is (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hs).1
                  (lt_trans (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hr).2)) hqS
            rw [Finset.sum_congr rfl hq_eq, ← Finset.sum_filter]
            congr 1; ext q; simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨_, hlt⟩, hS⟩ => ⟨hS, hlt⟩, fun ⟨hS, hlt⟩ => ⟨⟨hIs_sub hS, hlt⟩, hS⟩⟩
          · rw [if_neg hpS]
            refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr =>
              Finset.sum_eq_zero fun s hs => ?_
            exact absurd (hmem_Is hp (Finset.mem_filter.mp hs).1
              (lt_trans (Finset.mem_filter.mp hs).2
                (lt_trans (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hq).2))) hpS
        rw [Finset.sum_congr rfl hstep1, ← Finset.sum_filter]
        have hfilt : Ia.filter (· ∈ Is) = Is := by
          ext p; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hIs_sub h, h⟩⟩
        rw [hfilt]
      have h24 := twentyfour_mul_sum_strict4_le (S := Is) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have hpow : (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 4 ≤
          (∑ t ∈ Ic, (1 : ℝ) / (t : ℝ)) ^ 3 * (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) := by
        rw [show (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 4 =
            (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 3 * (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _) hIs_le_Ic 3)
          (Finset.sum_nonneg fun _ _ => hf_nn _)
      have hbd : (∑ t ∈ Ic, (1 : ℝ) / (t : ℝ)) ^ 3 * (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ≤
          ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 3 *
            ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _) hinv_c 3)
          hinv_s (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity)
      have hrew : ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 3 *
            ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) =
          (1 + η) ^ 4 * ((((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) := by ring
      have hle : (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 4 ≤
          (1 + η) ^ 4 * (((labc : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) :=
        le_trans (le_trans hpow hbd) (by
          rw [hrew]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprod_le (by positivity)) (by positivity))
      change ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ia.filter (· < q), ∑ s ∈ Is.filter (· < r), _ ≤ _
      push_cast; linarith
    · subst hab
      have hsym : sym2 = 4 := by dsimp [sym2]; simp [hbc]
      rw [hsym]
      have hstep_rs : ∀ q : ℕ, ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          ∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
        intro q
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
        have hrew : ∀ r ∈ Ic, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
            if r ∈ Is then ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) else 0 := by
          intro r hr
          by_cases hrS : r ∈ Is
          · rw [if_pos hrS]
          · rw [if_neg hrS]
            refine Finset.sum_eq_zero fun s hs => ?_
            exact absurd (hmem_Is hr (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2) hrS
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
        have hfilt : Ic.filter (· ∈ Is) = Is := by
          ext r; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hIs_sub h, h⟩⟩
        rw [hfilt]
      have hstep : ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          (∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) *
            (∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q _ => ?_
        have hin : ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
            (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) *
              ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        rw [hin]
        exact mul_le_mul_of_nonneg_left (hstep_rs q) (by positivity)
      have h2a := two_mul_sum_strict2_le (S := Ia) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have h2s := two_mul_sum_strict2_le (S := Is) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have hsq_a : (∑ t ∈ Ia, (1 : ℝ) / (t : ℝ)) ^ 2 ≤
          ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _) hinv_a 2
      have hsq_s : (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 2 ≤
          ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
            ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) := by
        rw [sq]
        exact mul_le_mul (le_trans hIs_le_Ic hinv_c) hinv_s (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity)
      have hmul := mul_le_mul (by linarith : ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) ≤
            ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 2 / 2)
        (by linarith : ∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
            ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
              ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 2)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrew : (((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) ^ 2 / 2) *
            (((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
              ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 2) =
          (1 + η) ^ 4 * (((((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 4) := by ring
      have hprod_le' : ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ)) ≤ (labc : ℝ) / (DropCert.V : ℝ) := by
        simpa [b0, b1] using hprod_le
      have hfin : ∑ p ∈ Ia, ∑ q ∈ Ia.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          (1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 4) :=
        le_trans (le_trans hstep hmul) (by
          rw [hrew]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le' (by positivity)) (by norm_num))
            (by positivity))
      simpa [Ib, b0, b1] using hfin
  · by_cases hbc : ib = ic
    · subst hbc
      have hsym : sym2 = 6 := by dsimp [sym2]; simp [hab]
      rw [hsym]
      have hstep_qrs : ∀ p : ℕ, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          ∑ q ∈ Is, ∑ r ∈ Is.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
        intro p
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
        have hq_eq : ∀ q ∈ Ib, ∑ r ∈ Ib.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
            if q ∈ Is then ∑ r ∈ Is.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) else 0 := by
          intro q hq
          by_cases hqS : q ∈ Is
          · rw [if_pos hqS]
            have hr_eq : ∀ r ∈ Ib.filter (· < q),
                ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
                if r ∈ Is then ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) else 0 := by
              intro r hr
              by_cases hrS : r ∈ Is
              · rw [if_pos hrS]
              · rw [if_neg hrS]
                refine Finset.sum_eq_zero fun s hs => ?_
                exact absurd (hmem_Is (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1
                  (Finset.mem_filter.mp hs).2) hrS
            rw [Finset.sum_congr rfl hr_eq, ← Finset.sum_filter]
            congr 1; ext r; simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨_, hlt⟩, hS⟩ => ⟨hS, hlt⟩, fun ⟨hS, hlt⟩ => ⟨⟨hIs_sub hS, hlt⟩, hS⟩⟩
          · rw [if_neg hqS]
            refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
            exact absurd (hmem_Is hq (Finset.mem_filter.mp hs).1
              (lt_trans (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hr).2)) hqS
        rw [Finset.sum_congr rfl hq_eq, ← Finset.sum_filter]
        have hfilt : Ib.filter (· ∈ Is) = Is := by
          ext q; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hIs_sub h, h⟩⟩
        rw [hfilt]
      have hstep : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          (∑ p ∈ Ia, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ Is, ∑ r ∈ Is.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        have hin : ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
            ((1 : ℝ) / (p : ℝ)) * ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        rw [hin]
        exact mul_le_mul_of_nonneg_left (hstep_qrs p) (hf_nn p)
      have h6 := six_mul_sum_strict3_le (S := Is) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have hcube : (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 3 ≤
          ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) ^ 2 *
            ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) := by
        rw [show (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 3 =
            (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 2 * (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) by ring]
        exact mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _) (le_trans hIs_le_Ic hinv_c) 2)
          hinv_s (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity)
      have hmul := mul_le_mul hinv_a
        (by linarith : ∑ q ∈ Is, ∑ r ∈ Is.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
            ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) ^ 2 *
              ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 6)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (by positivity)
      have hrew : ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) *
            (((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) ^ 2 *
              ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 6) =
          (1 + η) ^ 4 * (((((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 6) := by ring
      have hprod_le' : ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) ≤ (labc : ℝ) / (DropCert.V : ℝ) := by
        simpa [c0, c1] using hprod_le
      have hfin : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ib.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          (1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 6) :=
        le_trans (le_trans hstep hmul) (by
          rw [hrew]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le' (by positivity)) (by norm_num))
            (by positivity))
      simpa [Ic, c0, c1] using hfin
    · have hsym : sym2 = 2 := by dsimp [sym2]; simp [hab, hbc]
      rw [hsym]
      have hstep_rs : ∀ q : ℕ, ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          ∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
        intro q
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
        have hrew : ∀ r ∈ Ic, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
            if r ∈ Is then ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) else 0 := by
          intro r hr
          by_cases hrS : r ∈ Is
          · rw [if_pos hrS]
          · rw [if_neg hrS]
            refine Finset.sum_eq_zero fun s hs => ?_
            exact absurd (hmem_Is hr (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2) hrS
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
        have hfilt : Ic.filter (· ∈ Is) = Is := by
          ext r; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hIs_sub h, h⟩⟩
        rw [hfilt]
      have hstep : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          ((∑ p ∈ Ia, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Ib, (1 : ℝ) / (q : ℝ))) *
            (∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        have hrew_p : ((1 : ℝ) / (p : ℝ) * ∑ q ∈ Ib, (1 : ℝ) / (q : ℝ)) *
              (∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))) =
            ∑ q ∈ Ib, ((1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ))) *
              (∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ))) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hrew_p]
        refine le_trans (Finset.sum_le_sum fun q _ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
        have hin : ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
              ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) =
            (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) *
              ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        rw [hin]
        exact mul_le_mul_of_nonneg_left (hstep_rs q) (by positivity)
      have h2s := two_mul_sum_strict2_le (S := Is) (f := fun t => (1 : ℝ) / (t : ℝ)) (fun _ _ => hf_nn _)
      have hsq_s : (∑ t ∈ Is, (1 : ℝ) / (t : ℝ)) ^ 2 ≤
          ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
            ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) := by
        rw [sq]
        exact mul_le_mul (le_trans hIs_le_Ic hinv_c) hinv_s (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity)
      have hmul := mul_le_mul
        (mul_le_mul hinv_a hinv_b (Finset.sum_nonneg fun _ _ => hf_nn _) (by positivity))
        (by linarith : ∑ r ∈ Is, ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
            ((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
              ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 2)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrew : (((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) *
            ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)))) *
            (((1 + η) * ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
              ((1 + η) * ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 2) =
          (1 + η) ^ 4 * (((((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN c0 c1 : ℝ) / (DropCert.V : ℝ))) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 2) := by ring
      have hfin : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / (s : ℝ)) ≤
          (1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN p0 c1 : ℝ) / (DropCert.V : ℝ))) / 2) :=
        le_trans (le_trans hstep hmul) (by
          rw [hrew]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le (by positivity)) (by norm_num))
            (by positivity))
      simpa using hfin

/-- Upper-segment bound (`c0 ≤ p0 < p1 ≤ c1`) inside `evalU6SegSafe`. -/
private lemma u6_seg_upper_bound {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    {ia ib ic p0 p1 : ℕ} (hic : ic ≤ ib) (hib : ib ≤ ia) (hia : ia < 104)
    (hp0_ge : DropCert.u6Pt ic ≤ p0) (hp_lt : p0 < p1) (hp1_le : p1 ≤ DropCert.u6Pt (ic + 1))
    (S_cell : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ w ∈ S_cell,
      w.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ia)) (natPowX X (DropCert.u6Pt (ia + 1))) ∧
      w.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ib)) (natPowX X (DropCert.u6Pt (ib + 1))) ∧
      w.2.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ic)) (natPowX X (DropCert.u6Pt (ic + 1))) ∧
      w.2.2.2.Prime ∧ w.2.2.2 < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧ w.2.1 < w.1 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X) :
    let a0 := DropCert.u6Pt ia
    let a1 := DropCert.u6Pt (ia + 1)
    let b0 := DropCert.u6Pt ib
    let b1 := DropCert.u6Pt (ib + 1)
    let c0 := DropCert.u6Pt ic
    let c1 := DropCert.u6Pt (ic + 1)
    let labc := DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
      (DropCert.logUbN c0 c1)
    let sym1 := if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1
    let sym2 := if ia = ib ∧ ib = ic then 24 else if ib = ic then 6 else if ia = ib then 4 else 2
    let remLo := max p0 (if a1 + b1 + c1 + p1 < DropCert.C then DropCert.C - a1 - b1 - c1 - p1 else 0)
    let om := if 2 * p1 ≤ remLo then DropCert.WMAX else max (DropCert.cdiv (p1 * DropCert.C) remLo) DropCert.WMAX
    let sf := if p1 = c1 then sym2 else sym1
    ∑ w ∈ S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.cdiv (DropCert.mulV labc
          (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C)) sf : ℝ) /
          (DropCert.V : ℝ)) := by
  intro a0 a1 b0 b1 c0 c1 labc sym1 sym2 remLo om sf
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hη : 0 < η := env.hη
  have hp0_gap : DropCert.GAP ≤ p0 := le_trans (u6Pt_ge_GAP ic) hp0_ge
  have hp0_pos : 0 < p0 := lt_of_lt_of_le (by unfold DropCert.GAP; norm_num) hp0_gap
  have hp1_C : p1 ≤ DropCert.C :=
    le_trans hp1_le (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  let Ia := primeIoc (natPowX X a0) (natPowX X a1)
  let Ib := primeIoc (natPowX X b0) (natPowX X b1)
  let Ic := primeIoc (natPowX X c0) (natPowX X c1)
  let Is := primeIoc (natPowX X p0) (natPowX X p1)
  -- Pointwise bound via `env.hlastFac_sym2`
  have hpt : ∀ w ∈ S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1),
      siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
        (1 + η) * ((X : ℝ) / Real.log (X : ℝ)) * ((om : ℝ) / (p0 : ℝ)) *
          ((1 : ℝ) / ((w.1 : ℝ) * (w.2.1 : ℝ) * (w.2.2.1 : ℝ) * (w.2.2.2 : ℝ))) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hs1, hs2⟩
    have hi := hS w hwS
    have hpb := mem_primeIoc_natPowX_bounds hi.1
    have hqb := mem_primeIoc_natPowX_bounds hi.2.1
    have hrb := mem_primeIoc_natPowX_bounds hi.2.2.1
    have hd_pos : 0 < w.1 * w.2.1 * w.2.2.1 :=
      Nat.mul_pos (Nat.mul_pos (mem_primeIoc.mp hi.1).2.2.pos (mem_primeIoc.mp hi.2.1).2.2.pos)
        (mem_primeIoc.mp hi.2.2.1).2.2.pos
    have hd_hi : ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
      have hm := mul_le_mul (mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity))
        hrb.2 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
      have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
          ((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hs_mem : w.2.2.2 ∈ Is := mem_primeIoc.mpr ⟨hs1, hs2, hi.2.2.2.1⟩
    have hbd := env.hlastFac_sym2 (w.1 * w.2.1 * w.2.2.1) (a1 + b1 + c1) p0 p1
      hd_pos hp0_gap hp_lt hp1_C hd_hi w.2.2.2 hs_mem hi.2.2.2.2.2.2.2
    have hrew : (1 + η) * ((X : ℝ) / (((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) * (w.2.2.2 : ℝ) * Real.log (X : ℝ))) *
          ((om : ℝ) / (p0 : ℝ)) =
        (1 + η) * ((X : ℝ) / Real.log (X : ℝ)) * ((om : ℝ) / (p0 : ℝ)) *
          ((1 : ℝ) / ((w.1 : ℝ) * (w.2.1 : ℝ) * (w.2.2.1 : ℝ) * (w.2.2.2 : ℝ))) := by
      push_cast; ring
    have hrem_eq : max p0 (if a1 + b1 + c1 + p1 < DropCert.C then DropCert.C - (a1 + b1 + c1) - p1 else 0) = remLo := by
      dsimp only [remLo]; congr 1; split_ifs <;> omega
    rw [hrem_eq] at hbd
    change siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) * ((X : ℝ) / (((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) * (w.2.2.2 : ℝ) * Real.log (X : ℝ))) *
        ((om : ℝ) / (p0 : ℝ)) at hbd
    rw [hrew] at hbd; exact hbd
  -- Embed `S_cell.filter ...` into the 4-fold strict sum over `Ia × Ib × Ic × Is`
  have hsum_emb : ∑ w ∈ S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1),
        ((1 : ℝ) / ((w.1 : ℝ) * (w.2.1 : ℝ) * (w.2.2.1 : ℝ) * (w.2.2.2 : ℝ))) ≤
      ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
        ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ))) := by
    let T4 : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (((Ia.sigma (fun p => Ib.filter (· < p))).sigma (fun pq => Ic.filter (· < pq.2))).sigma
        (fun pqr => Is.filter (· < pqr.2))).image (fun z => (z.1.1.1, z.1.1.2, z.1.2, z.2))
    have hT4_eq : ∑ w ∈ T4, ((1 : ℝ) / ((w.1 : ℝ) * (w.2.1 : ℝ) * (w.2.2.1 : ℝ) * (w.2.2.2 : ℝ))) =
        ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
          ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ))) := by
      dsimp [T4]
      rw [Finset.sum_image (fun a _ b _ h => by
        rcases a with ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩; rcases b with ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)]
      rw [Finset.sum_sigma, Finset.sum_sigma, Finset.sum_sigma]
    rw [← hT4_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hs1, hs2⟩
    have hi := hS w hwS
    refine Finset.mem_image.mpr ⟨⟨⟨⟨w.1, w.2.1⟩, w.2.2.1⟩, w.2.2.2⟩, ?_, rfl⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨hi.1,
      Finset.mem_filter.mpr ⟨hi.2.1, hi.2.2.2.2.2.2.1⟩⟩,
      Finset.mem_filter.mpr ⟨hi.2.2.1, hi.2.2.2.2.2.1⟩⟩,
      Finset.mem_filter.mpr ⟨mem_primeIoc.mpr ⟨hs1, hs2, hi.2.2.2.1⟩, hi.2.2.2.2.1⟩⟩
  have hsf_pos : 0 < sf := by
    dsimp [sf, sym1, sym2]; split_ifs <;> omega
  have hquad_bd : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
        ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ))) ≤
      (1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
        ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) / (sf : ℝ)) := by
    by_cases hp1_eq : p1 = c1
    · subst hp1_eq
      have hsf_eq : sf = sym2 := by dsimp [sf]; simp
      have hsym2_cast : (sym2 : ℝ) = (if ia = ib ∧ ib = ic then 24 else if ib = ic then 6 else if ia = ib then 4 else 2) := by
        dsimp [sym2]; split_ifs <;> norm_num
      rw [hsf_eq, hsym2_cast]
      exact sum_inv_quad_sym2 hX1 env hic hib hia hp0_ge hp_lt
    · have hsf_eq : sf = sym1 := by dsimp [sf]; simp [hp1_eq]
      have hsym1_cast : (sym1 : ℝ) = (if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1) := by
        dsimp [sym1]; split_ifs <;> norm_num
      rw [hsf_eq]
      have hstep : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q), ∑ s ∈ Is.filter (· < r),
            ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ))) ≤
          (∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q),
            ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ)))) * (∑ s ∈ Is, (1 : ℝ) / (s : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r _ => ?_
        have hin : ∑ s ∈ Is.filter (· < r), ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ))) =
            ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ))) * ∑ s ∈ Is.filter (· < r), (1 : ℝ) / (s : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        rw [hin]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
          (by positivity)
      have h3 : ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q),
            ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ))) ≤
          (1 + η) ^ 3 * (((labc : ℝ) / (DropCert.V : ℝ)) / (sym1 : ℝ)) := by
        rw [hsym1_cast]; exact sum_inv_triple_sym1 env hic hib hia
      have hs := env.hprime_inv p0 p1 hp0_gap hp_lt hp1_C
      have hmul := mul_le_mul h3 hs (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrew : (1 + η) ^ 3 * (((labc : ℝ) / (DropCert.V : ℝ)) / (sym1 : ℝ)) *
            ((1 + η) * ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) =
          (1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
            ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) / (sym1 : ℝ)) := by ring
      exact le_trans (le_trans hstep hmul) (le_of_eq hrew)
  -- Combine pointwise bound with `hquad_bd` and rational ceiling bounds
  have h1 : ∑ w ∈ S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) * ((X : ℝ) / Real.log (X : ℝ)) * ((om : ℝ) / (p0 : ℝ)) *
        ((1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) / (sf : ℝ))) :=
    le_trans (Finset.sum_le_sum hpt) (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (le_trans hsum_emb hquad_bd) (by positivity))
  -- Show `(om / p0) * (logUbN p0 p1 / V) ≤ (cdiv (cdiv (logUbN p0 p1 * C) p0 * om) C : ℝ) / V`
  have hfac : ((om : ℝ) / (p0 : ℝ)) * ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ)) ≤
      (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C : ℝ) /
        (DropCert.V : ℝ) := by
    have hc1 : ((DropCert.logUbN p0 p1 * DropCert.C : ℕ) : ℝ) / (p0 : ℝ) ≤
        (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 : ℝ) := cdiv_ge_div hp0_pos
    have hc2 : ((DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om : ℕ) : ℝ) / (DropCert.C : ℝ) ≤
        (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C : ℝ) :=
      cdiv_ge_div (by unfold DropCert.C; omega)
    have hstep1 : ((DropCert.logUbN p0 p1 : ℝ) * (om : ℝ)) / (p0 : ℝ) ≤
        (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C : ℝ) := by
      have hA : ((DropCert.logUbN p0 p1 : ℝ) * (om : ℝ)) / (p0 : ℝ) =
          (((DropCert.logUbN p0 p1 * DropCert.C : ℕ) : ℝ) / (p0 : ℝ)) * (om : ℝ) / (DropCert.C : ℝ) := by
        push_cast; field_simp [hC_pos.ne']
      rw [hA]
      have hB := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ (om : ℝ))) hC_pos.le
      push_cast at hc2
      exact le_trans hB hc2
    have hA2 : ((om : ℝ) / (p0 : ℝ)) * ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ)) =
        (((DropCert.logUbN p0 p1 : ℝ) * (om : ℝ)) / (p0 : ℝ)) / (DropCert.V : ℝ) := by ring
    rw [hA2]
    exact div_le_div_of_nonneg_right hstep1 hV_pos.le
  have hmulV := le_trans (mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ (labc : ℝ) / (DropCert.V : ℝ)))
    (mulV_ge labc (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C))
  have hcdiv_sf : ((DropCert.mulV labc
      (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C) : ℝ) / (DropCert.V : ℝ)) /
      (sf : ℝ) ≤
      (DropCert.cdiv (DropCert.mulV labc
        (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C)) sf : ℝ) /
        (DropCert.V : ℝ) := by
    have hc := cdiv_ge_div (a := DropCert.mulV labc
      (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C)) (b := sf) hsf_pos
    have hdiv := div_le_div_of_nonneg_right hc hV_pos.le
    simpa [div_div, mul_comm (DropCert.V : ℝ)] using hdiv
  have hcomb : ((om : ℝ) / (p0 : ℝ)) * ((((labc : ℝ) / (DropCert.V : ℝ)) *
      ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) / (sf : ℝ)) ≤
      (DropCert.cdiv (DropCert.mulV labc
        (DropCert.cdiv (DropCert.cdiv (DropCert.logUbN p0 p1 * DropCert.C) p0 * om) DropCert.C)) sf : ℝ) /
        (DropCert.V : ℝ) := by
    have hrew : ((om : ℝ) / (p0 : ℝ)) * ((((labc : ℝ) / (DropCert.V : ℝ)) *
        ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) / (sf : ℝ)) =
        (((labc : ℝ) / (DropCert.V : ℝ)) * (((om : ℝ) / (p0 : ℝ)) *
          ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ)))) / (sf : ℝ) := by ring
    rw [hrew]
    exact le_trans (div_le_div_of_nonneg_right hmulV (by positivity)) hcdiv_sf
  have hrew2 : (1 + η) * ((X : ℝ) / Real.log (X : ℝ)) * ((om : ℝ) / (p0 : ℝ)) *
        ((1 + η) ^ 4 * ((((labc : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) / (sf : ℝ))) =
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        (((om : ℝ) / (p0 : ℝ)) * ((((labc : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.logUbN p0 p1 : ℝ) / (DropCert.V : ℝ))) / (sf : ℝ))) := by ring
  exact le_trans h1 (by rw [hrew2]; exact mul_le_mul_of_nonneg_left hcomb (by positivity))

/-- Lower-segment bound (`p1 ≤ c0`) inside `evalU6SegSafe` via `env.hlastFac` and `sym1`. -/
private lemma u6_seg_lower_bound {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    {ia ib ic p0 p1 : ℕ} (hic : ic ≤ ib) (hib : ib ≤ ia) (hia : ia < 104)
    (hp0_gap : DropCert.GAP ≤ p0) (hp_lt : p0 < p1) (hp1_le : p1 ≤ DropCert.u6Pt ic)
    (S_cell : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ w ∈ S_cell,
      w.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ia)) (natPowX X (DropCert.u6Pt (ia + 1))) ∧
      w.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ib)) (natPowX X (DropCert.u6Pt (ib + 1))) ∧
      w.2.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ic)) (natPowX X (DropCert.u6Pt (ic + 1))) ∧
      w.2.2.2.Prime ∧ w.2.2.2 < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧ w.2.1 < w.1 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X) :
    let a0 := DropCert.u6Pt ia
    let a1 := DropCert.u6Pt (ia + 1)
    let b0 := DropCert.u6Pt ib
    let b1 := DropCert.u6Pt (ib + 1)
    let c0 := DropCert.u6Pt ic
    let c1 := DropCert.u6Pt (ic + 1)
    let labc := DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
      (DropCert.logUbN c0 c1)
    let sym1 := if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1
    ∑ w ∈ S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.cdiv (DropCert.mulV labc
          (DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1))) sym1 : ℝ) /
          (DropCert.V : ℝ)) := by
  intro a0 a1 b0 b1 c0 c1 labc sym1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hη : 0 < η := env.hη
  have hp1_C : p1 ≤ DropCert.C :=
    le_trans hp1_le (le_trans (u6Pt_le_TH1_sub_GAP (by omega)) (by unfold DropCert.TH1 DropCert.GAP DropCert.C; omega))
  let Ia := primeIoc (natPowX X a0) (natPowX X a1)
  let Ib := primeIoc (natPowX X b0) (natPowX X b1)
  let Ic := primeIoc (natPowX X c0) (natPowX X c1)
  let S' := S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1)
  let T3 : Finset (ℕ × ℕ × ℕ) :=
    ((Ia.sigma (fun p => Ib.filter (· < p))).sigma (fun pq => Ic.filter (· < pq.2))).image
      (fun z => (z.1.1, z.1.2, z.2))
  have hmap : ∀ w ∈ S', (w.1, w.2.1, w.2.2.1) ∈ T3 := by
    intro w hw
    have hi := hS w (Finset.mem_filter.mp hw).1
    refine Finset.mem_image.mpr ⟨⟨⟨w.1, w.2.1⟩, w.2.2.1⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨hi.1, Finset.mem_filter.mpr ⟨hi.2.1, hi.2.2.2.2.2.2.1⟩⟩,
      Finset.mem_filter.mpr ⟨hi.2.2.1, hi.2.2.2.2.2.1⟩⟩
  have hgrp : ∑ w ∈ S', siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
      ∑ t ∈ T3, ∑ w ∈ S'.filter (fun w => (w.1, w.2.1, w.2.2.1) = t),
        siftSum oneWeight X (t.1 * t.2.1 * t.2.2 * w.2.2.2) w.2.2.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S') (t := T3) (g := fun w => (w.1, w.2.1, w.2.2.1)) hmap]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w hw => ?_
    have heq := (Finset.mem_filter.mp hw).2
    rcases t with ⟨p, q, r⟩; simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩; rfl
  rw [hgrp]
  have hinner : ∀ t ∈ T3,
      ∑ w ∈ S'.filter (fun w => (w.1, w.2.1, w.2.2.1) = t),
        siftSum oneWeight X (t.1 * t.2.1 * t.2.2 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 2 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1) : ℝ) / (DropCert.V : ℝ)) *
        ((1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨⟨⟨p, q⟩, r⟩, hmem, rfl⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hpq, hr⟩
    rcases Finset.mem_sigma.mp hpq with ⟨hp, hq⟩
    have hq' := (Finset.mem_filter.mp hq).1
    have hr' := (Finset.mem_filter.mp hr).1
    have hpb := mem_primeIoc_natPowX_bounds hp
    have hqb := mem_primeIoc_natPowX_bounds hq'
    have hrb := mem_primeIoc_natPowX_bounds hr'
    have hd_lo : (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((p * q * r : ℕ) : ℝ) := by
      have hm := mul_lt_mul'' (mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity))
        hrb.1 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
      have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
          ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hd_hi : ((p * q * r : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
      have hm := mul_le_mul (mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity))
        hrb.2 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
      have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
          ((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hbij : ∑ w ∈ S'.filter (fun w => (w.1, w.2.1, w.2.2.1) = (p, q, r)),
          siftSum oneWeight X (p * q * r * w.2.2.2) w.2.2.2 =
        ∑ s ∈ (S'.filter (fun w => (w.1, w.2.1, w.2.2.1) = (p, q, r))).image (fun w => w.2.2.2),
          siftSum oneWeight X (p * q * r * s) s := by
      symm; rw [Finset.sum_image]
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
      simp only [Prod.mk.injEq] at ha' hb'
      dsimp only at hab
      rcases ha' with ⟨rfl, rfl, rfl⟩; rcases hb' with ⟨rfl, rfl, rfl⟩; subst hab; rfl
    rw [hbij]
    have hsub : (S'.filter (fun w => (w.1, w.2.1, w.2.2.1) = (p, q, r))).image (fun w => w.2.2.2) ⊆
        (primeIoc (natPowX X p0) (natPowX X p1)).filter (fun s => p * q * r * s * s < X) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hw', heq⟩
      rcases Finset.mem_filter.mp hw' with ⟨hwS, hs1, hs2⟩
      have hi := hS w hwS
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_primeIoc.mpr ⟨hs1, hs2, hi.2.2.2.1⟩, hi.2.2.2.2.2.2.2⟩
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun s => siftSum oneWeight X (p * q * r * s) s)
      hsub fun s _ _ =>
        siftSum_nonneg (w := oneWeight) (fun _ => by unfold oneWeight; norm_num) X _ _
    have hlf := env.hlastFac (p * q * r) (a0 + b0 + c0) (a1 + b1 + c1) p0 p1
      hp0_gap hp_lt hp1_C hd_lo hd_hi
    have hrew : (1 + η) ^ 2 * ((X : ℝ) / (((p * q * r : ℕ) : ℝ) * Real.log (X : ℝ))) *
          ((DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1) : ℝ) / (DropCert.V : ℝ)) =
        (1 + η) ^ 2 * ((X : ℝ) / Real.log (X : ℝ)) *
          ((DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1) : ℝ) / (DropCert.V : ℝ)) *
          ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ))) := by push_cast; ring
    exact le_trans hle1 (by rw [← hrew]; exact hlf)
  have hsum_T3 : ∑ t ∈ T3, ((1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) =
      ∑ p ∈ Ia, ∑ q ∈ Ib.filter (· < p), ∑ r ∈ Ic.filter (· < q),
        ((1 : ℝ) / ((p : ℝ) * (q : ℝ) * (r : ℝ))) := by
    dsimp [T3]
    rw [Finset.sum_image (fun a _ b _ h => by
      rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)]
    rw [Finset.sum_sigma, Finset.sum_sigma]
  have hsym1_cast : (sym1 : ℝ) = (if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1) := by
    dsimp [sym1]; split_ifs <;> norm_num
  have h1 : ∑ t ∈ T3, ∑ w ∈ S'.filter (fun w => (w.1, w.2.1, w.2.2.1) = t),
        siftSum oneWeight X (t.1 * t.2.1 * t.2.2 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 2 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1) : ℝ) / (DropCert.V : ℝ)) *
        ((1 + η) ^ 3 * (((labc : ℝ) / (DropCert.V : ℝ)) / (sym1 : ℝ))) :=
    le_trans (Finset.sum_le_sum hinner) (by
      rw [← Finset.mul_sum, hsum_T3, hsym1_cast]
      exact mul_le_mul_of_nonneg_left (sum_inv_triple_sym1 env hic hib hia) (by positivity))
  have hsym1_pos : 0 < sym1 := by dsimp [sym1]; split_ifs <;> omega
  have hmulV := mulV_ge labc (DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1))
  have hcdiv_s1 : ((DropCert.mulV labc
      (DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1)) : ℝ) / (DropCert.V : ℝ)) /
      (sym1 : ℝ) ≤
      (DropCert.cdiv (DropCert.mulV labc
        (DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1))) sym1 : ℝ) /
        (DropCert.V : ℝ) := by
    have hc := cdiv_ge_div (a := DropCert.mulV labc
      (DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1))) (b := sym1) hsym1_pos
    have hdiv := div_le_div_of_nonneg_right hc hV_pos.le
    simpa [div_div, mul_comm (DropCert.V : ℝ)] using hdiv
  have hrew2 : (1 + η) ^ 2 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1) : ℝ) / (DropCert.V : ℝ)) *
        ((1 + η) ^ 3 * (((labc : ℝ) / (DropCert.V : ℝ)) / (sym1 : ℝ))) =
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((((labc : ℝ) / (DropCert.V : ℝ)) *
          ((DropCert.lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1) : ℝ) / (DropCert.V : ℝ))) /
          (sym1 : ℝ)) := by ring
  exact le_trans h1 (by
    rw [hrew2]
    exact mul_le_mul_of_nonneg_left
      (le_trans (div_le_div_of_nonneg_right hmulV (by positivity)) hcdiv_s1) (by positivity))

set_option maxHeartbeats 800000 in
/-- Full `evalU6SegSafe` bound on `(p0, p1]` after 3 `trim1` exclusions. -/
lemma u6_seg_bound {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    {ia ib ic p0 p1 : ℕ} (hic : ic ≤ ib) (hib : ib ≤ ia) (hia : ia < 104)
    (hp0_gap : DropCert.GAP ≤ p0) (hp1_le : p1 ≤ DropCert.u6Pt (ic + 1))
    (S_cell : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ w ∈ S_cell,
      w.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ia)) (natPowX X (DropCert.u6Pt (ia + 1))) ∧
      w.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ib)) (natPowX X (DropCert.u6Pt (ib + 1))) ∧
      w.2.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ic)) (natPowX X (DropCert.u6Pt (ic + 1))) ∧
      w.2.2.2.Prime ∧ w.2.2.2 < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧ w.2.1 < w.1 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X ∧
      noTypeII4 (maynardDecimalCutoffs X hX) w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      noExactHit4 (maynardDecimalCutoffs X hX) w.1 w.2.1 w.2.2.1 w.2.2.2) :
    let a0 := DropCert.u6Pt ia
    let a1 := DropCert.u6Pt (ia + 1)
    let b0 := DropCert.u6Pt ib
    let b1 := DropCert.u6Pt (ib + 1)
    let c0 := DropCert.u6Pt ic
    let c1 := DropCert.u6Pt (ic + 1)
    let labc := DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
      (DropCert.logUbN c0 c1)
    let sym1 := if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1
    let sym2 := if ia = ib ∧ ib = ic then 24 else if ib = ic then 6 else if ia = ib then 4 else 2
    ∑ w ∈ S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.evalU6SegSafe a0 a1 b0 b1 c0 c1 labc sym1 sym2 p0 p1 : ℝ) / (DropCert.V : ℝ)) := by
  intro a0 a1 b0 b1 c0 c1 labc sym1 sym2
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hη : 0 < η := env.hη
  have hS' : ∀ w ∈ S_cell,
      w.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) ∧
      w.2.1 ∈ primeIoc (natPowX X b0) (natPowX X b1) ∧
      w.2.2.1 ∈ primeIoc (natPowX X c0) (natPowX X c1) ∧
      w.2.2.2.Prime ∧ w.2.2.2 < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧ w.2.1 < w.1 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X := fun w hw => by
    have h := hS w hw
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  let t1 := DropCert.trim1 p0 p1 (DropCert.Z5 - (a0 + b0 + c0)) (DropCert.Z6 - (a1 + b1 + c1))
  let t2 := DropCert.trim1 t1.1 t1.2 (DropCert.TH1 - (a0 + c0)) (DropCert.TH2 - (a1 + c1))
  let t3 := DropCert.trim1 t2.1 t2.2 (DropCert.TH1 - (b0 + c0)) (DropCert.TH2 - (b1 + c1))
  -- Every `w` in `S_cell.filter (p0 < s ≤ p1)` survives all 3 `trim1` exclusions
  have hsub_trim : S_cell.filter (fun w => natPowX X p0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X p1) ⊆
      S_cell.filter (fun w => natPowX X t3.1 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X t3.2) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hs1, hs2⟩
    have hi := hS w hwS
    have hpb := mem_primeIoc_natPowX_bounds hi.1
    have hqb := mem_primeIoc_natPowX_bounds hi.2.1
    have hrb := mem_primeIoc_natPowX_bounds hi.2.2.1
    have hno4 := hi.2.2.2.2.2.2.2.2.1
    have hneh := hi.2.2.2.2.2.2.2.2.2
    have hnot_excl : ∀ {d d0 d1 elo ehi : ℕ},
        (X : ℝ) ^ ((d0 : ℝ) / (DropCert.C : ℝ)) < (d : ℝ) →
        (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ)) →
        ¬ inTypeII (maynardDecimalCutoffs X hX) (d * w.2.2.2) →
        d * w.2.2.2 ≠ (maynardDecimalCutoffs X hX).z₃ →
        d * w.2.2.2 ≠ (maynardDecimalCutoffs X hX).z₆ →
        (elo, ehi) ∈ DropCert.exclPair d0 d1 →
        elo < ehi →
        ¬ (natPowX X elo < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X ehi) := by
      intro d d0 d1 elo ehi hdl hdh hnt hne3 hne6 hmem hlt
      exact not_mem_exclPair_of_not_inTypeII hX hdl.le hdh hnt hne3 hne6 (elo, ehi) hmem hlt
    -- Product bounds for `p*q*r`, `p*r`, `q*r`
    have hpqr0 : (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) := by
      have hm := mul_lt_mul'' (mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity)) hrb.1 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
      have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
          ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hpqr1 : ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
      have hm := mul_le_mul (mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity)) hrb.2 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
      have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
          ((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hpr0 : (X : ℝ) ^ (((a0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.2.1 : ℕ) : ℝ) := by
      have hm := mul_lt_mul'' hpb.1 hrb.1 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
          ((a0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hpr1 : ((w.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
      have hm := mul_le_mul hpb.2 hrb.2 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
          ((a1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hqr0 : (X : ℝ) ^ (((b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.2.1 * w.2.2.1 : ℕ) : ℝ) := by
      have hm := mul_lt_mul'' hqb.1 hrb.1 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have heq : (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
          ((b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    have hqr1 : ((w.2.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
      have hm := mul_le_mul hqb.2 hrb.2 (by positivity) (by positivity)
      rw [← Real.rpow_add hX_pos] at hm
      have heq : (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
          ((b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
      rw [heq] at hm; exact_mod_cast hm
    -- Helper: `trim1` preserves `natPowX X lo < s ≤ natPowX X hi` when `¬ (natPowX X elo < s ≤ natPowX X ehi)`
    have htrim_step : ∀ {lo hi elo ehi : ℕ},
        natPowX X lo < w.2.2.2 → w.2.2.2 ≤ natPowX X hi →
        (elo < ehi → ¬ (natPowX X elo < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X ehi)) →
        natPowX X (DropCert.trim1 lo hi elo ehi).1 < w.2.2.2 ∧
          w.2.2.2 ≤ natPowX X (DropCert.trim1 lo hi elo ehi).2 := by
      intro lo hi elo ehi h1 h2 hnot
      unfold DropCert.trim1
      by_cases hc : (lo < hi && elo < ehi) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hnx := hnot hc.2
        constructor
        · split_ifs with hlo
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo
            by_contra hle
            have hle' : w.2.2.2 ≤ natPowX X ehi := by omega
            have hgt' : natPowX X elo < w.2.2.2 := lt_of_le_of_lt (natPowX_mono hX1 hlo.1) h1
            exact hnx ⟨hgt', hle'⟩
          · exact h1
        · split_ifs with hhi
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hhi
            by_contra hgt
            have hgt' : natPowX X elo < w.2.2.2 := by omega
            have hle' : w.2.2.2 ≤ natPowX X ehi := le_trans h2 (natPowX_mono hX1 hhi.2)
            exact hnx ⟨hgt', hle'⟩
          · exact h2
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2⟩
    have ht1 := htrim_step (elo := DropCert.Z5 - (a0 + b0 + c0)) (ehi := DropCert.Z6 - (a1 + b1 + c1))
      hs1 hs2 (hnot_excl hpqr0 hpqr1 hno4.2.2.2.2.2.2.2.2.2.2
        hneh.2.2.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (by unfold DropCert.exclPair; simp))
    have ht2 := htrim_step (elo := DropCert.TH1 - (a0 + c0)) (ehi := DropCert.TH2 - (a1 + c1))
      ht1.1 ht1.2 (hnot_excl hpr0 hpr1 hno4.2.2.2.2.2.2.2.2.1
        hneh.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by unfold DropCert.exclPair; simp))
    have ht3 := htrim_step (elo := DropCert.TH1 - (b0 + c0)) (ehi := DropCert.TH2 - (b1 + c1))
      ht2.1 ht2.2 (hnot_excl hqr0 hqr1 hno4.2.2.2.2.2.2.2.2.2.1
        hneh.2.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by unfold DropCert.exclPair; simp))
    exact Finset.mem_filter.mpr ⟨hwS, ht3⟩
  have hle_trim := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
    hsub_trim fun _ _ _ =>
      siftSum_nonneg (w := oneWeight) (fun _ => by unfold oneWeight; norm_num) X _ _
  have ht3_bds : p0 ≤ t3.1 ∧ t3.2 ≤ p1 := by
    have h1 := trim1_bounds (lo := p0) (hi := p1) (elo := DropCert.Z5 - (a0 + b0 + c0)) (ehi := DropCert.Z6 - (a1 + b1 + c1))
    have h2 := trim1_bounds (lo := t1.1) (hi := t1.2) (elo := DropCert.TH1 - (a0 + c0)) (ehi := DropCert.TH2 - (a1 + c1))
    have h3 := trim1_bounds (lo := t2.1) (hi := t2.2) (elo := DropCert.TH1 - (b0 + c0)) (ehi := DropCert.TH2 - (b1 + c1))
    exact ⟨le_trans h1.1 (le_trans h2.1 h3.1), le_trans h3.2 (le_trans h2.2 h1.2)⟩
  refine le_trans hle_trim ?_
  unfold DropCert.evalU6SegSafe
  dsimp only [t1, t2, t3]
  by_cases hlt : t3.1 < t3.2
  · rw [if_pos hlt]
    by_cases hle_c0 : t3.2 ≤ c0
    · rw [if_pos hle_c0]
      exact u6_seg_lower_bound hX env hic hib hia (le_trans hp0_gap ht3_bds.1) hlt hle_c0 S_cell hS'
    · rw [if_neg hle_c0]
      by_cases hge_c0 : c0 ≤ t3.1
      · rw [if_pos hge_c0]
        exact u6_seg_upper_bound hX env hic hib hia hge_c0 hlt (le_trans ht3_bds.2 hp1_le) S_cell hS'
      · rw [if_neg hge_c0]
        -- Split `(t3.1, t3.2]` into `(t3.1, c0]` and `(c0, t3.2]`
        let A1 := S_cell.filter (fun w => natPowX X t3.1 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X c0)
        let A2 := S_cell.filter (fun w => natPowX X c0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X t3.2)
        have hsub_sp : S_cell.filter (fun w => natPowX X t3.1 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X t3.2) ⊆ A1 ∪ A2 := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, h1, h2⟩
          rw [Finset.mem_union]
          by_cases hle : w.2.2.2 ≤ natPowX X c0
          · exact Or.inl (Finset.mem_filter.mpr ⟨hwS, h1, hle⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hwS, by omega, h2⟩)
        have hnn : ∀ w : ℕ × ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
          fun w => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
        have hsp : ∑ w ∈ S_cell.filter (fun w => natPowX X t3.1 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X t3.2),
              siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
            (∑ w ∈ A1, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
            (∑ w ∈ A2, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_sp fun w _ _ => hnn w) ?_
          have hun := Finset.sum_union_inter (s₁ := A1) (s₂ := A2)
            (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
          have hinter : 0 ≤ ∑ w ∈ A1 ∩ A2, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
            Finset.sum_nonneg fun w _ => hnn w
          linarith
        have hb1 := u6_seg_lower_bound hX env hic hib hia (le_trans hp0_gap ht3_bds.1) (by omega : t3.1 < c0)
          (le_refl c0) S_cell hS'
        have hb2 := u6_seg_upper_bound hX env hic hib hia (le_refl c0) (by omega : c0 < t3.2)
          (le_trans ht3_bds.2 hp1_le) S_cell hS'
        have hadd := add_le_add hb1 hb2
        have hrew : ∀ u v : ℕ,
            (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((u : ℝ) / (DropCert.V : ℝ)) +
            (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((v : ℝ) / (DropCert.V : ℝ)) =
            (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (((u + v : ℕ) : ℝ) / (DropCert.V : ℝ)) := by
          intro u v; push_cast; ring
        rw [hrew] at hadd
        exact le_trans hsp hadd
  · rw [if_neg hlt]
    have hemp : S_cell.filter (fun w => natPowX X t3.1 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X t3.2) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      have := natPowX_mono hX1 (by omega : t3.2 ≤ t3.1); omega
    rw [hemp, Finset.sum_empty]; positivity

/-- `evalU6Split2Safe` bound on `(q0, q1]` using `p * q * s ∉ [z₂, z₃)`. -/
lemma u6_split2_bound {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η)
    {ia ib ic q0 q1 : ℕ} (hic : ic ≤ ib) (hib : ib ≤ ia) (hia : ia < 104)
    (hq0_gap : DropCert.GAP ≤ q0) (hq1_le : q1 ≤ DropCert.u6Pt (ic + 1))
    (S_cell : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ w ∈ S_cell,
      w.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ia)) (natPowX X (DropCert.u6Pt (ia + 1))) ∧
      w.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ib)) (natPowX X (DropCert.u6Pt (ib + 1))) ∧
      w.2.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ic)) (natPowX X (DropCert.u6Pt (ic + 1))) ∧
      w.2.2.2.Prime ∧ w.2.2.2 < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧ w.2.1 < w.1 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X ∧
      noTypeII4 (maynardDecimalCutoffs X hX) w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      noExactHit4 (maynardDecimalCutoffs X hX) w.1 w.2.1 w.2.2.1 w.2.2.2) :
    let a0 := DropCert.u6Pt ia
    let a1 := DropCert.u6Pt (ia + 1)
    let b0 := DropCert.u6Pt ib
    let b1 := DropCert.u6Pt (ib + 1)
    let c0 := DropCert.u6Pt ic
    let c1 := DropCert.u6Pt (ic + 1)
    let labc := DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
      (DropCert.logUbN c0 c1)
    let sym1 := if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1
    let sym2 := if ia = ib ∧ ib = ic then 24 else if ib = ic then 6 else if ia = ib then 4 else 2
    ∑ w ∈ S_cell.filter (fun w => natPowX X q0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X q1),
        siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.evalU6Split2Safe a0 a1 b0 b1 c0 c1 labc sym1 sym2 q0 q1 : ℝ) / (DropCert.V : ℝ)) := by
  intro a0 a1 b0 b1 c0 c1 labc sym1 sym2
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hη : 0 < η := env.hη
  unfold DropCert.evalU6Split2Safe
  by_cases hq : q0 < q1
  · rw [if_pos hq]
    let f0 := DropCert.TH1 - (a0 + b0)
    let f1 := DropCert.TH2 - (a1 + b1)
    by_cases hf : f0 < f1
    · rw [if_pos hf]
      let A1 := S_cell.filter (fun w => natPowX X q0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X (min q1 f0))
      let A2 := S_cell.filter (fun w => natPowX X (max q0 f1) < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X q1)
      have hsub : S_cell.filter (fun w => natPowX X q0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X q1) ⊆ A1 ∪ A2 := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, h1, h2⟩
        have hi := hS w hwS
        have hpb := mem_primeIoc_natPowX_bounds hi.1
        have hqb := mem_primeIoc_natPowX_bounds hi.2.1
        have hpq0 : (X : ℝ) ^ (((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.1 : ℕ) : ℝ) := by
          have hm := mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity)
          rw [← Real.rpow_add hX_pos] at hm
          have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) =
              ((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
          rw [heq] at hm; exact_mod_cast hm
        have hpq1 : ((w.1 * w.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
          have hm := mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity)
          rw [← Real.rpow_add hX_pos] at hm
          have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) =
              ((a1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
          rw [heq] at hm; exact_mod_cast hm
        have hno4 := hi.2.2.2.2.2.2.2.2.1
        have hneh := hi.2.2.2.2.2.2.2.2.2
        have hnot := not_mem_exclPair_of_not_inTypeII hX hpq0.le hpq1
          hno4.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (f0, f1) (by unfold DropCert.exclPair; simp [f0, f1]) hf
        rw [Finset.mem_union]
        by_cases hle : w.2.2.2 ≤ natPowX X f0
        · left; refine Finset.mem_filter.mpr ⟨hwS, h1, ?_⟩
          by_cases hm : q1 ≤ f0
          · rw [Nat.min_eq_left hm]; exact h2
          · rw [Nat.min_eq_right (by omega)]; exact hle
        · right
          have hgt : natPowX X f1 < w.2.2.2 := by
            by_contra hle2; exact hnot ⟨Nat.lt_of_not_ge hle, Nat.le_of_not_lt hle2⟩
          refine Finset.mem_filter.mpr ⟨hwS, ?_, h2⟩
          by_cases hm : q0 ≤ f1
          · rw [Nat.max_eq_right hm]; exact hgt
          · rw [Nat.max_eq_left (by omega)]; exact h1
      have hnn : ∀ w : ℕ × ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
        fun w => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
      have hsp : ∑ w ∈ S_cell.filter (fun w => natPowX X q0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X q1),
            siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
          (∑ w ∈ A1, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
          (∑ w ∈ A2, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w) ?_
        have hun := Finset.sum_union_inter (s₁ := A1) (s₂ := A2)
          (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
        have hinter : 0 ≤ ∑ w ∈ A1 ∩ A2, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
          Finset.sum_nonneg fun w _ => hnn w
        linarith
      have hb1 := u6_seg_bound hX env hic hib hia (p0 := q0) (p1 := min q1 f0)
        hq0_gap (le_trans (min_le_left _ _) hq1_le) S_cell hS
      have hb2 := u6_seg_bound hX env hic hib hia (p0 := max q0 f1) (p1 := q1)
        (le_trans hq0_gap (le_max_left _ _)) hq1_le S_cell hS
      have hadd := add_le_add hb1 hb2
      have hrew : ∀ u v : ℕ,
          (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((u : ℝ) / (DropCert.V : ℝ)) +
          (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((v : ℝ) / (DropCert.V : ℝ)) =
          (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (((u + v : ℕ) : ℝ) / (DropCert.V : ℝ)) := by
        intro u v; push_cast; ring
      rw [hrew] at hadd
      exact le_trans hsp hadd
    · rw [if_neg hf]
      exact u6_seg_bound hX env hic hib hia hq0_gap hq1_le S_cell hS
  · rw [if_neg hq]
    have hemp : S_cell.filter (fun w => natPowX X q0 < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X q1) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      have := natPowX_mono hX1 (by omega : q1 ≤ q0); omega
    rw [hemp, Finset.sum_empty]; positivity

end Region6Helpers

end Maynard2019PrimesMissingDecimalDigit
