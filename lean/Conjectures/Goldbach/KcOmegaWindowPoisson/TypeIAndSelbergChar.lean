import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.KcOmegaTargetModmV2.DirichletPowGrh
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIAndSelbergBase

/-!
# Character Decomposition for Signed-Shift Rough Progressions

Proves `rough_prog_char_decomp_signed` for progressions `|q * c - b|` using
Bonferroni truncation on `P1 z (2 * |b|)` and Dirichlet character orthogonality.
-/

namespace KcOmegaWindowPoisson

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.DirichletPowGrh
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.PrincipalRoughBounds
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

private lemma reindex_prog_signed {b : ℤ} {q d N₁ N₂ : ℕ}
    (hq : 1 ≤ q) (hq_odd : Odd q) (hd : 1 ≤ d) (hN12 : N₁ ≤ N₂) (hqN1 : Int.natAbs b ≤ q * N₁)
    (g : ℕ → ℂ) :
    (∑ c ∈ ((Finset.Ioc N₁ N₂).filter Odd).filter (fun c => d ∣ c), g (shiftNat b (q * c))) =
      ∑ u ∈ ((Finset.Ioc (shiftNat b (q * N₁)) (shiftNat b (q * N₂))).filter (parityOk b)).filter
          (fun u : ℕ => ((-b : ℤ) : ZMod (q * d)) = (u : ZMod (q * d))), g u := by
  have hqd_pos : 0 < q * d := Nat.mul_pos hq hd
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hodd_qc : ∀ c : ℕ, Odd (q * c) ↔ Odd c := fun c => by
    rw [Nat.odd_iff, Nat.odd_iff, Nat.mul_mod, hq_mod, one_mul]; omega
  have hcast1 := shiftNat_cast_of_gt hqN1
  have hcast2 := shiftNat_cast_of_gt (b := b) (n := q * N₂) (hqN1.trans (Nat.mul_le_mul_left q hN12))
  refine Finset.sum_bij (fun c _ => shiftNat b (q * c)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc1, hdc⟩
    rcases Finset.mem_filter.mp hc1 with ⟨hcI, hcodd⟩
    rcases Finset.mem_Ioc.mp hcI with ⟨hN1c, hcN2⟩
    have hqc_ge : Int.natAbs b ≤ q * c := hqN1.trans (Nat.mul_le_mul_left q hN1c.le)
    have hcastc := shiftNat_cast_of_gt hqc_ge
    have hlo : shiftNat b (q * N₁) < shiftNat b (q * c) := by
      have h1 : q * N₁ < q * c := Nat.mul_lt_mul_of_pos_left hN1c hq
      omega
    have hhi : shiftNat b (q * c) ≤ shiftNat b (q * N₂) := by
      have h1 : q * c ≤ q * N₂ := Nat.mul_le_mul_left q hcN2
      omega
    have hpar : parityOk b (shiftNat b (q * c)) :=
      (parityOk_iff_odd_shift hqc_ge).mpr ((hodd_qc c).mpr hcodd)
    have hmod : ((-b : ℤ) : ZMod (q * d)) = ((shiftNat b (q * c) : ℕ) : ZMod (q * d)) := by
      obtain ⟨k, rfl⟩ := hdc
      have heqZ : ((shiftNat b (q * (d * k)) : ℕ) : ℤ) = (q * d : ℕ) * (k : ℤ) + (-b) := by
        rw [hcastc]; push_cast; ring
      have hcastZ : ((shiftNat b (q * (d * k)) : ℕ) : ZMod (q * d)) =
          (((shiftNat b (q * (d * k)) : ℕ) : ℤ) : ZMod (q * d)) := by simp
      rw [hcastZ, heqZ, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hpar⟩, hmod⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have hc1_ge : Int.natAbs b ≤ q * c₁ := hqN1.trans (Nat.mul_le_mul_left q (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1).1.le)
    have hc2_ge : Int.natAbs b ≤ q * c₂ := hqN1.trans (Nat.mul_le_mul_left q (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1).1.le)
    have h1 := shiftNat_cast_of_gt hc1_ge
    have h2 := shiftNat_cast_of_gt hc2_ge
    have hqc : q * c₁ = q * c₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq hqc
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu1, huQ⟩
    rcases Finset.mem_filter.mp hu1 with ⟨huI, hupar⟩
    rcases Finset.mem_Ioc.mp huI with ⟨hlo, hhi⟩
    have hn_nn : 0 ≤ (u : ℤ) + b := by omega
    set n := Int.toNat ((u : ℤ) + b)
    have hn_cast : (n : ℤ) = (u : ℤ) + b := Int.toNat_of_nonneg hn_nn
    have hn_lo : q * N₁ < n := by omega
    have hn_hi : n ≤ q * N₂ := by omega
    have hn_ge : Int.natAbs b ≤ n := by omega
    have hshift_n : shiftNat b n = u := by
      have h1 := shiftNat_cast_of_gt hn_ge
      omega
    have hqd_dvd : q * d ∣ n := by
      have h0 : ((n : ℤ) : ZMod (q * d)) = 0 := by
        rw [hn_cast, Int.cast_add, Int.cast_natCast, ← huQ, Int.cast_neg]; ring
      have hZ : ((q * d : ℕ) : ℤ) ∣ (n : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) (q * d)).mp h0
      exact Int.ofNat_dvd.mp hZ
    obtain ⟨k, hk⟩ := hqd_dvd
    set c := d * k
    have hqc_eq : q * c = n := by dsimp only [c]; rw [← mul_assoc, ← hk]
    have hN1c : N₁ < c := Nat.lt_of_mul_lt_mul_left (by omega : q * N₁ < q * c)
    have hcN2 : c ≤ N₂ := Nat.le_of_mul_le_mul_left (by omega : q * c ≤ q * N₂) hq
    have hcodd : Odd c := (hodd_qc c).mp ((parityOk_iff_odd_shift (hqc_eq ▸ hn_ge)).mp (by rw [hqc_eq, hshift_n]; exact hupar))
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hN1c, hcN2⟩, hcodd⟩,
      dvd_mul_right d k⟩, by rw [hqc_eq, hshift_n]⟩

private def bonfS1 (z h R₁ : ℕ) : Finset (Finset ℕ) :=
  (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁)

private def bonfB1 (z h R₁ c : ℕ) : ℝ :=
  ∑ s ∈ bonfS1 z h R₁, if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0

private def copFilter (h : ℕ) (F : ℕ → ℂ) (u : ℕ) : ℂ :=
  if u.Coprime h then F u else 0

private lemma rough_prog_lhs_eq_cop {b : ℤ} (hb : b ≠ 0)
    {z q N₁ N₂ : ℕ} (hz_ge : max 8 (Int.natAbs b) ≤ z)
    (hq : 1 ≤ q) (hq_rough : ∀ p ∈ q.primeFactors, z < p)
    (hqN1 : Int.natAbs b ≤ q * N₁)
    (w : ℕ → ℝ) (F : ℕ → ℂ) :
    (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (shiftNat b (q * c)) : ℂ) * F (shiftNat b (q * c))) =
      ∑ c ∈ ((Finset.Ioc N₁ N₂).filter Odd).filter (fun c => ∀ p ∈ P1 z (2 * Int.natAbs b), ¬ p ∣ c),
        (w (shiftNat b (q * c)) : ℂ) * copFilter (Int.natAbs b) F (shiftNat b (q * c)) := by
  set h := Int.natAbs b
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  have hhz : h ≤ z := le_trans (le_max_right 8 h) hz_ge
  have hqh : q.Coprime h := coprime_of_isRoughZ hh1 hhz ⟨hq, hq_rough⟩
  set P_bad := h.primeFactors.filter (fun p => 2 < p)
  rw [Finset.sum_filter (s := Finset.Ioc N₁ N₂), Finset.sum_filter (s := (Finset.Ioc N₁ N₂).filter Odd)]
  have hCbase_eq : (∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd, if ∀ p ∈ P1 z (2 * h), ¬ p ∣ c then
        (w (shiftNat b (q * c)) : ℂ) * copFilter h F (shiftNat b (q * c)) else 0) =
      ∑ c ∈ Finset.Ioc N₁ N₂, if Odd c ∧ (∀ p ∈ P1 z (2 * h), ¬ p ∣ c) then
        (w (shiftNat b (q * c)) : ℂ) * copFilter h F (shiftNat b (q * c)) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => by split_ifs <;> tauto
  rw [hCbase_eq]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcI := Finset.mem_Ioc.mp hc
  have hc1 : 1 ≤ c := by omega
  have hqc_ge : h ≤ q * c := hqN1.trans (Nat.mul_le_mul_left q hcI.1.le)
  by_cases hodd : Odd c
  · have hcop_odd : (shiftNat b (q * c)).Coprime h ↔ ∀ p ∈ P_bad, ¬ p ∣ c := by
      rw [shiftNat_coprime_iff hqc_ge, Nat.coprime_mul_iff_left, and_iff_right hqh]
      constructor
      · intro hch p hp hpc
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hph := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact hpr.not_dvd_one (hch.gcd_eq_one ▸ Nat.dvd_gcd hpc hph)
      · intro hav
        by_contra hnc
        obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hnc
        have hpc := dvd_trans hpg (Nat.gcd_dvd_left c h)
        have hph := dvd_trans hpg (Nat.gcd_dvd_right c h)
        have hp_ne2 : p ≠ 2 := by
          rintro rfl
          have := Nat.odd_iff.mp hodd
          have := Nat.dvd_iff_mod_eq_zero.mp hpc
          omega
        exact hav p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hph, by omega⟩, by have := hpr.two_le; omega⟩) hpc
    have hr_iff := isRoughZ_iff_odd_avoid_P1_and_bad hz_ge hh1 hc1
    unfold copFilter
    by_cases hav1 : ∀ p ∈ P1 z (2 * h), ¬ p ∣ c
    · by_cases hav2 : ∀ p ∈ P_bad, ¬ p ∣ c
      · have hr : isRoughZ z c := hr_iff.mpr ⟨hodd, hav1, hav2⟩
        rw [ite_eq_left hr, ite_eq_left ⟨hodd, hav1⟩, ite_eq_left (hcop_odd.mpr hav2)]
      · have hnr : ¬ isRoughZ z c := fun hr => hav2 (hr_iff.mp hr).2.2
        rw [ite_eq_right hnr, ite_eq_left ⟨hodd, hav1⟩, ite_eq_right (mt hcop_odd.mp hav2), mul_zero]
    · have hnr : ¬ isRoughZ z c := fun hr => hav1 (hr_iff.mp hr).2.1
      rw [ite_eq_right hnr, ite_eq_right (fun h => hav1 h.2)]
  · have hnr : ¬ isRoughZ z c := fun hr => hodd (odd_of_isRoughZ (by omega) hr)
    rw [ite_eq_right hnr, ite_eq_right (fun h => hodd h.1)]

private lemma rough_prog_bonf_pt_bound {b : ℤ}
    (z q N₁ N₂ R₁ : ℕ) (hq : 1 ≤ q) (hN12 : N₁ ≤ N₂) (hqN1 : Int.natAbs b ≤ q * N₁)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max)
    (hw_bd : ∀ u ∈ Finset.Ioc (shiftNat b (q * N₁)) (shiftNat b (q * N₂)), 0 ≤ w u ∧ w u ≤ W_max)
    (F : ℕ → ℂ) (hF1 : ∀ u, ‖F u‖ ≤ 1)
    {c : ℕ} (hc : c ∈ (Finset.Ioc N₁ N₂).filter Odd) :
    ‖(if ∀ p ∈ P1 z (2 * Int.natAbs b), ¬ p ∣ c then
        (w (shiftNat b (q * c)) : ℂ) * copFilter (Int.natAbs b) F (shiftNat b (q * c)) else 0) -
      (bonfB1 z (Int.natAbs b) R₁ c : ℂ) *
        ((w (shiftNat b (q * c)) : ℂ) * copFilter (Int.natAbs b) F (shiftNat b (q * c)))‖ ≤
    W_max * ∑ s ∈ (P1 z (2 * Int.natAbs b)).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 := by
  set h := Int.natAbs b
  have hP1_pr : ∀ p ∈ P1 z (2 * h), Nat.Prime p := fun p hp => (mem_P1_two_mul_iff.mp hp).2.2.1
  have hcastA := shiftNat_cast_of_gt hqN1
  have hcastB := shiftNat_cast_of_gt (b := b) (n := q * N₂) (hqN1.trans (Nat.mul_le_mul_left q hN12))
  have hcI := (Finset.mem_filter.mp hc).1
  rcases Finset.mem_Ioc.mp hcI with ⟨hN1c, hcN2⟩
  have hqc_ge : h ≤ q * c := hqN1.trans (Nat.mul_le_mul_left q hN1c.le)
  have hcastc := shiftNat_cast_of_gt hqc_ge
  have hu_mem : shiftNat b (q * c) ∈ Finset.Ioc (shiftNat b (q * N₁)) (shiftNat b (q * N₂)) := by
    have h1 : q * c ≤ q * N₂ := Nat.mul_le_mul_left q hcN2
    have h2 : q * N₁ < q * c := Nat.mul_lt_mul_of_pos_left hN1c hq
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hwu := hw_bd (shiftNat b (q * c)) hu_mem
  have hFcop_le1 : ‖copFilter h F (shiftNat b (q * c))‖ ≤ 1 := by
    unfold copFilter; split_ifs
    · exact hF1 _
    · simp
  have hrew : (if ∀ p ∈ P1 z (2 * h), ¬ p ∣ c then (w (shiftNat b (q * c)) : ℂ) * copFilter h F (shiftNat b (q * c)) else 0) -
        (bonfB1 z h R₁ c : ℂ) * ((w (shiftNat b (q * c)) : ℂ) * copFilter h F (shiftNat b (q * c))) =
      (((if ∀ p ∈ P1 z (2 * h), ¬ p ∣ c then (1 : ℝ) else 0) - bonfB1 z h R₁ c : ℝ) : ℂ) *
        ((w (shiftNat b (q * c)) : ℂ) * copFilter h F (shiftNat b (q * c))) := by split_ifs <;> push_cast <;> ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hwu.1]
  have h1 : |(if ∀ p ∈ P1 z (2 * h), ¬ p ∣ c then (1 : ℝ) else 0) - bonfB1 z h R₁ c| ≤
      ∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 := by
    unfold bonfB1 bonfS1
    convert bonferroni_avoid_primes hP1_pr R₁ c
  have h2 : w (shiftNat b (q * c)) * ‖copFilter h F (shiftNat b (q * c))‖ ≤ W_max :=
    (mul_le_mul hwu.2 hFcop_le1 (norm_nonneg _) hW).trans_eq (mul_one _)
  exact (mul_le_mul h1 h2 (mul_nonneg hwu.1 (norm_nonneg _))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans_eq (mul_comm _ _)

private lemma bonf_sum_count_bound {z h N₁ N₂ R₁ : ℕ} {W_max : ℝ}
    (hN12 : N₁ ≤ N₂) (hW : 0 ≤ W_max) :
    (∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
      W_max * ∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁),
        if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0) ≤
      W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1 z (2 * h), (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
        (((P1 z (2 * h)).powersetCard (2 * R₁)).card : ℝ)) := by
  have hP1_pr : ∀ p ∈ P1 z (2 * h), Nat.Prime p := fun p hp => (mem_P1_two_mul_iff.mp hp).2.2.1
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * R₁) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmult : ∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
      (∑ p ∈ P1 z (2 * h), (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]
    have hrew_prod : ∀ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁),
        (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := fun s _ => by
      rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
    rw [Finset.sum_congr rfl hrew_prod]
    exact sum_powersetCard_prod_le (fun _ _ => by positivity) (2 * R₁)
  calc (∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
          W_max * ∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0)
      ≤ ∑ c ∈ Finset.Ioc N₁ N₂,
          W_max * ∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    _ = W_max * ∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁),
          (((Finset.Ioc N₁ N₂).filter (fun c => (∏ p ∈ s, p) ∣ c)).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
    _ ≤ W_max * ∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁),
          (((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
        have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP1_pr p ((Finset.mem_powersetCard.mp hs).1 hp)).one_le
        have h1 : (((Finset.Ioc N₁ N₂).filter (fun c => (∏ p ∈ s, p) ∣ c)).card : ℝ) ≤
            (((N₂ - N₁) / (∏ p ∈ s, p) : ℕ) : ℝ) + 1 := by exact_mod_cast card_Ioc_dvd_le hd1 hN12
        have h2 : (((N₂ - N₁) / (∏ p ∈ s, p) : ℕ) : ℝ) ≤
            ((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
          rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hd1)]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (N₂ - N₁) (∏ p ∈ s, p))
        linarith
    _ = W_max * (((N₂ - N₁ : ℕ) : ℝ) * (∑ s ∈ (P1 z (2 * h)).powersetCard (2 * R₁), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
          (((P1 z (2 * h)).powersetCard (2 * R₁)).card : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg _)) le_rfl) hW

private lemma rough_prog_bonf_trunc_signed {b : ℤ} (hb : b ≠ 0)
    {z q N₁ N₂ R₁ : ℕ} (hz_ge : max 8 (Int.natAbs b) ≤ z)
    (hq : 1 ≤ q) (hq_rough : ∀ p ∈ q.primeFactors, z < p)
    (hN12 : N₁ ≤ N₂) (hqN1 : Int.natAbs b ≤ q * N₁)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max)
    (hw_bd : ∀ u ∈ Finset.Ioc (shiftNat b (q * N₁)) (shiftNat b (q * N₂)), 0 ≤ w u ∧ w u ≤ W_max)
    (F : ℕ → ℂ) (hF1 : ∀ u, ‖F u‖ ≤ 1) :
    ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (shiftNat b (q * c)) : ℂ) * F (shiftNat b (q * c))) -
      (∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
        (bonfB1 z (Int.natAbs b) R₁ c : ℂ) *
          ((w (shiftNat b (q * c)) : ℂ) * copFilter (Int.natAbs b) F (shiftNat b (q * c))))‖ ≤
      W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1 z (2 * Int.natAbs b), (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
        (((P1 z (2 * Int.natAbs b)).powersetCard (2 * R₁)).card : ℝ)) := by
  have hLHS_eq := rough_prog_lhs_eq_cop hb hz_ge hq hq_rough (N₂ := N₂) hqN1 w F
  have hdiff_eq : (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (shiftNat b (q * c)) : ℂ) * F (shiftNat b (q * c))) -
      (∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
        (bonfB1 z (Int.natAbs b) R₁ c : ℂ) *
          ((w (shiftNat b (q * c)) : ℂ) * copFilter (Int.natAbs b) F (shiftNat b (q * c)))) =
      ∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
        ((if ∀ p ∈ P1 z (2 * Int.natAbs b), ¬ p ∣ c then
            (w (shiftNat b (q * c)) : ℂ) * copFilter (Int.natAbs b) F (shiftNat b (q * c)) else 0) -
          (bonfB1 z (Int.natAbs b) R₁ c : ℂ) *
            ((w (shiftNat b (q * c)) : ℂ) * copFilter (Int.natAbs b) F (shiftNat b (q * c)))) := by
    rw [hLHS_eq, Finset.sum_filter (s := (Finset.Ioc N₁ N₂).filter Odd), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    by_cases h : ∀ p ∈ P1 z (2 * Int.natAbs b), ¬ p ∣ c
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hdiff_eq]
  refine le_trans ?_ (bonf_sum_count_bound (z := z) (h := Int.natAbs b) (N₁ := N₁) (N₂ := N₂) (R₁ := R₁) hN12 hW)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc =>
    rough_prog_bonf_pt_bound z q N₁ N₂ R₁ hq hN12 hqN1 hW hw_bd F hF1 hc)

private lemma rough_prog_bonf_diff_eq {b : ℤ} (hb : b ≠ 0)
    {z q N₁ N₂ R₁ : ℕ} (hz_ge : max 8 (Int.natAbs b) ≤ z)
    (hq : 1 ≤ q) (hq_rough : ∀ p ∈ q.primeFactors, z < p)
    (hN12 : N₁ ≤ N₂) (hqN1 : Int.natAbs b ≤ q * N₁)
    (w : ℕ → ℝ) (F : ℕ → ℂ) :
    let h := Int.natAbs b
    let S1 := (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let B1 : ℕ → ℝ := fun c => ∑ s ∈ S1, if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0
    let F_cop : ℕ → ℂ := fun u => if u.Coprime h then F u else 0
    let A := shiftNat b (q * N₁)
    let B := shiftNat b (q * N₂)
    (∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
        (B1 c : ℂ) * ((w (shiftNat b (q * c)) : ℂ) * F_cop (shiftNat b (q * c)))) -
      (∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * ∏ p ∈ s, p)),
          (w u : ℂ) * F u) =
      ∑ s ∈ S1, (-1 : ℂ) ^ s.card *
        (((q * ∏ p ∈ s, p).totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * ∏ p ∈ s, p) => χ ≠ 1),
            χ (((-b : ℤ) : ZMod (q * ∏ p ∈ s, p))⁻¹) *
              ∑ u ∈ (Finset.Ioc A B).filter (parityOk b),
                (w u : ℂ) * F_cop u * χ (u : ZMod (q * ∏ p ∈ s, p))) := by
  intro h S1 B1 F_cop A B
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  have hz8 : 8 ≤ z := le_trans (le_max_left 8 h) hz_ge
  have hhz : h ≤ z := le_trans (le_max_right 8 h) hz_ge
  have hq_odd : Odd q := odd_of_isRoughZ (by omega) ⟨hq, hq_rough⟩
  have hqh : q.Coprime h := coprime_of_isRoughZ hh1 hhz ⟨hq, hq_rough⟩
  have hP1_pr : ∀ p ∈ P1 z (2 * h), Nat.Prime p := fun p hp => (mem_P1_two_mul_iff.mp hp).2.2.1
  set C_base := (Finset.Ioc N₁ N₂).filter Odd
  have hswap : (∑ c ∈ C_base, (B1 c : ℂ) * ((w (shiftNat b (q * c)) : ℂ) * F_cop (shiftNat b (q * c)))) =
      ∑ s ∈ S1, (-1 : ℂ) ^ s.card *
        ∑ u ∈ ((Finset.Ioc A B).filter (parityOk b)).filter
            (fun u : ℕ => ((-b : ℤ) : ZMod (q * ∏ p ∈ s, p)) = (u : ZMod (q * ∏ p ∈ s, p))),
          (w u : ℂ) * F_cop u := by
    dsimp only [B1]
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
    have h1 : (∑ c ∈ C_base, ((if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0 : ℝ) : ℂ) *
          ((w (shiftNat b (q * c)) : ℂ) * F_cop (shiftNat b (q * c)))) =
        (-1 : ℂ) ^ s.card * ∑ c ∈ C_base.filter (fun c => (∏ p ∈ s, p) ∣ c),
          (w (shiftNat b (q * c)) : ℂ) * F_cop (shiftNat b (q * c)) := by
      rw [Finset.mul_sum, Finset.sum_filter (s := C_base)]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> push_cast <;> ring
    rw [h1, reindex_prog_signed hq hq_odd hd1 hN12 hqN1 (fun u => (w u : ℂ) * F_cop u)]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  set d := ∏ p ∈ s, p
  have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
  have hdh : d.Coprime h := Nat.Coprime.prod_left fun p hp =>
    (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp (hsP hp)).2.2).2
  have hQ_pos : 0 < q * d := Nat.mul_pos hq hd1
  have : NeZero (q * d) := ⟨hQ_pos.ne'⟩
  have hQb : (q * d).Coprime h := hqh.mul_left hdh
  set U_base := (Finset.Ioc A B).filter (parityOk b)
  have horth_sum : (∑ u ∈ U_base.filter (fun u : ℕ => ((-b : ℤ) : ZMod (q * d)) = (u : ZMod (q * d))), (w u : ℂ) * F_cop u) =
      ((q * d).totient : ℂ)⁻¹ * (∑ u ∈ U_base.filter (fun u => u.Coprime (q * d)), (w u : ℂ) * F_cop u) +
      ((q * d).totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
          χ (((-b : ℤ) : ZMod (q * d))⁻¹) * ∑ u ∈ U_base, (w u : ℂ) * F_cop u * χ (u : ZMod (q * d)) := by
    rw [Finset.sum_filter (s := U_base), Finset.sum_filter (s := U_base)]
    have hrew1 : (∑ u ∈ U_base, if ((-b : ℤ) : ZMod (q * d)) = (u : ZMod (q * d)) then (w u : ℂ) * F_cop u else 0) =
        ∑ u ∈ U_base, (if ((-b : ℤ) : ZMod (q * d)) = (u : ZMod (q * d)) then (1 : ℂ) else 0) * ((w u : ℂ) * F_cop u) :=
      Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hrew1]
    have hsub2 : ∀ u ∈ U_base,
        (if ((-b : ℤ) : ZMod (q * d)) = (u : ZMod (q * d)) then (1 : ℂ) else 0) * ((w u : ℂ) * F_cop u) =
        ((q * d).totient : ℂ)⁻¹ * (if u.Coprime (q * d) then (w u : ℂ) * F_cop u else 0) +
        ((q * d).totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
            χ (((-b : ℤ) : ZMod (q * d))⁻¹) * ((w u : ℂ) * F_cop u * χ (u : ZMod (q * d))) := fun u _ => by
      rw [indicator_modEq_neg_b_decomp hQb u, add_mul]
      congr 1
      · split_ifs <;> ring
      · rw [mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun χ _ => by ring
    rw [Finset.sum_congr rfl hsub2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    congr 2; refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
  have hprinc_eq : (∑ u ∈ U_base.filter (fun u => u.Coprime (q * d)), (w u : ℂ) * F_cop u) =
      ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * d)),
        (w u : ℂ) * F u := by
    have h1 : (∑ u ∈ U_base.filter (fun u => u.Coprime (q * d)), (w u : ℂ) * F_cop u) =
        ∑ u ∈ (U_base.filter (fun u => u.Coprime (q * d))).filter (fun u => u.Coprime h), (w u : ℂ) * F u := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by dsimp only [F_cop]; split_ifs <;> simp
    rw [h1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [U_base, Finset.mem_filter]
    have hiff := parityOk_and_coprime_iff hb u
    tauto
  rw [horth_sum, hprinc_eq, mul_add]
  have hdiv : (-1 : ℂ) ^ s.card * (((q * d).totient : ℂ)⁻¹ *
        ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * d)), (w u : ℂ) * F u) =
      ((-1 : ℂ) ^ s.card / ((q * d).totient : ℂ)) *
        ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * d)), (w u : ℂ) * F u := by
    rw [div_eq_mul_inv]; ring
  rw [hdiv, add_sub_cancel_left]

lemma rough_prog_char_decomp_signed (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (X z q N₁ N₂ R₁ R₂ : ℕ), 2 ≤ X → max 8 (Int.natAbs b) ≤ z →
        1 ≤ q → (∀ p ∈ q.primeFactors, z < p) →
        N₁ ≤ N₂ → Int.natAbs b ≤ q * N₁ → shiftNat b (q * N₂) ≤ X →
      ∀ (J Avoid : Finset ℕ) (Pool : ℕ → Finset ℕ) (P_all : Finset ℕ),
        (∀ j ∈ J ∪ Avoid, Pool j ⊆ P_all) →
        ((Int.natAbs b).primeFactors.filter (fun p => 2 < p) ⊆ P_all) →
        (∀ p ∈ P_all, Nat.Prime p ∧ 2 < p) →
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc (shiftNat b (q * N₁)) (shiftNat b (q * N₂)), 0 ≤ w u ∧ w u ≤ W_max) →
        MonotoneOn w (Finset.Ioc (shiftNat b (q * N₁)) (shiftNat b (q * N₂)) : Set ℕ) →
      let h := Int.natAbs b
      let F_J : ℕ → ℂ := fun u =>
        if (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ∀ p ∈ Pool j, ¬ p ∣ u)
        then multWeight flat z_c u else 0
      let S1 := (P1 z (2 * h)).powerset.filter (fun s => s.card ≤ 2 * R₁)
      let A := shiftNat b (q * N₁)
      let B := shiftNat b (q * N₂)
      ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
          (w (shiftNat b (q * c)) : ℂ) * F_J (shiftNat b (q * c))) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * ∏ p ∈ s, p)),
            (w u : ℂ) * F_J u‖ ≤
        W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1 z (2 * h), (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
          (((P1 z (2 * h)).powersetCard (2 * R₁)).card : ℝ)) +
        (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              (S1.card : ℝ) * ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C * (S1.card : ℝ) * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
  obtain ⟨C_np, hCnp, hAvg⟩ := nonprincipal_avg_avoid_primes_signed_bound hGRH
  refine ⟨C_np, hCnp, fun b hb flat z_c hz X z q N₁ N₂ R₁ R₂ hX hz_ge hq hq_rough hN12 hqN1 hBX
    J Avoid Pool P_all hPool_sub hPbad_sub hPall w W_max hW hw_bd hw_mono => ?_⟩
  intro h F_J S1 A B
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  have hz8 : 8 ≤ z := le_trans (le_max_left 8 h) hz_ge
  have hhz : h ≤ z := le_trans (le_max_right 8 h) hz_ge
  have hqh : q.Coprime h := coprime_of_isRoughZ hh1 hhz ⟨hq, hq_rough⟩
  have hcastA := shiftNat_cast_of_gt hqN1
  have hcastB := shiftNat_cast_of_gt (b := b) (n := q * N₂) (hqN1.trans (Nat.mul_le_mul_left q hN12))
  have hAB : A ≤ B := by
    have : q * N₁ ≤ q * N₂ := Nat.mul_le_mul_left q hN12
    omega
  have hBA_eq : B - A = q * (N₂ - N₁) := by
    have h1 : q * N₁ ≤ q * N₂ := Nat.mul_le_mul_left q hN12
    rw [Nat.mul_sub]; omega
  have hP1_pr : ∀ p ∈ P1 z (2 * h), Nat.Prime p := fun p hp => (mem_P1_two_mul_iff.mp hp).2.2.1
  set P_bad := h.primeFactors.filter (fun p => 2 < p)
  have hFJ1 : ∀ u, ‖F_J u‖ ≤ 1 := fun u => by
    dsimp only [F_J]; split_ifs
    · exact norm_multWeight_le_one hz u
    · simp
  let F_cop : ℕ → ℂ := fun u => if u.Coprime h then F_J u else 0
  let B1 : ℕ → ℝ := fun c => ∑ s ∈ S1, if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0
  let Bonf_c : ℂ := ∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
    (bonfB1 z h R₁ c : ℂ) * ((w (shiftNat b (q * c)) : ℂ) * copFilter h F_J (shiftNat b (q * c)))
  let Princ_sum : ℂ := ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
      ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.Coprime u h ∧ Even (b * (u : ℤ)) ∧ u.Coprime (q * ∏ p ∈ s, p)),
        (w u : ℂ) * F_J u
  have hstep1 : ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (shiftNat b (q * c)) : ℂ) * F_J (shiftNat b (q * c))) - Bonf_c‖ ≤
      W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1 z (2 * h), (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
        (((P1 z (2 * h)).powersetCard (2 * R₁)).card : ℝ)) :=
    rough_prog_bonf_trunc_signed hb hz_ge hq hq_rough hN12 hqN1 hW hw_bd F_J hFJ1
  have hBonf_diff : Bonf_c - Princ_sum =
      ∑ s ∈ S1, (-1 : ℂ) ^ s.card *
        (((q * ∏ p ∈ s, p).totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * ∏ p ∈ s, p) => χ ≠ 1),
            χ (((-b : ℤ) : ZMod (q * ∏ p ∈ s, p))⁻¹) *
              ∑ u ∈ (Finset.Ioc A B).filter (parityOk b),
                (w u : ℂ) * F_cop u * χ (u : ZMod (q * ∏ p ∈ s, p))) := by
    change (∑ c ∈ (Finset.Ioc N₁ N₂).filter Odd,
        (B1 c : ℂ) * ((w (shiftNat b (q * c)) : ℂ) * F_cop (shiftNat b (q * c)))) - Princ_sum = _
    exact rough_prog_bonf_diff_eq hb hz_ge hq hq_rough hN12 hqN1 w F_J
  have hstep2 : ‖Bonf_c - Princ_sum‖ ≤
      (2 : ℝ) ^ J.card *
        (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
            ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
            (S1.card : ℝ) * ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
         C_np * (S1.card : ℝ) * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
           W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
    rw [hBonf_diff]
    refine (norm_sum_le _ _).trans ?_
    have hper_s : ∀ s ∈ S1,
        ‖(-1 : ℂ) ^ s.card *
          (((q * ∏ p ∈ s, p).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * ∏ p ∈ s, p) => χ ≠ 1),
              χ (((-b : ℤ) : ZMod (q * ∏ p ∈ s, p))⁻¹) *
                ∑ u ∈ (Finset.Ioc A B).filter (parityOk b),
                  (w u : ℂ) * F_cop u * χ (u : ZMod (q * ∏ p ∈ s, p)))‖ ≤
        (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
      intro s hs
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hs_card : s.card ≤ 2 * R₁ := (Finset.mem_filter.mp hs).2
      set d := ∏ p ∈ s, p
      have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
      have hdh : d.Coprime h := Nat.Coprime.prod_left fun p hp =>
        (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp (hsP hp)).2.2).2
      have hqd_cop : q.Coprime d := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpr := hP1_pr p (hsP hp)
        have hpz : p ≤ z := (mem_P1_two_mul_iff.mp (hsP hp)).2.1
        refine (hpr.coprime_iff_not_dvd.mpr fun hpq => ?_).symm
        have hgt := hq_rough p (Nat.mem_primeFactors.mpr ⟨hpr, hpq, by omega⟩)
        omega
      have hQ_pos : 0 < q * d := Nat.mul_pos hq hd1
      have : NeZero (q * d) := ⟨hQ_pos.ne'⟩
      have hQb : (q * d).Coprime h := hqh.mul_left hdh
      have hFJ_exp :
          ((q * d).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (((-b : ℤ) : ZMod (q * d))⁻¹) *
                ∑ u ∈ (Finset.Ioc A B).filter (parityOk b),
                  (w u : ℂ) * F_cop u * χ (u : ZMod (q * d)) =
          ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
            (((q * d).totient : ℂ)⁻¹ *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
                χ (((-b : ℤ) : ZMod (q * d))⁻¹) *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => parityOk b u ∧
                      ∀ p ∈ ((J' ∪ Avoid).biUnion Pool) ∪ P_bad, ¬ p ∣ u),
                    (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod (q * d))) := by
        have hinner_u : ∀ χ : DirichletCharacter ℂ (q * d),
            (∑ u ∈ (Finset.Ioc A B).filter (parityOk b), (w u : ℂ) * F_cop u * χ (u : ZMod (q * d))) =
            ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
              ∑ u ∈ (Finset.Ioc A B).filter (fun u => parityOk b u ∧
                  ∀ p ∈ ((J' ∪ Avoid).biUnion Pool) ∪ P_bad, ¬ p ∣ u),
                (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod (q * d)) := by
          intro χ
          have h1 : ∀ u ∈ (Finset.Ioc A B).filter (parityOk b),
              (w u : ℂ) * F_cop u * χ (u : ZMod (q * d)) =
              ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                (if ∀ p ∈ ((J' ∪ Avoid).biUnion Pool) ∪ P_bad, ¬ p ∣ u then
                  (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod (q * d)) else 0) := by
            intro u hu
            have hupar : parityOk b u := (Finset.mem_filter.mp hu).2
            have hcop_bad : u.Coprime h ↔ ∀ p ∈ P_bad, ¬ p ∣ u :=
              coprime_h_iff_avoid_odd_primeFactors hb hupar
            have hF_eq : F_cop u =
                (∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                  (if (∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u) ∧ (∀ p ∈ P_bad, ¬ p ∣ u) then (1 : ℂ) else 0)) *
                multWeight flat z_c u := by
              have h1eq : (if (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ ∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0) =
                  ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                    (if ∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0) := by
                convert phiJ_indicator_expand_C (fun j u => ∃ p ∈ Pool j, p ∣ u) J Avoid u
              have hF_expand : F_J u =
                  (∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                    (if ∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0)) *
                  multWeight flat z_c u := by
                rw [← h1eq]
                dsimp only [F_J]
                have hiff : ((∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ∀ p ∈ Pool j, ¬ p ∣ u)) ↔
                    ((∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u)) :=
                  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj ⟨p, hp, hpu⟩ => h2 j hj p hp hpu⟩,
                   fun ⟨h1, h2⟩ => ⟨h1, fun j hj p hp hpu => h2 j hj ⟨p, hp, hpu⟩⟩⟩
                by_cases hcond : (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u)
                · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, one_mul]
                · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond, zero_mul]
              dsimp only [F_cop]
              by_cases hbad : ∀ p ∈ P_bad, ¬ p ∣ u
              · rw [ite_eq_left (hcop_bad.mpr hbad), hF_expand]
                congr 1
                refine Finset.sum_congr rfl fun J' _ => ?_
                by_cases h1 : ∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u
                · rw [ite_eq_left h1, ite_eq_left ⟨h1, hbad⟩]
                · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
              · rw [ite_eq_right (mt hcop_bad.mp hbad)]
                symm
                rw [mul_eq_zero]; left
                refine Finset.sum_eq_zero fun J' _ => ?_
                have hnf : ¬ ((∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u) ∧ ∀ p ∈ P_bad, ¬ p ∣ u) := fun h => hbad h.2
                rw [ite_eq_right hnf, mul_zero]
            rw [hF_eq, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun J' _ => ?_
            have hav_iff : ((∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u) ∧ ∀ p ∈ P_bad, ¬ p ∣ u) ↔
                (∀ p ∈ ((J' ∪ Avoid).biUnion Pool) ∪ P_bad, ¬ p ∣ u) := by
              constructor
              · rintro ⟨h1, h2⟩ p hp hpu
                rcases Finset.mem_union.mp hp with hp1 | hp2
                · rcases Finset.mem_biUnion.mp hp1 with ⟨j, hj, hpj⟩
                  exact h1 j hj ⟨p, hpj, hpu⟩
                · exact h2 p hp2 hpu
              · intro hall
                exact ⟨fun j hj ⟨p, hpj, hpu⟩ => hall p (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, hpj⟩)) hpu,
                  fun p hp hpu => hall p (Finset.mem_union_right _ hp) hpu⟩
            simp only [hav_iff]; split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun J' _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          congr 2; ext u; simp only [Finset.mem_filter, and_assoc]
        have hstepA : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (((-b : ℤ) : ZMod (q * d))⁻¹) *
                ∑ u ∈ (Finset.Ioc A B).filter (parityOk b), (w u : ℂ) * F_cop u * χ (u : ZMod (q * d)) =
            ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
                χ (((-b : ℤ) : ZMod (q * d))⁻¹) *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => parityOk b u ∧
                      ∀ p ∈ ((J' ∪ Avoid).biUnion Pool) ∪ P_bad, ¬ p ∣ u),
                    (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod (q * d)) := by
          have h1 : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (((-b : ℤ) : ZMod (q * d))⁻¹) *
                ∑ u ∈ (Finset.Ioc A B).filter (parityOk b), (w u : ℂ) * F_cop u * χ (u : ZMod (q * d)) =
              ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                (χ (((-b : ℤ) : ZMod (q * d))⁻¹) *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => parityOk b u ∧
                      ∀ p ∈ ((J' ∪ Avoid).biUnion Pool) ∪ P_bad, ¬ p ∣ u),
                    (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod (q * d))) := fun χ _ => by
            rw [hinner_u χ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J' _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun J' _ => (Finset.mul_sum _ _ _).symm
        rw [hstepA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => by ring
      rw [hFJ_exp]
      refine (norm_sum_le _ _).trans ?_
      have hphi_mul : ((q * d).totient : ℝ) = (q.totient : ℝ) * (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_mul hqd_cop
      have hBA_div : ((B - A : ℕ) : ℝ) / ((q * d).totient : ℝ) =
          ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / (d.totient : ℝ)) := by
        rw [hBA_eq, Nat.cast_mul, hphi_mul]; ring
      have hQ_le : ((q * d : ℕ) : ℝ) ≤ (q : ℝ) * (z : ℝ) ^ (2 * R₁) := by
        rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
        have hd_le : d ≤ z ^ s.card := by
          calc d = ∏ p ∈ s, p := rfl
            _ ≤ ∏ _p ∈ s, z := Finset.prod_le_prod fun p hp => (mem_P1_two_mul_iff.mp (hsP hp)).2.1
            _ = z ^ s.card := Finset.prod_const z
        exact_mod_cast (hd_le.trans (Nat.pow_le_pow_right (by omega) hs_card))
      have hQ_rpow : ((q * d : ℕ) : ℝ) ^ (1 / 1000 : ℝ) ≤ ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
      calc _ ≤ ∑ _J' ∈ J.powerset,
            (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                ((1 : ℝ) / (d.totient : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
                ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
             C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
               W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun J' hJ' => ?_
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            set P' := ((J' ∪ Avoid).biUnion Pool) ∪ P_bad
            have hP'_sub : P' ⊆ P_all := by
              intro p hp
              rcases Finset.mem_union.mp hp with hp1 | hp2
              · rcases Finset.mem_biUnion.mp hp1 with ⟨j, hj, hpj⟩
                have hjU : j ∈ J ∪ Avoid := by
                  rcases Finset.mem_union.mp hj with hj1 | hj2
                  · exact Finset.mem_union_left _ (Finset.mem_powerset.mp hJ' hj1)
                  · exact Finset.mem_union_right _ hj2
                exact hPool_sub j hjU hpj
              · exact hPbad_sub hp2
            have hP'_pr : ∀ p ∈ P', Nat.Prime p ∧ 2 < p := fun p hp => hPall p (hP'_sub hp)
            have havg := hAvg b flat z_c hz X (q * d) hQb hX A B hAB hBX P' hP'_pr R₂ w W_max hW hw_bd hw_mono
            have hS_le : ∑ p ∈ P', (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hP'_sub fun _ _ _ => by positivity
            have hcard1 : ((P'.powersetCard (2 * R₂)).card : ℝ) ≤ ((P_all.powersetCard (2 * R₂)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.powersetCard_mono hP'_sub)
            have hcard2 : ((P'.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) ≤
                ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hP'_sub))
            have hpow_le : (∑ p ∈ P', (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ) ≤
                (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS_le _)
                (Nat.cast_nonneg _)
            refine havg.trans (add_le_add ?_ ?_)
            · rw [hBA_div]
              exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hcard1)
                (by positivity)
            · have h1 : C_np * ((P'.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
                  W_max * (X : ℝ) ^ (7 / 8 : ℝ) ≤
                  C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
                  W_max * (X : ℝ) ^ (7 / 8 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcard2 hCnp.le) hW) (by positivity)
              exact mul_le_mul h1 hQ_rpow (by positivity) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ ∑ s ∈ S1, (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) :=
          Finset.sum_le_sum hper_s
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hpull : ∑ s ∈ S1, ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) =
              ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hpull]; ring
  have htri : (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (shiftNat b (q * c)) : ℂ) * F_J (shiftNat b (q * c))) - Princ_sum =
      ((∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (shiftNat b (q * c)) : ℂ) * F_J (shiftNat b (q * c))) - Bonf_c) + (Bonf_c - Princ_sum) := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add hstep1 hstep2)

end

end KcOmegaWindowPoisson
