import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.TypeIAux
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Brun
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Esymm
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Mert

/-!
# Section 10 Type I two-multiplier moment (Lemma 10.2(ii))

Proves `lemma_10_2_ii`: for `a, b ∈ dset k B Q` with `a ≠ b`,
`∑_{q ∈ Qset Q} Phi(aq + N) * Phi(bq + N) = |Qset Q| * EzM^2 * Vab + O(|Qset Q| * L^(-A))`,
using Brun's truncation, CRT (`ResSet`), GRH prime sums in progressions (`weighted_primeAP_Ioc_grh`),
and `Bp_close_EzM`.
-/

namespace KcShiftSec10

open scoped BigOperators
open Finset Filter KcShiftP71 KcShiftP71.TypeI

noncomputable def Tset (z U : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊U ^ 2⌋₊).filter (fun t => Rz z t = 1)

noncomputable def kappa (z U : ℝ) (t n : ℕ) : ℝ :=
  (if t ≤ ⌊U⌋₊ then nuz z t * (Real.log (n : ℝ) - Real.log (t : ℝ)) else 0) -
    ∑ d ∈ t.divisors,
      if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d)
      else 0

lemma Phi_eq_Rz_mul_sum_kappa (z U : ℝ) (hU : 1 ≤ U) (n : ℕ) (hn : 1 ≤ n) :
    Phi z U U n = Rz z n * ∑ t ∈ Tset z U, if t ∣ n then kappa z U t n else 0 := by
  have hU_sq : ⌊U⌋₊ ≤ ⌊U ^ 2⌋₊ := Nat.floor_mono (by nlinarith)
  have hRz_id : ∀ t : ℕ, t ∣ n → Rz z t * Rz z (n / t) = Rz z n := by
    intro t ht
    have ht0 : t ≠ 0 := fun h0 => by subst h0; simp at ht; omega
    have hq0 : n / t ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (by omega) ht) (Nat.pos_of_ne_zero ht0); omega
    have hmul := KcShiftP71.rz_mul z ht0 hq0
    rw [Nat.mul_div_cancel' ht] at hmul
    exact hmul.symm
  have hRz_sq : ∀ t : ℕ, t ∣ n → Rz z n = Rz z n * Rz z t := by
    intro t ht
    rw [← hRz_id t ht]
    have h1 := KcShiftP71.rz_mul_self z t
    calc Rz z t * Rz z (n / t) = (Rz z t * Rz z t) * Rz z (n / t) := by rw [h1]
      _ = (Rz z t * Rz z (n / t)) * Rz z t := by ring
  -- Split into first and second parts
  have hpart1 : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
      (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) =
      Rz z n * ∑ t ∈ Tset z U,
        if t ∣ n then (if t ≤ ⌊U⌋₊ then nuz z t * (Real.log (n : ℝ) - Real.log (t : ℝ)) else 0) else 0 := by
    rw [Finset.mul_sum]
    have hsub : (Finset.Icc 1 ⌊U⌋₊).filter (fun t => Rz z t = 1) ⊆ Tset z U := by
      intro t ht; simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨ht.1.1, le_trans ht.1.2 hU_sq⟩, ht.2⟩
    have hlhs : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
        (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) =
        ∑ t ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun t => Rz z t = 1),
          Rz z n * (if t ∣ n then nuz z t * (Real.log (n : ℝ) - Real.log (t : ℝ)) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      by_cases hd : t ∣ n
      · have hlog : Real.log ((n / t : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (t : ℝ) := by
          have hdiv : ((n / t : ℕ) : ℝ) = (n : ℝ) / (t : ℝ) :=
            Nat.cast_div hd (by exact_mod_cast (show t ≠ 0 by omega))
          rw [hdiv, Real.log_div (by exact_mod_cast (show n ≠ 0 by omega)) (by exact_mod_cast (show t ≠ 0 by omega))]
        by_cases hr : Rz z t = 1
        · rw [if_pos hd, if_pos hr, if_pos hd, hlog]
          unfold nuz
          have := hRz_id t hd
          rw [hr, one_mul] at this
          rw [hr, mul_one, this]; ring
        · have hr0 : Rz z t = 0 := by unfold Rz at hr ⊢; split_ifs at hr ⊢ <;> tauto
          rw [if_pos hd, if_neg hr]; unfold nuz; rw [hr0, mul_zero, zero_mul]
      · rw [if_neg hd, if_neg hd, mul_zero, ite_self]
    rw [hlhs]
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htU : t ≤ ⌊U⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
      split_ifs <;> simp [htU]
    · intro t ht hnot
      have hgt : ¬ t ≤ ⌊U⌋₊ := by
        intro hle; apply hnot
        simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        exact ⟨⟨ht.1.1, hle⟩, ht.2⟩
      split_ifs <;> simp [hgt]
  have hpart2 : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
      (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0) =
      Rz z n * ∑ t ∈ Tset z U,
        if t ∣ n then
          ∑ d ∈ t.divisors, if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0
        else 0 := by
    rw [Finset.mul_sum]
    have hprod : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
        (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
          Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0) =
        ∑ p ∈ (Finset.Icc 1 ⌊U⌋₊ ×ˢ Finset.Icc 1 ⌊U⌋₊).filter (fun p => Rz z (p.1 * p.2) = 1 ∧ p.1 * p.2 ∣ n),
          Rz z n * ((ArithmeticFunction.moebius p.1 : ℝ) * ArithmeticFunction.vonMangoldt p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hd : d * ℓ ∣ n
      · by_cases hr : Rz z (d * ℓ) = 1
        · rw [if_pos hd, if_pos ⟨hr, hd⟩]
          have hmul := hRz_id (d * ℓ) hd
          calc (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
                Rz z (d * ℓ) * Rz z (n / (d * ℓ))
              = (Rz z (d * ℓ) * Rz z (n / (d * ℓ))) *
                ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ) := by ring
            _ = Rz z n * ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ) := by rw [hmul]
        · have hr0 : Rz z (d * ℓ) = 0 := by unfold Rz at hr ⊢; split_ifs at hr ⊢ <;> tauto
          rw [if_pos hd, if_neg (fun h => hr h.1), hr0, mul_zero, zero_mul]
      · rw [if_neg hd, if_neg (fun h => hd h.2)]
    rw [hprod]
    have hrhs_sig : ∑ t ∈ Tset z U, Rz z n * (if t ∣ n then
          ∑ d ∈ t.divisors, if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0
        else 0) =
        ∑ x ∈ (Tset z U).filter (fun t => t ∣ n) |>.sigma (fun t =>
            t.divisors.filter (fun d => d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊)),
          Rz z n * ((ArithmeticFunction.moebius x.2 : ℝ) * ArithmeticFunction.vonMangoldt (x.1 / x.2)) := by
      rw [Finset.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hd : t ∣ n
      · rw [if_pos hd, if_pos hd, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      · rw [if_neg hd, if_neg hd, mul_zero]
    rw [hrhs_sig]
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun x => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_sigma, Tset, Nat.mem_divisors] at hp ⊢
      have hdR : (p.1 : ℝ) ≤ U := le_trans (by exact_mod_cast hp.1.1.2) (Nat.floor_le (by linarith))
      have hℓR : (p.2 : ℝ) ≤ U := le_trans (by exact_mod_cast hp.1.2.2) (Nat.floor_le (by linarith))
      have hmul_le : p.1 * p.2 ≤ ⌊U ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      have hdiv_eq : p.1 * p.2 / p.1 = p.2 := Nat.mul_div_cancel_left p.2 (by omega)
      exact ⟨⟨⟨⟨by nlinarith, hmul_le⟩, hp.2.1⟩, hp.2.2⟩, ⟨⟨dvd_mul_right p.1 p.2, by nlinarith⟩,
        hp.1.1.2, by rw [hdiv_eq]; exact hp.1.2.2⟩⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Tset, Finset.mem_Icc,
        Nat.mem_divisors, Finset.mem_product] at hx ⊢
      have hd1 : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hx; omega
      have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2.1.1) hd1
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hx.2.1.1
      exact ⟨⟨⟨hd1, hx.2.2.1⟩, ⟨hq1, hx.2.2.2⟩⟩, by rw [hmul]; exact hx.1.1.2, by rw [hmul]; exact hx.1.2⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Prod.ext rfl (Nat.mul_div_cancel_left p.2 (by omega))
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      exact Sigma.ext (Nat.mul_div_cancel' hx.2.1.1) (heq_of_eq rfl)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Nat.mul_div_cancel_left p.2 (by omega)]
  unfold Phi
  rw [hpart1, hpart2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold kappa; split_ifs <;> ring

lemma sum_kappa_div_totient_eq_Bp (z U : ℝ) (hU : 1 ≤ U) (n : ℕ) :
    ∑ t ∈ Tset z U, kappa z U t n / (t.totient : ℝ) = Bp z U n := by
  have hU_sq : ⌊U⌋₊ ≤ ⌊U ^ 2⌋₊ := Nat.floor_mono (by nlinarith)
  have h1 : ∑ t ∈ Tset z U,
      (if t ≤ ⌊U⌋₊ then nuz z t * (Real.log (n : ℝ) - Real.log (t : ℝ)) else 0) / (t.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, nuz z d / (d.totient : ℝ) * (Real.log (n : ℝ) - Real.log (d : ℝ)) := by
    have hsub : (Finset.Icc 1 ⌊U⌋₊).filter (fun t => Rz z t = 1) ⊆ Tset z U := by
      intro t ht; simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨ht.1.1, le_trans ht.1.2 hU_sq⟩, ht.2⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htU : t ≤ ⌊U⌋₊ := (Finset.mem_Icc.mp ht).2
      by_cases hr : Rz z t = 1
      · rw [if_pos hr, if_pos htU]; ring
      · have hr0 : Rz z t = 0 := by unfold Rz at hr ⊢; split_ifs at hr ⊢ <;> tauto
        rw [if_neg hr]; unfold nuz; rw [hr0, mul_zero, zero_div, zero_mul]
    · intro t ht hnot
      have hgt : ¬ t ≤ ⌊U⌋₊ := fun hle => hnot (by
        simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        exact ⟨⟨ht.1.1, hle⟩, ht.2⟩)
      rw [if_neg hgt, zero_div]
  have h2 : ∑ t ∈ Tset z U,
      (∑ d ∈ t.divisors, if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0) /
        (t.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) /
          ((d * ℓ).totient : ℝ) := by
    have hlhs : ∑ t ∈ Tset z U,
        (∑ d ∈ t.divisors, if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0) /
          (t.totient : ℝ) =
        ∑ x ∈ (Tset z U).sigma (fun t => t.divisors.filter (fun d => d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊)),
          (ArithmeticFunction.moebius x.2 : ℝ) * ArithmeticFunction.vonMangoldt (x.1 / x.2) /
            (x.1.totient : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    have hrhs : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) /
          ((d * ℓ).totient : ℝ) =
        ∑ p ∈ (Finset.Icc 1 ⌊U⌋₊ ×ˢ Finset.Icc 1 ⌊U⌋₊).filter (fun p => Rz z (p.1 * p.2) = 1),
          (ArithmeticFunction.moebius p.1 : ℝ) * ArithmeticFunction.vonMangoldt p.2 /
            ((p.1 * p.2).totient : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hr : Rz z (d * ℓ) = 1
      · rw [if_pos hr, hr, mul_one]
      · have hr0 : Rz z (d * ℓ) = 0 := by unfold Rz at hr ⊢; split_ifs at hr ⊢ <;> tauto
        rw [if_neg hr, hr0, mul_zero, zero_div]
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun x => (x.2, x.1 / x.2)) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Tset, Finset.mem_Icc,
        Nat.mem_divisors, Finset.mem_product] at hx ⊢
      have hd1 : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hx; omega
      have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2.1.1) hd1
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hx.2.1.1
      exact ⟨⟨⟨hd1, hx.2.2.1⟩, ⟨hq1, hx.2.2.2⟩⟩, by rw [hmul]; exact hx.1.2⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_sigma, Tset, Nat.mem_divisors] at hp ⊢
      have hdR : (p.1 : ℝ) ≤ U := le_trans (by exact_mod_cast hp.1.1.2) (Nat.floor_le (by linarith))
      have hℓR : (p.2 : ℝ) ≤ U := le_trans (by exact_mod_cast hp.1.2.2) (Nat.floor_le (by linarith))
      have hmul_le : p.1 * p.2 ≤ ⌊U ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      have hdiv_eq : p.1 * p.2 / p.1 = p.2 := Nat.mul_div_cancel_left p.2 (by omega)
      exact ⟨⟨⟨by nlinarith, hmul_le⟩, hp.2⟩, ⟨⟨dvd_mul_right p.1 p.2, by nlinarith⟩,
        hp.1.1.2, by rw [hdiv_eq]; exact hp.1.2.2⟩⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      exact Sigma.ext (Nat.mul_div_cancel' hx.2.1.1) (heq_of_eq rfl)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Prod.ext rfl (Nat.mul_div_cancel_left p.2 (by omega))
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      rw [Nat.mul_div_cancel' hx.2.1.1]
  unfold kappa Bp
  simp_rw [sub_div]
  rw [Finset.sum_sub_distrib, h1, h2]

lemma abs_kappa_le (z U x : ℝ) (hU : 1 ≤ U) (hx : 3 ≤ x) (hU2x : U ^ 2 ≤ x)
    (t n : ℕ) (ht : t ∈ Tset z U) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    |kappa z U t n| ≤ 2 * Real.log x := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  have ht2 : t ≤ ⌊U ^ 2⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  have ht_le_x : (t : ℝ) ≤ x := le_trans (le_trans (by exact_mod_cast ht2) (Nat.floor_le (by positivity))) hU2x
  have hlogt0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht1)
  have hlogt_le : Real.log (t : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) ht_le_x
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hnx
  have h1 : |(if t ≤ ⌊U⌋₊ then nuz z t * (Real.log (n : ℝ) - Real.log (t : ℝ)) else 0)| ≤ Real.log x := by
    split_ifs
    · rw [abs_mul]
      have hnu : |nuz z t| ≤ 1 := by
        unfold nuz Rz; split_ifs
        · rw [mul_one]; exact_mod_cast abs_moebius_int_le_one t
        · norm_num
      have hdiff : |Real.log (n : ℝ) - Real.log (t : ℝ)| ≤ Real.log x := by
        rw [abs_le]; constructor <;> linarith
      calc |nuz z t| * |Real.log (n : ℝ) - Real.log (t : ℝ)| ≤ 1 * Real.log x := by gcongr
        _ = Real.log x := one_mul _
    · rw [abs_zero]; exact Real.log_nonneg (by linarith)
  have h2 : |∑ d ∈ t.divisors, if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0| ≤ Real.log x := by
    calc _ ≤ ∑ d ∈ t.divisors, |(if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ t.divisors, ArithmeticFunction.vonMangoldt (t / d) := by
            refine Finset.sum_le_sum fun d _ => ?_
            split_ifs
            · rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
                exact_mod_cast abs_moebius_int_le_one d
              calc _ ≤ 1 * ArithmeticFunction.vonMangoldt (t / d) :=
                    mul_le_mul_of_nonneg_right hmu ArithmeticFunction.vonMangoldt_nonneg
                _ = _ := one_mul _
            · rw [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ d ∈ t.divisors, ArithmeticFunction.vonMangoldt d := by
            refine Finset.sum_nbij' (fun d => t / d) (fun d => t / d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
            · intro d hd
              rw [Nat.mem_divisors] at hd ⊢
              exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
            · intro d hd
              rw [Nat.mem_divisors] at hd ⊢
              exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
            · intro d hd
              rw [Nat.mem_divisors] at hd
              exact Nat.div_div_self hd.1 hd.2
            · intro d hd
              rw [Nat.mem_divisors] at hd
              exact Nat.div_div_self hd.1 hd.2
      _ = Real.log (t : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log x := hlogt_le
  unfold kappa
  exact (abs_sub _ _).trans (by linarith)

lemma abs_kappa_sub_le (z U : ℝ) (t n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (h12 : n₁ ≤ n₂) :
    |kappa z U t n₂ - kappa z U t n₁| ≤ Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ) := by
  have hlog : 0 ≤ Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ) := by
    have := Real.log_le_log (show (0 : ℝ) < (n₁ : ℝ) by exact_mod_cast (show 0 < n₁ by omega))
      (show (n₁ : ℝ) ≤ (n₂ : ℝ) by exact_mod_cast h12)
    linarith
  unfold kappa
  split_ifs
  · have hdiff : nuz z t * (Real.log (n₂ : ℝ) - Real.log (t : ℝ)) -
        (∑ d ∈ t.divisors, if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0) -
        (nuz z t * (Real.log (n₁ : ℝ) - Real.log (t : ℝ)) -
        (∑ d ∈ t.divisors, if d ≤ ⌊U⌋₊ ∧ t / d ≤ ⌊U⌋₊ then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (t / d) else 0)) =
        nuz z t * (Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ)) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hlog]
    have hnu : |nuz z t| ≤ 1 := by
      unfold nuz Rz; split_ifs
      · rw [mul_one]; exact_mod_cast abs_moebius_int_le_one t
      · norm_num
    calc |nuz z t| * (Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ)) ≤ 1 * (Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hnu hlog
      _ = Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ) := one_mul _
  · simp [hlog]

/-- For rough `t ≤ x` (`z ≥ 4 * log x + 4`), `t / φ(t) ≤ 2`, i.e., `1 / φ(t) ≤ 2 / t`. -/
lemma inv_totient_le_two_div_of_rough {z x : ℝ} (hx : 3 ≤ x) (hz : 4 * Real.log x + 4 ≤ z)
    {t : ℕ} (ht1 : 1 ≤ t) (htx : (t : ℝ) ≤ x) (hrz : Rz z t = 1) :
    (1 : ℝ) / (t.totient : ℝ) ≤ 2 / (t : ℝ) := by
  have hrough : t = 1 ∨ z < (t.minFac : ℝ) := by
    unfold Rz at hrz; split_ifs at hrz with h; exact h; norm_num at hrz
  rcases hrough with rfl | hgt
  · norm_num
  · have hω_le : (t.primeFactors.card : ℝ) ≤ 2 * Real.log x := by
      have h2pow : 2 ^ t.primeFactors.card ≤ t := by
        have h1 : ∏ p ∈ t.primeFactors, 2 ≤ ∏ p ∈ t.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        rw [Finset.prod_const] at h1
        exact le_trans h1 (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd t))
      have h2R : (2 : ℝ) ^ t.primeFactors.card ≤ x := le_trans (by exact_mod_cast h2pow) htx
      have hlog := Real.log_le_log (by positivity) h2R
      rw [Real.log_pow] at hlog
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          have he1 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
      nlinarith
    have hphi_eq : (t.totient : ℝ) = (t : ℝ) * ∏ p ∈ t.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hQ := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors t)
      push_cast at hQ
      rw [hQ]
      congr 1
      refine Finset.prod_congr rfl fun p _ => by rw [one_div]
    have hprod_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ t.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hz0 : 0 < z := by have := Real.log_nonneg (by linarith : 1 ≤ x); linarith
      have hfac : ∀ p ∈ t.primeFactors, 1 - 1 / z ≤ 1 - (1 : ℝ) / (p : ℝ) := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hmf : t.minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le (Nat.dvd_of_mem_primeFactors hp)
        have hzp : z < (p : ℝ) := lt_of_lt_of_le hgt (by exact_mod_cast hmf)
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / z := one_div_le_one_div_of_le hz0 hzp.le
        linarith
      have h1z0 : 0 ≤ 1 - 1 / z := by
        have : 1 / z ≤ 1 := by rw [div_le_one hz0]; linarith [Real.log_nonneg (by linarith : 1 ≤ x)]
        linarith
      have hprod1 : (1 - 1 / z) ^ t.primeFactors.card ≤ ∏ p ∈ t.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => h1z0) hfac
      have hbern : 1 - (t.primeFactors.card : ℝ) * (1 / z) ≤ (1 - 1 / z) ^ t.primeFactors.card := by
        have h := one_add_mul_le_pow (a := -(1 / z)) (by linarith : (-2 : ℝ) ≤ -(1 / z)) t.primeFactors.card
        simpa [sub_eq_add_neg, mul_neg] using h
      have hωz : (t.primeFactors.card : ℝ) * (1 / z) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hz0]; linarith
      linarith
    have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hphi_ge : (t : ℝ) / 2 ≤ (t.totient : ℝ) := by rw [hphi_eq]; nlinarith
    have hphi0 : (0 : ℝ) < (t.totient : ℝ) := by linarith
    rw [div_le_div_iff₀ hphi0 ht0]
    linarith

/-- Brun tail for `nuabMul / totient` via `Esymm.sum_divisors_omega_le` and `Real.pow_div_factorial_le_exp`. -/
lemma brun_tail_nuab {z : ℝ} (hz : 2 ≤ z) {N : ℤ} (hNe : Even N) {a b : ℕ}
    (hcop : Nat.Coprime (a * b) N.natAbs) (Cm : ℝ)
    (hMert : ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (Real.log z) + Cm)
    (R : ℕ) :
    let F : ℕ → ℝ := fun e => (nuabMul N a b e : ℝ) / (e.totient : ℝ)
    (∑ e ∈ (Piab z N a b).divisors.filter (fun e => e.primeFactors.card = R + 1), F e ≤
      Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (1 / 4 : ℝ) ^ (R + 1)) ∧
    (|Vab z N a b - ∑ e ∈ (Piab z N a b).divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * F e| ≤
      2 * Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (1 / 4 : ℝ) ^ (R + 1)) := by
  intro F
  set g := Piab z N a b
  have hg_sq : Squarefree g := squarefree_Piab z N a b
  have hg_pos : 0 < g := Piab_pos z N a b
  have hF_mult : ∀ s ⊆ g.primeFactors, F (∏ p ∈ s, p) = ∏ p ∈ s, F p := by
    intro s hs
    have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
    have hsq_s : Squarefree (∏ p ∈ s, p) := by
      have hd : ∏ p ∈ s, p ∣ g := by
        have : ∏ p ∈ s, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset s g.primeFactors id hs
        rwa [Nat.prod_primeFactors_of_squarefree hg_sq] at this
      exact hg_sq.squarefree_of_dvd hd
    have hpf_s : (∏ p ∈ s, p).primeFactors = s := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p t hp ih =>
        rw [Finset.prod_insert hp] at hsq_s ⊢
        have hpp := hspr p (Finset.mem_insert_self p t)
        have hne : ∏ q ∈ t, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
          (hspr q (Finset.mem_insert_of_mem hq)).ne_zero
        rw [Nat.primeFactors_mul hpp.ne_zero hne, hpp.primeFactors, Finset.singleton_union]
        congr 1
        exact ih (Finset.Subset.trans (Finset.subset_insert p t) hs)
          (fun q hq => hspr q (Finset.mem_insert_of_mem hq))
          (hsq_s.squarefree_of_dvd (dvd_mul_left _ _))
    have htot : ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p.totient : ℕ) : ℝ) := by
      have h1 : (∏ p ∈ s, p).totient = ∏ p ∈ s, p.totient := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p t hp ih =>
          rw [Finset.prod_insert hp] at hsq_s ⊢
          rw [Finset.prod_insert hp]
          have hcop_pt : Nat.Coprime p (∏ q ∈ t, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (hspr p (Finset.mem_insert_self p t))
                (hspr q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
          rw [Nat.totient_mul hcop_pt,
            ih (Finset.Subset.trans (Finset.subset_insert p t) hs)
              (fun q hq => hspr q (Finset.mem_insert_of_mem hq))
              (hsq_s.squarefree_of_dvd (dvd_mul_left _ _))
              (by
                have hpp := hspr p (Finset.mem_insert_self p t)
                have hne : ∏ q ∈ t, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
                  (hspr q (Finset.mem_insert_of_mem hq)).ne_zero
                have := hpf_s
                rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hne,
                  hpp.primeFactors, Finset.singleton_union] at this
                ext q
                have hmem := Finset.ext_iff.mp this q
                simp only [Finset.mem_insert] at hmem
                constructor
                · intro hq; rcases hmem.mp (Or.inr hq) with rfl | hqt
                  · exfalso
                    have hpd := Nat.dvd_of_mem_primeFactors hq
                    have hgcd := Nat.dvd_gcd dvd_rfl hpd
                    rw [hcop_pt.gcd_eq_one] at hgcd
                    exact hpp.one_lt.ne' (Nat.dvd_one.mp hgcd)
                  · exact hqt
                · intro hq
                  have hne_qp : q ≠ p := fun h => hp (h ▸ hq)
                  rcases hmem.mpr (Or.inr hq) with rfl | hqt
                  · exact absurd rfl hne_qp
                  · exact hqt)]
      exact_mod_cast h1
    dsimp only [F]; unfold nuabMul
    rw [hpf_s, htot, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(hspr p hp).primeFactors, Finset.prod_singleton]
  have hF0 : ∀ p ∈ g.primeFactors, 0 ≤ F p := fun p _ => by dsimp only [F]; positivity
  -- Sum S := ∑_{p ∈ g.primeFactors} F p ≤ 2 * (log log z + Cm)
  set S := ∑ p ∈ g.primeFactors, F p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hF0
  have hS_le : S ≤ 2 * (Real.log (Real.log z) + Cm) := by
    have hsub : g.primeFactors ⊆ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hle := ((prime_dvd_Piab_iff z (by linarith) N a b p hpr).mp hd).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor hle⟩, hpr⟩
    calc S ≤ ∑ p ∈ g.primeFactors, 2 * ((1 : ℝ) / ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          dsimp only [F]; unfold nuabMul
          rw [hpr.primeFactors, Finset.prod_singleton, Nat.totient_prime hpr,
            Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
          have h2 : (nuab N a b p : ℝ) ≤ 2 := by exact_mod_cast nuab_le_two hcop hpr
          have hden : 0 < (p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
            linarith
          calc (nuab N a b p : ℝ) / ((p : ℝ) - 1) ≤ 2 / ((p : ℝ) - 1) :=
                div_le_div_of_nonneg_right h2 hden.le
            _ = 2 * ((1 : ℝ) / ((p : ℝ) - 1)) := by ring
      _ = 2 * ∑ p ∈ g.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := (Finset.mul_sum ..).symm
      _ ≤ 2 * ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
            have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
            have : 0 < (p : ℝ) - 1 := by linarith
            positivity
      _ ≤ 2 * (Real.log (Real.log z) + Cm) := mul_le_mul_of_nonneg_left hMert (by norm_num)
  have hlevel : ∀ m : ℕ,
      ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card = m), F e ≤
        Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (1 / 4 : ℝ) ^ m := by
    intro m
    have h1 := KcShiftP71.TypeI.sum_divisors_omega_le hg_sq F hF_mult hF0 m
    have h2 : S ^ m / (m.factorial : ℝ) = (1 / 4 : ℝ) ^ m * ((4 * S) ^ m / (m.factorial : ℝ)) := by
      rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow]; norm_num
    have h3 : (4 * S) ^ m / (m.factorial : ℝ) ≤ Real.exp (4 * S) :=
      Real.pow_div_factorial_le_exp (4 * S) (by linarith) m
    have h4 : Real.exp (4 * S) ≤ Real.exp (8 * Real.log (Real.log z) + 8 * Cm) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card = m), F e
        ≤ S ^ m / (m.factorial : ℝ) := h1
      _ = (1 / 4 : ℝ) ^ m * ((4 * S) ^ m / (m.factorial : ℝ)) := h2
      _ ≤ (1 / 4 : ℝ) ^ m * Real.exp (8 * Real.log (Real.log z) + 8 * Cm) :=
          mul_le_mul_of_nonneg_left (le_trans h3 h4) (by positivity)
      _ = Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (1 / 4 : ℝ) ^ m := by ring
  refine ⟨hlevel (R + 1), ?_⟩
  -- Vab z N a b = ∑_{e ∣ g} μ(e) * F e
  have hVab_eq : Vab z N a b = ∑ e ∈ g.divisors, (ArithmeticFunction.moebius e : ℝ) * F e := by
    have hVab_prod : Vab z N a b = ∏ p ∈ g.primeFactors, (1 - F p) := by
      unfold Vab
      have hsub : g.primeFactors ⊆ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hle := ((prime_dvd_Piab_iff z (by linarith) N a b p hpr).mp (Nat.dvd_of_mem_primeFactors hp)).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor hle⟩, hpr⟩
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        dsimp only [F]; unfold nuabMul
        rw [hpr.primeFactors, Finset.prod_singleton, Nat.totient_prime hpr,
          Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
      · intro p hp hnot
        have hpr := (Finset.mem_filter.mp hp).2
        have hle : (p : ℝ) ≤ z :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith))
        have hnu0 : nuab N a b p = 0 := by
          by_contra hne
          apply hnot
          exact Nat.mem_primeFactors.mpr ⟨hpr,
            (prime_dvd_Piab_iff z (by linarith) N a b p hpr).mpr ⟨hle, by omega⟩, hg_pos.ne'⟩
        simp [hnu0]
    rw [hVab_prod, KcShiftP71.TypeI.sum_divisors_eq_sum_powerset hg_sq]
    have hpow_expand : ∏ p ∈ g.primeFactors, (1 - F p) =
        ∑ s ∈ g.primeFactors.powerset, ∏ p ∈ s, (-F p) := by
      have := Finset.prod_one_add (s := g.primeFactors) (f := fun p => -F p)
      simpa only [← sub_eq_add_neg] using this
    rw [hpow_expand]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_powerset.mp hs
    rw [KcShiftP71.TypeI.moebius_prod_of_subset hs', hF_mult s hs']
    have hneg : ∏ p ∈ s, (-F p) = (-1 : ℝ) ^ s.card * ∏ p ∈ s, F p := by
      have : ∀ p ∈ s, -F p = (-1 : ℝ) * F p := fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hneg]; push_cast; rfl
  rw [hVab_eq]
  have hsub_sum : (∑ e ∈ g.divisors, (ArithmeticFunction.moebius e : ℝ) * F e) -
      (∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * F e) =
      ∑ e ∈ g.divisors.filter (fun e => R < e.primeFactors.card),
        (ArithmeticFunction.moebius e : ℝ) * F e := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not g.divisors
      (fun e => e.primeFactors.card ≤ R) (fun e => (ArithmeticFunction.moebius e : ℝ) * F e)).symm
    have hfilt : g.divisors.filter (fun e => ¬ e.primeFactors.card ≤ R) =
        g.divisors.filter (fun e => R < e.primeFactors.card) := by
      ext e; simp only [Finset.mem_filter, not_le]
    rw [hfilt] at hsplit; linarith
  rw [hsub_sum]
  have habs_le : |∑ e ∈ g.divisors.filter (fun e => R < e.primeFactors.card),
        (ArithmeticFunction.moebius e : ℝ) * F e| ≤
      ∑ m ∈ Finset.Icc (R + 1) g.primeFactors.card,
        ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card = m), F e := by
    have htri : |∑ e ∈ g.divisors.filter (fun e => R < e.primeFactors.card),
          (ArithmeticFunction.moebius e : ℝ) * F e| ≤
        ∑ e ∈ g.divisors.filter (fun e => R < e.primeFactors.card), F e := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
        exact_mod_cast abs_moebius_int_le_one e
      have hFnn : 0 ≤ F e := by dsimp only [F]; positivity
      rw [abs_of_nonneg hFnn]
      calc _ ≤ 1 * F e := mul_le_mul_of_nonneg_right hmu hFnn
        _ = F e := one_mul _
    refine le_trans htri (le_of_eq ?_)
    have hpart : g.divisors.filter (fun e => R < e.primeFactors.card) =
        (Finset.Icc (R + 1) g.primeFactors.card).biUnion
          (fun m => g.divisors.filter (fun e => e.primeFactors.card = m)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro ⟨he, hgt⟩
        have hle : e.primeFactors.card ≤ g.primeFactors.card :=
          Finset.card_le_card (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) hg_pos.ne')
        exact ⟨e.primeFactors.card, ⟨by omega, hle⟩, he, rfl⟩
      · rintro ⟨m, ⟨hm1, _⟩, he, rfl⟩
        exact ⟨he, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hgeom : ∑ m ∈ Finset.Icc (R + 1) g.primeFactors.card, (1 / 4 : ℝ) ^ m ≤
      2 * (1 / 4 : ℝ) ^ (R + 1) := by
    by_cases hle : R + 1 ≤ g.primeFactors.card
    · set K := g.primeFactors.card - (R + 1)
      have hsum_eq : ∑ m ∈ Finset.Icc (R + 1) g.primeFactors.card, (1 / 4 : ℝ) ^ m =
          (1 / 4 : ℝ) ^ (R + 1) * ∑ j ∈ Finset.range (K + 1), (1 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun m => m - (R + 1)) (fun j => j + (R + 1)) ?_ ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro m hm; rw [Finset.mem_Icc] at hm; omega
        · intro j _; omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          rw [← pow_add, show R + 1 + (m - (R + 1)) = m by omega]
      rw [hsum_eq, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hbd : ((1 / 4 : ℝ) ^ (K + 1) - 1) / ((1 / 4 : ℝ) - 1) ≤ 2 := by
        have hpos : 0 ≤ (1 / 4 : ℝ) ^ (K + 1) := by positivity
        linarith [show ((1 / 4 : ℝ) ^ (K + 1) - 1) / ((1 / 4 : ℝ) - 1) =
          (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K + 1)) by ring]
      calc (1 / 4 : ℝ) ^ (R + 1) * (((1 / 4 : ℝ) ^ (K + 1) - 1) / ((1 / 4 : ℝ) - 1))
          ≤ (1 / 4 : ℝ) ^ (R + 1) * 2 := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 2 * (1 / 4 : ℝ) ^ (R + 1) := by ring
    · have hemp : Finset.Icc (R + 1) g.primeFactors.card = ∅ :=
        Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
  calc |∑ e ∈ g.divisors.filter (fun e => R < e.primeFactors.card),
          (ArithmeticFunction.moebius e : ℝ) * F e|
      ≤ ∑ m ∈ Finset.Icc (R + 1) g.primeFactors.card,
          Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (1 / 4 : ℝ) ^ m :=
        le_trans habs_le (Finset.sum_le_sum fun m _ => hlevel m)
    _ = Real.exp (8 * Real.log (Real.log z) + 8 * Cm) *
          ∑ m ∈ Finset.Icc (R + 1) g.primeFactors.card, (1 / 4 : ℝ) ^ m := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (2 * (1 / 4 : ℝ) ^ (R + 1)) :=
        mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = 2 * Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (1 / 4 : ℝ) ^ (R + 1) := by ring

lemma card_Ioc_mod_le {A B m u : ℕ} (hm : 1 ≤ m) :
    (((Finset.Ioc A B).filter (fun q => q % m = u % m)).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) / (m : ℝ) + 1 := by
  set S := (Finset.Ioc A B).filter (fun q => q % m = u % m)
  by_cases hcard0 : S.card = 0
  · rw [hcard0, Nat.cast_zero]; positivity
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set q0 := S.min' hne
    have hq0 : q0 ∈ S := Finset.min'_mem S hne
    have hq0_Ioc : A < q0 ∧ q0 ≤ B := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq0).1
    have hq0_mod : q0 % m = u % m := (Finset.mem_filter.mp hq0).2
    have hcard : S.card ≤ (B - A) / m + 1 := by
      have himg : S.image (fun q => (q - q0) / m) ⊆ Finset.range ((B - A) / m + 1) := by
        intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        have hq_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        rw [Finset.mem_range]
        have hle : q - q0 ≤ B - A := by omega
        have := Nat.div_le_div_right (c := m) hle
        omega
      have hinj : Set.InjOn (fun q => (q - q0) / m) (S : Set ℕ) := by
        intro q₁ h1 q₂ h2 heq
        have hle1 : q0 ≤ q₁ := Finset.min'_le S q₁ h1
        have hle2 : q0 ≤ q₂ := Finset.min'_le S q₂ h2
        have hm1 : q₁ % m = q0 % m := ((Finset.mem_filter.mp h1).2).trans hq0_mod.symm
        have hm2 : q₂ % m = q0 % m := ((Finset.mem_filter.mp h2).2).trans hq0_mod.symm
        have hd1 : m ∣ q₁ - q0 := by
          have h1' := Nat.div_add_mod q₁ m
          have h0' := Nat.div_add_mod q0 m
          refine ⟨q₁ / m - q0 / m, ?_⟩
          have hqdiv : q0 / m ≤ q₁ / m := Nat.div_le_div_right hle1
          rw [Nat.mul_sub_left_distrib]; omega
        have hd2 : m ∣ q₂ - q0 := by
          have h2' := Nat.div_add_mod q₂ m
          have h0' := Nat.div_add_mod q0 m
          refine ⟨q₂ / m - q0 / m, ?_⟩
          have hqdiv : q0 / m ≤ q₂ / m := Nat.div_le_div_right hle2
          rw [Nat.mul_sub_left_distrib]; omega
        have hsub : q₁ - q0 = q₂ - q0 := by
          dsimp only at heq
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        omega
      calc S.card = (S.image (fun q => (q - q0) / m)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((B - A) / m + 1)).card := Finset.card_le_card himg
        _ = (B - A) / m + 1 := Finset.card_range _
    have hdiv_le : (((B - A) / m : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]
      exact_mod_cast Nat.div_mul_le_self (B - A) m
    calc (S.card : ℝ) ≤ (((B - A) / m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((B - A) / m : ℕ) : ℝ) + 1 := by push_cast; rfl
      _ ≤ ((B - A : ℕ) : ℝ) / (m : ℝ) + 1 := by linarith

lemma sum_inv_sq_tail_le (M₁ M₂ : ℕ) (h1 : 2 ≤ M₁) :
    ∑ p ∈ Finset.Icc M₁ M₂, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / ((M₁ - 1 : ℕ) : ℝ) := by
  by_cases hle : M₁ ≤ M₂
  · have hstep : ∀ p ∈ Finset.Icc M₁ M₂,
        (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) := by
      intro p hp
      have hp2 : 2 ≤ p := le_trans h1 (Finset.mem_Icc.mp hp).1
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hpm0 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hpm0 ⊢
      have heq : (1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
        field_simp [hp0.ne', hpm0.ne']; ring
      rw [heq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    have htel : ∑ p ∈ Finset.Icc M₁ M₂, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
        (1 : ℝ) / ((M₁ - 1 : ℕ) : ℝ) - (1 : ℝ) / (M₂ : ℝ) := by
      have aux : ∀ a b, 2 ≤ a → a ≤ b →
          ∑ p ∈ Finset.Icc a b, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
            (1 : ℝ) / ((a - 1 : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ) := by
        intro a b ha hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]; ring
      exact aux M₁ M₂ h1 hle
    have hM2 : 0 ≤ (1 : ℝ) / (M₂ : ℝ) := by positivity
    calc ∑ p ∈ Finset.Icc M₁ M₂, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ p ∈ Finset.Icc M₁ M₂, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (1 : ℝ) / ((M₁ - 1 : ℕ) : ℝ) - (1 : ℝ) / (M₂ : ℝ) := htel
      _ ≤ (1 : ℝ) / ((M₁ - 1 : ℕ) : ℝ) := by linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

lemma rz_mul_eq_gcd_Piab {z : ℝ} (hz : 2 ≤ z) {N : ℤ} {a b q : ℕ}
    (hq : Nat.Prime q) (hzq : z < (q : ℝ))
    {na nb : ℕ} (hna1 : 1 ≤ na) (hnb1 : 1 ≤ nb)
    (hna_eq : (na : ℤ) = (a : ℤ) * (q : ℤ) + N) (hnb_eq : (nb : ℤ) = (b : ℤ) * (q : ℤ) + N) :
    Rz z na * Rz z nb = if Nat.gcd (na * nb) (Piab z N a b) = 1 then 1 else 0 := by
  have hiff : (Rz z na = 1 ∧ Rz z nb = 1) ↔ Nat.gcd (na * nb) (Piab z N a b) = 1 := by
    constructor
    · rintro ⟨hra, hrb⟩
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp_ab : p ∣ na * nb := hpd.trans (Nat.gcd_dvd_left _ _)
      have hp_pi : p ∣ Piab z N a b := hpd.trans (Nat.gcd_dvd_right _ _)
      have hp_le : (p : ℝ) ≤ z := ((prime_dvd_Piab_iff z (by linarith) N a b p hp).mp hp_pi).1
      rcases hp.dvd_mul.mp hp_ab with hpa | hpb
      · unfold Rz at hra; split_ifs at hra with ha
        · rcases ha with rfl | hgt
          · exact hp.one_lt.ne' (Nat.dvd_one.mp hpa)
          · have hmf : na.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpa
            linarith [show (na.minFac : ℝ) ≤ (p : ℝ) by exact_mod_cast hmf]
        · norm_num at hra
      · unfold Rz at hrb; split_ifs at hrb with hb
        · rcases hb with rfl | hgt
          · exact hp.one_lt.ne' (Nat.dvd_one.mp hpb)
          · have hmf : nb.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpb
            linarith [show (nb.minFac : ℝ) ≤ (p : ℝ) by exact_mod_cast hmf]
        · norm_num at hrb
    · intro hgcd
      have hbad : ∀ m : ℕ, 1 ≤ m → m ∣ na * nb → Rz z m = 1 := by
        intro m hm1 hmd
        unfold Rz; rw [if_pos]
        by_contra hnot
        push_neg at hnot
        obtain ⟨hmne, hmf_le⟩ := hnot
        set p := m.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hmne
        have hpm : p ∣ m := Nat.minFac_dvd m
        have hp_ab : p ∣ na * nb := hpm.trans hmd
        have hp_lt_q : p < q := by exact_mod_cast lt_of_le_of_lt hmf_le hzq
        have hcop_qp : Nat.Coprime q p :=
          (hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hp.pos hp_lt_q)
        have hcop_mod : Nat.Coprime (q % p) p := by
          rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
          exact hcop_qp.gcd_eq_one
        have hpZ : (p : ℤ) ∣ ((a : ℤ) * (q : ℤ) + N) * ((b : ℤ) * (q : ℤ) + N) := by
          rw [← hna_eq, ← hnb_eq]; exact_mod_cast hp_ab
        have hq_eq : (q : ℤ) = (p : ℤ) * ((q / p : ℕ) : ℤ) + ((q % p : ℕ) : ℤ) := by
          have := congrArg Int.ofNat (Nat.div_add_mod q p)
          simpa [Int.ofNat_eq_natCast] using this.symm
        have hdiff_dvd : (p : ℤ) ∣
            ((a : ℤ) * (q : ℤ) + N) * ((b : ℤ) * (q : ℤ) + N) -
            ((a : ℤ) * ((q % p : ℕ) : ℤ) + N) * ((b : ℤ) * ((q % p : ℕ) : ℤ) + N) := by
          have hdiff : ((a : ℤ) * (q : ℤ) + N) * ((b : ℤ) * (q : ℤ) + N) -
              ((a : ℤ) * ((q % p : ℕ) : ℤ) + N) * ((b : ℤ) * ((q % p : ℕ) : ℤ) + N) =
              (p : ℤ) * ((q / p : ℕ) : ℤ) *
                ((a : ℤ) * ((b : ℤ) * (q : ℤ) + N) + (b : ℤ) * ((a : ℤ) * ((q % p : ℕ) : ℤ) + N)) := by
            rw [hq_eq]; ring
          rw [hdiff]; exact dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) _) _
        have hp_mod : (p : ℤ) ∣ ((a : ℤ) * ((q % p : ℕ) : ℤ) + N) * ((b : ℤ) * ((q % p : ℕ) : ℤ) + N) := by
          have := dvd_sub hpZ hdiff_dvd; rwa [sub_sub_cancel] at this
        have hmem_nu : q % p ∈ (Finset.range p).filter (fun u =>
            Nat.Coprime u p ∧
            (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) % (p : ℤ) = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt q hp.pos),
            hcop_mod, Int.emod_eq_zero_of_dvd hp_mod⟩
        have hnu1 : 1 ≤ nuab N a b p := Finset.card_pos.mpr ⟨q % p, hmem_nu⟩
        have hp_pi : p ∣ Piab z N a b :=
          (prime_dvd_Piab_iff z (by linarith) N a b p hp).mpr ⟨hmf_le, hnu1⟩
        have hp_g : p ∣ Nat.gcd (na * nb) (Piab z N a b) := Nat.dvd_gcd hp_ab hp_pi
        rw [hgcd] at hp_g
        exact hp.one_lt.ne' (Nat.dvd_one.mp hp_g)
      exact ⟨hbad na hna1 (dvd_mul_right na nb), hbad nb hnb1 (dvd_mul_left nb na)⟩
  by_cases hg : Nat.gcd (na * nb) (Piab z N a b) = 1
  · rw [if_pos hg]
    have ⟨h1, h2⟩ := hiff.mpr hg
    rw [h1, h2, mul_one]
  · rw [if_neg hg]
    have hnot : ¬ (Rz z na = 1 ∧ Rz z nb = 1) := fun h => hg (hiff.mp h)
    have h01 : ∀ n, Rz z n = 1 ∨ Rz z n = 0 := fun n => by unfold Rz; split_ifs <;> simp
    rcases h01 na with h1 | h1 <;> rcases h01 nb with h2 | h2
    · exact absurd ⟨h1, h2⟩ hnot
    · rw [h2, mul_zero]
    · rw [h1, zero_mul]
    · rw [h1, zero_mul]

lemma coprime_of_dvd_shifted {z : ℝ} {N : ℤ} (hN : N ≠ 0) {a b q t t' : ℕ}
    (hab : a ≠ b) (hdiff : ((((b : ℤ) - (a : ℤ)) * N).natAbs : ℝ) < z)
    (ht : Rz z t = 1) (htd : (t : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)
    (ht'd : (t' : ℤ) ∣ (b : ℤ) * (q : ℤ) + N) : Nat.Coprime t t' := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpt : p ∣ t := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpt' : p ∣ t' := hpd.trans (Nat.gcd_dvd_right _ _)
  have hp1 : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) + N := (Int.ofNat_dvd.mpr hpt).trans htd
  have hp2 : (p : ℤ) ∣ (b : ℤ) * (q : ℤ) + N := (Int.ofNat_dvd.mpr hpt').trans ht'd
  have hp_diff : (p : ℤ) ∣ ((b : ℤ) - (a : ℤ)) * N := by
    have heq : ((b : ℤ) - (a : ℤ)) * N =
        (b : ℤ) * ((a : ℤ) * (q : ℤ) + N) - (a : ℤ) * ((b : ℤ) * (q : ℤ) + N) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hp1 _) (dvd_mul_of_dvd_right hp2 _)
  have hp_nat : p ∣ (((b : ℤ) - (a : ℤ)) * N).natAbs := Int.ofNat_dvd_left.mp hp_diff
  have hba_ne : ((b : ℤ) - (a : ℤ)) * N ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab.symm)) hN
  have hp_le : (p : ℝ) ≤ ((((b : ℤ) - (a : ℤ)) * N).natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hba_ne) hp_nat
  unfold Rz at ht; split_ifs at ht with h
  · rcases h with rfl | hgt
    · exact hp.one_lt.ne' (Nat.dvd_one.mp hpt)
    · have hmf : t.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpt
      linarith [show (t.minFac : ℝ) ≤ (p : ℝ) by exact_mod_cast hmf]
  · norm_num at ht

lemma drop_coprime_kappa_sum {z U x : ℝ} (hU : 1 ≤ U) (hx : 3 ≤ x) (hU2x : U ^ 2 ≤ x)
    (hz : 4 * Real.log x + 4 ≤ z) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁x : (n₁ : ℝ) ≤ x)
    (hn₂ : 1 ≤ n₂) (hn₂x : (n₂ : ℝ) ≤ x) :
    |∑ t ∈ Tset z U, ∑ t' ∈ Tset z U,
        (if Nat.Coprime t t' then
          kappa z U t n₁ * kappa z U t' n₂ / ((t.totient : ℝ) * (t'.totient : ℝ))
        else 0) -
      Bp z U n₁ * Bp z U n₂| ≤ 128 * (Real.log x) ^ 4 / z := by
  have hlogx1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hz4 : 4 ≤ z := by linarith
  have hBp_prod : Bp z U n₁ * Bp z U n₂ =
      ∑ t ∈ Tset z U, ∑ t' ∈ Tset z U,
        kappa z U t n₁ * kappa z U t' n₂ / ((t.totient : ℝ) * (t'.totient : ℝ)) := by
    rw [← sum_kappa_div_totient_eq_Bp z U hU n₁, ← sum_kappa_div_totient_eq_Bp z U hU n₂,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  have hdiff : (∑ t ∈ Tset z U, ∑ t' ∈ Tset z U,
        (if Nat.Coprime t t' then
          kappa z U t n₁ * kappa z U t' n₂ / ((t.totient : ℝ) * (t'.totient : ℝ))
        else 0)) - Bp z U n₁ * Bp z U n₂ =
      -(∑ p ∈ (Tset z U ×ˢ Tset z U).filter (fun p => ¬ Nat.Coprime p.1 p.2),
        kappa z U p.1 n₁ * kappa z U p.2 n₂ / ((p.1.totient : ℝ) * (p.2.totient : ℝ))) := by
    have hL1 : ∑ t ∈ Tset z U, ∑ t' ∈ Tset z U,
        (if Nat.Coprime t t' then
          kappa z U t n₁ * kappa z U t' n₂ / ((t.totient : ℝ) * (t'.totient : ℝ))
        else 0) =
        ∑ p ∈ Tset z U ×ˢ Tset z U,
          (if Nat.Coprime p.1 p.2 then
            kappa z U p.1 n₁ * kappa z U p.2 n₂ / ((p.1.totient : ℝ) * (p.2.totient : ℝ))
          else 0) := by rw [Finset.sum_product]
    have hL2 : ∑ t ∈ Tset z U, ∑ t' ∈ Tset z U,
        kappa z U t n₁ * kappa z U t' n₂ / ((t.totient : ℝ) * (t'.totient : ℝ)) =
        ∑ p ∈ Tset z U ×ˢ Tset z U,
          kappa z U p.1 n₁ * kappa z U p.2 n₂ / ((p.1.totient : ℝ) * (p.2.totient : ℝ)) := by
      rw [Finset.sum_product]
    rw [hBp_prod, hL1, hL2, ← Finset.sum_sub_distrib, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [hdiff, abs_neg]
  set M := ⌊U ^ 2⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; nlinarith only [hU])
  have hM_le_x : (M : ℝ) ≤ x := le_trans (Nat.floor_le (by positivity)) hU2x
  have hterm : |∑ p ∈ (Tset z U ×ˢ Tset z U).filter (fun p => ¬ Nat.Coprime p.1 p.2),
        kappa z U p.1 n₁ * kappa z U p.2 n₂ / ((p.1.totient : ℝ) * (p.2.totient : ℝ))| ≤
      16 * (Real.log x) ^ 2 *
        ∑ p ∈ (Tset z U ×ˢ Tset z U).filter (fun p => ¬ Nat.Coprime p.1 p.2),
          (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
    have hp1 : p.1 ∈ Tset z U := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hp2 : p.2 ∈ Tset z U := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hk1 := abs_kappa_le z U x hU hx hU2x p.1 n₁ hp1 hn₁ hn₁x
    have hk2 := abs_kappa_le z U x hU hx hU2x p.2 n₂ hp2 hn₂ hn₂x
    have h1_mem := Finset.mem_filter.mp hp1
    have h2_mem := Finset.mem_filter.mp hp2
    have h1_Icc := Finset.mem_Icc.mp h1_mem.1
    have h2_Icc := Finset.mem_Icc.mp h2_mem.1
    have hphi1 := inv_totient_le_two_div_of_rough hx hz h1_Icc.1
      (le_trans (by exact_mod_cast h1_Icc.2) hM_le_x) h1_mem.2
    have hphi2 := inv_totient_le_two_div_of_rough hx hz h2_Icc.1
      (le_trans (by exact_mod_cast h2_Icc.2) hM_le_x) h2_mem.2
    have hrew : |kappa z U p.1 n₁ * kappa z U p.2 n₂ / ((p.1.totient : ℝ) * (p.2.totient : ℝ))| =
        |kappa z U p.1 n₁| * |kappa z U p.2 n₂| * ((1 / (p.1.totient : ℝ)) * (1 / (p.2.totient : ℝ))) := by
      have hpos1 : (0 : ℝ) < (p.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hpos2 : (0 : ℝ) < (p.2.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hpos1, abs_of_pos hpos2]; ring
    rw [hrew]
    have hmul1 : |kappa z U p.1 n₁| * |kappa z U p.2 n₂| ≤ (2 * Real.log x) * (2 * Real.log x) :=
      mul_le_mul hk1 hk2 (abs_nonneg _) (by positivity)
    have hmul2 : (1 / (p.1.totient : ℝ)) * (1 / (p.2.totient : ℝ)) ≤ (2 / (p.1 : ℝ)) * (2 / (p.2 : ℝ)) :=
      mul_le_mul hphi1 hphi2 (by positivity) (by positivity)
    calc |kappa z U p.1 n₁| * |kappa z U p.2 n₂| * ((1 / (p.1.totient : ℝ)) * (1 / (p.2.totient : ℝ)))
        ≤ ((2 * Real.log x) * (2 * Real.log x)) * ((2 / (p.1 : ℝ)) * (2 / (p.2 : ℝ))) :=
          mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
      _ = 16 * (Real.log x) ^ 2 * ((1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) := by ring
  -- Bound the reciprocal sum via common prime factor q = (gcd p.1 p.2).minFac > z
  let Φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p =>
    let q := (Nat.gcd p.1 p.2).minFac
    ((q, p.1 / q), p.2 / q)
  set bad := (Tset z U ×ˢ Tset z U).filter (fun p => ¬ Nat.Coprime p.1 p.2)
  set box := (Finset.Icc (⌊z⌋₊ + 1) M ×ˢ Finset.Icc 1 M) ×ˢ Finset.Icc 1 M
  have hbad_div : ∀ p ∈ bad,
      let q := (Nat.gcd p.1 p.2).minFac
      Nat.Prime q ∧ q ∣ p.1 ∧ q ∣ p.2 ∧ ⌊z⌋₊ + 1 ≤ q ∧ q ≤ M ∧
      1 ≤ p.1 / q ∧ p.1 / q ≤ M ∧ 1 ≤ p.2 / q ∧ p.2 / q ≤ M := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hmem.1).1
    have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hmem.1).2
    have h1I := Finset.mem_Icc.mp hp1.1
    have h2I := Finset.mem_Icc.mp hp2.1
    have hgne : Nat.gcd p.1 p.2 ≠ 1 := fun h => hmem.2 ((Nat.coprime_iff_gcd_eq_one).mpr h)
    set q := (Nat.gcd p.1 p.2).minFac
    have hq : Nat.Prime q := Nat.minFac_prime hgne
    have hqd : q ∣ Nat.gcd p.1 p.2 := Nat.minFac_dvd _
    have hq1 : q ∣ p.1 := hqd.trans (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ p.2 := hqd.trans (Nat.gcd_dvd_right _ _)
    have hqz : z < (q : ℝ) := by
      have hr := hp1.2; unfold Rz at hr; split_ifs at hr with h
      · rcases h with h1 | hgt
        · rw [h1] at hq1; exact absurd (Nat.dvd_one.mp hq1) hq.one_lt.ne'
        · have hmf : p.1.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hq1
          exact lt_of_lt_of_le hgt (by exact_mod_cast hmf)
      · norm_num at hr
    have hq_lo : ⌊z⌋₊ + 1 ≤ q := (Nat.floor_lt (by linarith)).mpr hqz
    have hq_hi : q ≤ M := le_trans (Nat.le_of_dvd (by omega) hq1) h1I.2
    have hu1 : 1 ≤ p.1 / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq1) hq.pos
    have hv1 : 1 ≤ p.2 / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq2) hq.pos
    exact ⟨hq, hq1, hq2, hq_lo, hq_hi, hu1, le_trans (Nat.div_le_self _ _) h1I.2,
      hv1, le_trans (Nat.div_le_self _ _) h2I.2⟩
  have hinj : Set.InjOn Φ (bad : Set (ℕ × ℕ)) := by
    intro p₁ h1 p₂ h2 heq
    have d1 := hbad_div p₁ h1
    have d2 := hbad_div p₂ h2
    have hq : (Nat.gcd p₁.1 p₁.2).minFac = (Nat.gcd p₂.1 p₂.2).minFac := congrArg (fun t => t.1.1) heq
    have hu : p₁.1 / (Nat.gcd p₁.1 p₁.2).minFac = p₂.1 / (Nat.gcd p₂.1 p₂.2).minFac := congrArg (fun t => t.1.2) heq
    have hv : p₁.2 / (Nat.gcd p₁.1 p₁.2).minFac = p₂.2 / (Nat.gcd p₂.1 p₂.2).minFac := congrArg (fun t => t.2) heq
    have e11 : p₁.1 = (Nat.gcd p₁.1 p₁.2).minFac * (p₁.1 / (Nat.gcd p₁.1 p₁.2).minFac) :=
      (Nat.mul_div_cancel' d1.2.1).symm
    have e21 : p₂.1 = (Nat.gcd p₂.1 p₂.2).minFac * (p₂.1 / (Nat.gcd p₂.1 p₂.2).minFac) :=
      (Nat.mul_div_cancel' d2.2.1).symm
    have e12 : p₁.2 = (Nat.gcd p₁.1 p₁.2).minFac * (p₁.2 / (Nat.gcd p₁.1 p₁.2).minFac) :=
      (Nat.mul_div_cancel' d1.2.2.1).symm
    have e22 : p₂.2 = (Nat.gcd p₂.1 p₂.2).minFac * (p₂.2 / (Nat.gcd p₂.1 p₂.2).minFac) :=
      (Nat.mul_div_cancel' d2.2.2.1).symm
    exact Prod.ext (by rw [e11, e21, hu, hq]) (by rw [e12, e22, hv, hq])
  have himg : bad.image Φ ⊆ box := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    have dp := hbad_div p hp
    simp only [box, Φ, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨dp.2.2.2.1, dp.2.2.2.2.1⟩, ⟨dp.2.2.2.2.2.1, dp.2.2.2.2.2.2.1⟩⟩,
      ⟨dp.2.2.2.2.2.2.2.1, dp.2.2.2.2.2.2.2.2⟩⟩
  have hsum_bad : ∑ p ∈ bad, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
      (∑ q ∈ Finset.Icc (⌊z⌋₊ + 1) M, (1 : ℝ) / ((q : ℝ) ^ 2)) *
        (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ)) ^ 2 := by
    have hval : ∀ p ∈ bad, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) =
        (1 : ℝ) / (((Φ p).1.1 : ℝ) ^ 2 * ((Φ p).1.2 : ℝ) * ((Φ p).2 : ℝ)) := by
      intro p hp
      have dp := hbad_div p hp
      dsimp only [Φ]
      have e1 : (p.1 : ℝ) = ((Nat.gcd p.1 p.2).minFac : ℝ) * ((p.1 / (Nat.gcd p.1 p.2).minFac : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' dp.2.1).symm
      have e2 : (p.2 : ℝ) = ((Nat.gcd p.1 p.2).minFac : ℝ) * ((p.2 / (Nat.gcd p.1 p.2).minFac : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' dp.2.2.1).symm
      rw [e1, e2]; ring
    have hbox_eq : ∑ t ∈ box, (1 : ℝ) / ((t.1.1 : ℝ) ^ 2 * (t.1.2 : ℝ) * (t.2 : ℝ)) =
        (∑ q ∈ Finset.Icc (⌊z⌋₊ + 1) M, (1 : ℝ) / ((q : ℝ) ^ 2)) *
          (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ)) ^ 2 := by
      dsimp only [box]
      rw [Finset.sum_product, Finset.sum_product]
      have hrew : ∀ q u v : ℕ, (1 : ℝ) / ((q : ℝ) ^ 2 * (u : ℝ) * (v : ℝ)) =
          ((1 : ℝ) / ((q : ℝ) ^ 2)) * (((1 : ℝ) / (u : ℝ)) * ((1 : ℝ) / (v : ℝ))) := fun _ _ _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [← hbox_eq]
    calc ∑ p ∈ bad, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))
        = ∑ p ∈ bad, (1 : ℝ) / (((Φ p).1.1 : ℝ) ^ 2 * ((Φ p).1.2 : ℝ) * ((Φ p).2 : ℝ)) :=
          Finset.sum_congr rfl hval
      _ = ∑ t ∈ bad.image Φ, (1 : ℝ) / ((t.1.1 : ℝ) ^ 2 * (t.1.2 : ℝ) * (t.2 : ℝ)) :=
          (Finset.sum_image (f := fun t : (ℕ × ℕ) × ℕ => (1 : ℝ) / ((t.1.1 : ℝ) ^ 2 * (t.1.2 : ℝ) * (t.2 : ℝ)))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ t ∈ box, (1 : ℝ) / ((t.1.1 : ℝ) ^ 2 * (t.1.2 : ℝ) * (t.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
  have hsq_tail : ∑ q ∈ Finset.Icc (⌊z⌋₊ + 1) M, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 2 / z := by
    have hfl4 : 4 ≤ ⌊z⌋₊ := Nat.le_floor hz4
    have h1 := sum_inv_sq_tail_le (⌊z⌋₊ + 1) M (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have hfl_ge : z / 2 ≤ (⌊z⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one z; linarith
    have hinv : (1 : ℝ) / (⌊z⌋₊ : ℝ) ≤ 2 / z := by
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < ⌊z⌋₊ by omega)) (by linarith)]
      linarith
    exact le_trans h1 hinv
  have hharm : (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    have h1 := sum_inv_Icc_le M hM1
    have hlogM : Real.log (M : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le_x
    have h2 : ∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ) ≤ 2 * Real.log x := by linarith
    have h0 : 0 ≤ ∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ)) ^ 2
        ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ h0 h2 2
      _ = 4 * (Real.log x) ^ 2 := by ring
  have hbad_le : ∑ p ∈ bad, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤ 8 * (Real.log x) ^ 2 / z := by
    calc ∑ p ∈ bad, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))
        ≤ (2 / z) * (4 * (Real.log x) ^ 2) :=
          le_trans hsum_bad (mul_le_mul hsq_tail hharm (by positivity) (by positivity))
      _ = 8 * (Real.log x) ^ 2 / z := by ring
  calc |∑ p ∈ bad, kappa z U p.1 n₁ * kappa z U p.2 n₂ / ((p.1.totient : ℝ) * (p.2.totient : ℝ))|
      ≤ 16 * (Real.log x) ^ 2 * (8 * (Real.log x) ^ 2 / z) :=
        le_trans hterm (mul_le_mul_of_nonneg_left hbad_le (by positivity))
    _ = 128 * (Real.log x) ^ 4 / z := by ring


end KcShiftSec10
