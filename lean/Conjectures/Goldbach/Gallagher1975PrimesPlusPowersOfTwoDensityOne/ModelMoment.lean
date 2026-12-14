import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-!
# Model Moment Estimates for Gallagher (1975)

Shows that the averaged Cramér/singular-series model
  `modelAvg X K n = l^{-K} ∑_{t : Fin K → Fin l} modelR (Q₀ X) (n - powSum t)`
concentrates around `2` on odd integers in `I = [K * 2^l + 1, 2 * X]` in L² as `K → ∞`:
  `∑_{n ∈ I, Odd n} (modelAvg X K n - 2)^2 ≤ δ * (2 * X)`.
-/

namespace Gallagher1975

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

def modelAvg (X K n : ℕ) : ℝ :=
  (∑ t : Fin K → Fin (Goldbach.Linnik.ell (Goldbach.Y X)),
    Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t)) /
    ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ K)

/-! ### 1. Discrete Fourier decay of `orbitProb` on `ZMod d` -/

private lemma norm_add_lt_two_of_unit_ne {z₁ z₂ : ℂ} (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1)
    (hne : z₁ ≠ z₂) : ‖z₁ + z₂‖ < 2 := by
  have hpar : ‖z₁ + z₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 = 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
    simpa [pow_two] using parallelogram_law_with_norm (𝕜 := ℝ) z₁ z₂
  have hdiff : 0 < ‖z₁ - z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq : ‖z₁ + z₂‖ ^ 2 < 2 ^ 2 := by
    rw [h1, h2] at hpar
    linarith
  nlinarith [norm_nonneg (z₁ + z₂)]

private lemma sum_e_div_eq (d : ℕ) (hd : 0 < d) (m : ℤ) :
    (∑ a ∈ Finset.range d, Goldbach.e ((a : ℝ) * (m : ℝ) / (d : ℝ))) =
      if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  set ζ : ℂ := Goldbach.e ((m : ℝ) / (d : ℝ))
  have hterm : ∀ a : ℕ, Goldbach.e ((a : ℝ) * (m : ℝ) / (d : ℝ)) = ζ ^ a := by
    intro a
    rw [← Goldbach.Fourier.e_mul_nat]
    congr 1; ring
  simp_rw [hterm]
  by_cases hdvd : (d : ℤ) ∣ m
  · rw [if_pos hdvd]
    obtain ⟨k, hk⟩ := hdvd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      rw [Goldbach.Fourier.e_eq_one_iff]
      refine ⟨k, ?_⟩
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hmk : (m : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
      rw [hmk]; field_simp [hd0]
    simp [hζ]
  · rw [if_neg hdvd]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := (Goldbach.Fourier.e_eq_one_iff _).mp h1
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hmk : (m : ℝ) = (d : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hd0).mp hk
        linarith
      have hmkZ : m = (d : ℤ) * k := by exact_mod_cast hmk
      exact hdvd ⟨k, hmkZ⟩
    rw [geom_sum_eq hζ_ne]
    have hζd : ζ ^ d = 1 := by
      dsimp [ζ]
      rw [← Goldbach.Fourier.e_mul_nat, Goldbach.Fourier.e_eq_one_iff]
      refine ⟨m, ?_⟩
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hd0]
    rw [hζd, sub_self, zero_div]

private lemma orbitProb_le_inv_add_pow {d : ℕ} (hd : Goldbach.Linnik.eligible d) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ K : ℕ, 1 ≤ K → ∀ n : ℕ, Goldbach.Linnik.orbitProb K d n ≤ 1 / (d : ℝ) + ρ ^ K := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨0, le_rfl, zero_lt_one, fun K hK n => ?_⟩
    rw [zero_pow (by omega), add_zero, Nat.cast_one, div_one]
    unfold Goldbach.Linnik.orbitProb Goldbach.Linnik.residueProb Goldbach.Linnik.ord
    simp only [ite_true, Nat.cast_one, one_pow, div_one]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  · have hd_odd : Odd d := hd.1
    have hd_ge3 : 3 ≤ d := by
      obtain ⟨k, rfl⟩ := hd_odd
      omega
    have hd_pos : 0 < d := by omega
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    set r : ℕ := Goldbach.Linnik.ord d
    have hr_pos : 0 < r := Goldbach.Linnik.ord_pos hd_odd
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : Goldbach.Linnik.ord d = 1 := by omega
      have hdvd : d ∣ 2 ^ 1 - 1 := (Goldbach.Linnik.ord_dvd_iff (d := d) (k := 1)).mp (by rw [hr1])
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    let χ : ℕ → ℂ := fun a =>
      (∑ j : Fin r, Goldbach.e ((a : ℝ) * ((2 : ℝ) ^ (j.val + 1)) / (d : ℝ))) / (r : ℂ)
    have hχ_lt : ∀ a ∈ Finset.Ico 1 d, ‖χ a‖ < 1 := by
      intro a ha
      obtain ⟨ha1, had⟩ := Finset.mem_Ico.mp ha
      dsimp only [χ]
      rw [norm_div, Complex.norm_natCast, div_lt_one hrR]
      let f0 : Fin r → ℂ := fun j => Goldbach.e ((a : ℝ) * ((2 : ℝ) ^ (j.val + 1)) / (d : ℝ))
      let i0 : Fin r := ⟨0, by omega⟩
      let i1 : Fin r := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      let rest : Finset (Fin r) := Finset.univ.erase i0 |>.erase i1
      have hsplit : ∑ j : Fin r, f0 j = (f0 i0 + f0 i1) + ∑ j ∈ rest, f0 j := by
        have h1 : ∑ j : Fin r, f0 j = f0 i0 + ∑ j ∈ Finset.univ.erase i0, f0 j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        have h2 : ∑ j ∈ Finset.univ.erase i0, f0 j = f0 i1 + ∑ j ∈ rest, f0 j :=
          (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)).symm
        rw [h1, h2]; ring
      have hcard_rest : rest.card = r - 2 := by
        dsimp [rest]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        omega
      have hf0_ne : f0 i0 ≠ f0 i1 := by
        intro heq
        have hratio : Goldbach.e ((a : ℝ) * 2 / (d : ℝ)) = 1 := by
          have h1 : f0 i1 = f0 i0 * Goldbach.e ((a : ℝ) * 2 / (d : ℝ)) := by
            dsimp [f0, i0, i1]
            rw [← Goldbach.Fourier.e_add]
            congr 1; ring
          have hne0 : f0 i0 ≠ 0 := by
            intro h0
            have : ‖f0 i0‖ = 1 := Goldbach.Exc.norm_e _
            rw [h0, norm_zero] at this; norm_num at this
          have : f0 i0 * Goldbach.e ((a : ℝ) * 2 / (d : ℝ)) = f0 i0 * 1 := by rw [← h1, ← heq, mul_one]
          exact mul_left_cancel₀ hne0 this
        obtain ⟨k, hk⟩ := (Goldbach.Fourier.e_eq_one_iff _).mp hratio
        have hmul : (a : ℝ) * 2 = (d : ℝ) * (k : ℝ) := by
          have := (div_eq_iff hdR.ne').mp hk; linarith
        have hZ : (a : ℤ) * 2 = (d : ℤ) * k := by exact_mod_cast hmul
        have hdvd2a : d ∣ 2 * a := by
          have h1 : (d : ℤ) ∣ (2 * a : ℕ) := ⟨k, by push_cast; linarith⟩
          exact Int.ofNat_dvd.mp h1
        have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hd_odd
        have hda : d ∣ a := hcop.dvd_of_dvd_mul_left hdvd2a
        have := Nat.le_of_dvd (by omega) hda
        omega
      have hpair_lt : ‖f0 i0 + f0 i1‖ < 2 :=
        norm_add_lt_two_of_unit_ne (Goldbach.Exc.norm_e _) (Goldbach.Exc.norm_e _) hf0_ne
      have hrest_le : ‖∑ j ∈ rest, f0 j‖ ≤ (r - 2 : ℕ) := by
        calc ‖∑ j ∈ rest, f0 j‖ ≤ ∑ j ∈ rest, ‖f0 j‖ := norm_sum_le _ _
          _ = ∑ _j ∈ rest, (1 : ℝ) := Finset.sum_congr rfl fun j _ => Goldbach.Exc.norm_e _
          _ = (rest.card : ℝ) := by simp
          _ = ((r - 2 : ℕ) : ℝ) := by rw [hcard_rest]
      have hr2R : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := Nat.cast_sub hr_ge2
      calc ‖∑ j : Fin r, f0 j‖ = ‖(f0 i0 + f0 i1) + ∑ j ∈ rest, f0 j‖ := by rw [hsplit]
        _ ≤ ‖f0 i0 + f0 i1‖ + ‖∑ j ∈ rest, f0 j‖ := norm_add_le _ _
        _ < 2 + ((r - 2 : ℕ) : ℝ) := by linarith
        _ = (r : ℝ) := by rw [hr2R]; ring
    have hIco_ne : (Finset.Ico 1 d).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    let ρ : ℝ := (Finset.Ico 1 d).sup' hIco_ne (fun a => ‖χ a‖)
    have hρ0 : 0 ≤ ρ :=
      le_trans (norm_nonneg (χ 1))
        (Finset.le_sup' (fun a => ‖χ a‖) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    have hρ1 : ρ < 1 := (Finset.sup'_lt_iff hIco_ne).mpr hχ_lt
    refine ⟨ρ, hρ0, hρ1, fun K hK n => ?_⟩
    -- Exact Fourier identity for `orbitProb K d n`
    have hfourier : ((Goldbach.Linnik.orbitProb K d n : ℝ) : ℂ) =
        (1 / (d : ℂ)) * ∑ a ∈ Finset.range d,
          Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) * χ a ^ K := by
      have hχpow : ∀ a : ℕ, χ a ^ K =
          (∑ t : Fin K → Fin r, Goldbach.e ((a : ℝ) * (Goldbach.Linnik.powSum t : ℝ) / (d : ℝ))) /
            ((r : ℂ) ^ K) := by
        intro a
        dsimp only [χ]
        rw [div_pow, Finset.sum_pow', Fintype.piFinset_univ]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Goldbach.LinnikAssembly.e_sum]
        congr 1
        unfold Goldbach.Linnik.powSum
        push_cast
        rw [Finset.mul_sum, Finset.sum_div]
      simp_rw [hχpow, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ t : Fin K → Fin r,
          (∑ a ∈ Finset.range d,
            Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) *
              Goldbach.e ((a : ℝ) * (Goldbach.Linnik.powSum t : ℝ) / (d : ℝ))) =
          if n ≡ Goldbach.Linnik.powSum t [MOD d] then (d : ℂ) else 0 := by
        intro t
        have heq : ∀ a ∈ Finset.range d,
            Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) *
              Goldbach.e ((a : ℝ) * (Goldbach.Linnik.powSum t : ℝ) / (d : ℝ)) =
            Goldbach.e ((a : ℝ) * ((((Goldbach.Linnik.powSum t : ℤ) - (n : ℤ) : ℤ) : ℝ)) / (d : ℝ)) := by
          intro a _
          rw [← Goldbach.Fourier.e_add]
          congr 1; push_cast; ring
        rw [Finset.sum_congr rfl heq, sum_e_div_eq d hd_pos]
        refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
        rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      simp_rw [hinner]
      have hfilt : (∑ t : Fin K → Fin r, if n ≡ Goldbach.Linnik.powSum t [MOD d] then (d : ℂ) else 0) =
          (((Finset.univ : Finset (Fin K → Fin r)).filter
            (fun t => n ≡ Goldbach.Linnik.powSum t [MOD d])).card : ℂ) * (d : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hfilt]
      unfold Goldbach.Linnik.orbitProb Goldbach.Linnik.residueProb
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      push_cast
      field_simp [hdC]
      rfl
    -- Split `a = 0` and `1 ≤ a < d`
    have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 d := by simp only [Finset.mem_Ico]; omega
    have hχ0 : χ 0 = 1 := by
      dsimp only [χ]
      have : (∑ _j : Fin r, Goldbach.e 0) = (r : ℂ) := by
        simp [Goldbach.Linnik.Windows.e_zero]
      simp [this, Nat.cast_ne_zero.mpr hr_pos.ne']
    have hsplit : ((Goldbach.Linnik.orbitProb K d n : ℝ) : ℂ) =
        (1 / (d : ℂ)) + (1 / (d : ℂ)) * ∑ a ∈ Finset.Ico 1 d,
          Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) * χ a ^ K := by
      rw [hfourier, hrange, Finset.sum_insert h0not, Nat.cast_zero, zero_mul, zero_div, neg_zero,
        Goldbach.Linnik.Windows.e_zero, hχ0, one_pow, mul_one, mul_add, mul_one]
    have hre := congrArg Complex.re hsplit
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre1 : (1 / (d : ℂ)).re = 1 / (d : ℝ) := by
      rw [show (1 / (d : ℂ)) = (((1 / (d : ℝ)) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hre2 : ((1 / (d : ℂ)) * ∑ a ∈ Finset.Ico 1 d,
        Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) * χ a ^ K).re ≤ ρ ^ K := by
      calc ((1 / (d : ℂ)) * ∑ a ∈ Finset.Ico 1 d,
            Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) * χ a ^ K).re
          ≤ ‖(1 / (d : ℂ)) * ∑ a ∈ Finset.Ico 1 d,
            Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) * χ a ^ K‖ := Complex.re_le_norm _
        _ = (1 / (d : ℝ)) * ‖∑ a ∈ Finset.Ico 1 d,
            Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) * χ a ^ K‖ := by
              rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
        _ ≤ (1 / (d : ℝ)) * ∑ a ∈ Finset.Ico 1 d,
            ‖Goldbach.e (-((a : ℝ) * (n : ℝ) / (d : ℝ))) * χ a ^ K‖ := by
              gcongr; exact norm_sum_le _ _
        _ ≤ (1 / (d : ℝ)) * ∑ _a ∈ Finset.Ico 1 d, ρ ^ K := by
              gcongr with a ha
              rw [norm_mul, Goldbach.Exc.norm_e, one_mul, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (Finset.le_sup' (fun a => ‖χ a‖) ha) K
        _ = ((d - 1 : ℕ) : ℝ) / (d : ℝ) * ρ ^ K := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        _ ≤ 1 * ρ ^ K := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ0 K)
              rw [div_le_one hdR]
              exact_mod_cast (by omega : d - 1 ≤ d)
        _ = ρ ^ K := one_mul _
    linarith [hre, hre1, hre2]

/-! ### 2. `C₂ * ∑_{d ∈ D} hWeight d / d ≤ 1` -/

private lemma twinFactor_pos (p : ℕ) : 0 < Goldbach.Linnik.twinFactor p := by
  unfold Goldbach.Linnik.twinFactor
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · norm_num

private lemma twinFactor_le_one (p : ℕ) : Goldbach.Linnik.twinFactor p ≤ 1 := by
  unfold Goldbach.Linnik.twinFactor
  split_ifs with h
  · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

private lemma C2_le_finset_prod (P : Finset ℕ) :
    Goldbach.Linnik.C₂ ≤ ∏ p ∈ P, Goldbach.Linnik.twinFactor p := by
  have hmult : Multipliable Goldbach.Linnik.twinFactor := Goldbach.lk_twin_of.1
  have hhas : HasProd Goldbach.Linnik.twinFactor Goldbach.Linnik.C₂ := hmult.hasProd
  have hle : ∀ S : Finset ℕ, P ⊆ S →
      (∏ p ∈ S, Goldbach.Linnik.twinFactor p) ≤ ∏ p ∈ P, Goldbach.Linnik.twinFactor p := by
    intro S hPS
    have hsplit := (Finset.prod_sdiff (f := Goldbach.Linnik.twinFactor) hPS).symm
    rw [hsplit]
    have hprod_le1 : ∏ p ∈ S \ P, Goldbach.Linnik.twinFactor p ≤ 1 := by
      induction (S \ P) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 := twinFactor_le_one a
        have h0 := (twinFactor_pos a).le
        have hs0 : 0 ≤ ∏ p ∈ s, Goldbach.Linnik.twinFactor p :=
          Finset.prod_nonneg fun p _ => (twinFactor_pos p).le
        nlinarith
    have hprod_nn : 0 ≤ ∏ p ∈ P, Goldbach.Linnik.twinFactor p :=
      Finset.prod_nonneg fun p _ => (twinFactor_pos p).le
    calc (∏ p ∈ S \ P, Goldbach.Linnik.twinFactor p) * (∏ p ∈ P, Goldbach.Linnik.twinFactor p)
        ≤ 1 * (∏ p ∈ P, Goldbach.Linnik.twinFactor p) := mul_le_mul_of_nonneg_right hprod_le1 hprod_nn
      _ = ∏ p ∈ P, Goldbach.Linnik.twinFactor p := one_mul _
  exact le_of_tendsto hhas (Filter.eventually_atTop.mpr ⟨P, hle⟩)

private lemma C2_mul_sum_hWeight_div_le_one (D : Finset ℕ)
    (hD : ∀ d ∈ D, Goldbach.Linnik.eligible d) :
    Goldbach.Linnik.C₂ * (∑ d ∈ D, Goldbach.Linnik.hWeight d / (d : ℝ)) ≤ 1 := by
  let P : Finset ℕ := D.biUnion Nat.primeFactors
  have hP_prime : ∀ p ∈ P, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpd
    have hodd := (hD d hd).1
    have hgt2 : 2 < p := by
      have hp2 := hpr.two_le
      by_contra hle
      have hp_eq : p = 2 := by omega
      subst hp_eq
      have h2d : 2 ∣ d := Nat.dvd_of_mem_primeFactors hpd
      obtain ⟨k, hk⟩ := hodd
      omega
    exact ⟨hpr, hgt2⟩
  let M : ℕ := ∏ p ∈ P, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP_prime p hp).1.pos
  have hM_pf : M.primeFactors = P := Nat.primeFactors_prod fun p hp => (hP_prime p hp).1
  have hD_sub : D ⊆ M.divisors.filter Goldbach.Linnik.eligible := by
    intro d hd
    have hed := hD d hd
    have hd_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hed.2
    have hsub : d.primeFactors ⊆ P := Finset.subset_biUnion_of_mem Nat.primeFactors hd
    have hdvd : d ∣ M := by
      rw [← hd_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hM_pos.ne'⟩, hed⟩
  have hsum_le : ∑ d ∈ D, Goldbach.Linnik.hWeight d / (d : ℝ) ≤
      ∑ d ∈ M.divisors.filter Goldbach.Linnik.eligible,
        ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    have h1 : ∑ d ∈ D, Goldbach.Linnik.hWeight d / (d : ℝ) ≤
        ∑ d ∈ M.divisors.filter Goldbach.Linnik.eligible, Goldbach.Linnik.hWeight d / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun d _ _ =>
        div_nonneg (Goldbach.Linnik.hWeight_nonneg d) (Nat.cast_nonneg d)
    refine h1.trans_eq (Finset.sum_congr rfl fun d hd => ?_)
    have hed := (Finset.mem_filter.mp hd).2
    unfold Goldbach.Linnik.hWeight
    rw [if_pos hed]
    have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hed.2]
    rw [hd_eq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [div_div, mul_comm]
  rw [Goldbach.Linnik.sum_squarefree_divisors M hM_pos.ne', hM_pf] at hsum_le
  have hP_filt : P.filter (2 < ·) = P := Finset.filter_true_of_mem fun p hp => (hP_prime p hp).2
  rw [hP_filt] at hsum_le
  have hprod_inv : (∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) *
      (∏ p ∈ P, Goldbach.Linnik.twinFactor p) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨hpr, hgt2⟩ := hP_prime p hp
    unfold Goldbach.Linnik.twinFactor
    rw [if_pos ⟨hpr, hgt2⟩]
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 2 ≠ 0 by linarith),
      (show (p : ℝ) - 1 ≠ 0 by linarith)]
    ring
  have hC2_pos : 0 < Goldbach.Linnik.C₂ := by linarith [Goldbach.lk_twin_of.2.1]
  have hP_pos : 0 < ∏ p ∈ P, Goldbach.Linnik.twinFactor p := Finset.prod_pos fun p _ => twinFactor_pos p
  have hC2_le := C2_le_finset_prod P
  calc Goldbach.Linnik.C₂ * (∑ d ∈ D, Goldbach.Linnik.hWeight d / (d : ℝ))
      ≤ (∏ p ∈ P, Goldbach.Linnik.twinFactor p) *
          (∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) := by
        exact mul_le_mul hC2_le hsum_le
          (Finset.sum_nonneg fun d _ => div_nonneg (Goldbach.Linnik.hWeight_nonneg d) (Nat.cast_nonneg d))
          hP_pos.le
    _ = 1 := by rw [mul_comm, hprod_inv]

/-! ### 3. Averaged `C₂ * localMass (Nat.dist (powSum t₁) (powSum t₂))` ≤ `1 + ε` -/

set_option maxHeartbeats 800000 in
private lemma avg_localMass_dist_le (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ᶠ X : ℕ in atTop,
        let l := Goldbach.Linnik.ell (Goldbach.Y X)
        (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
          if Goldbach.Linnik.powSum t₁ ≠ Goldbach.Linnik.powSum t₂ then
            Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass
              (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))
          else 0) / ((l : ℝ) ^ (2 * K)) ≤ 1 + ε := by
  have hC2_pos : 0 < Goldbach.Linnik.C₂ := by linarith [Goldbach.lk_twin_of.2.1]
  have hC2_lt1 : Goldbach.Linnik.C₂ < 1 := by linarith [Goldbach.lk_twin_of.2.2.1]
  have hsum_ord := Goldbach.lk_order_sum_of.1
  -- Pick finite `D` of eligible numbers so tail of `orderTerm` is `< ε / 8`
  have htail_tend : Tendsto (fun m : ℕ => ∑ d ∈ Finset.range m, Goldbach.Linnik.orderTerm d)
      atTop (𝓝 Goldbach.Linnik.sigma) := hsum_ord.hasSum.tendsto_sum_nat
  obtain ⟨M₀, hM₀⟩ := (htail_tend.eventually (lt_mem_nhds (show Goldbach.Linnik.sigma - ε / 8 < Goldbach.Linnik.sigma by linarith))).exists_forall_of_atTop
  let D : Finset ℕ := (Finset.range M₀).filter Goldbach.Linnik.eligible
  have hD_elig : ∀ d ∈ D, Goldbach.Linnik.eligible d := fun d hd => (Finset.mem_filter.mp hd).2
  have hD_tail : Goldbach.Linnik.sigma - ∑ d ∈ D, Goldbach.Linnik.orderTerm d ≤ ε / 8 := by
    have hsum_eq : ∑ d ∈ D, Goldbach.Linnik.orderTerm d =
        ∑ d ∈ Finset.range M₀, Goldbach.Linnik.orderTerm d := by
      dsimp [D]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hed : Goldbach.Linnik.eligible d
      · rw [if_pos hed]
      · rw [if_neg hed]
        unfold Goldbach.Linnik.orderTerm Goldbach.Linnik.hWeight
        rw [if_neg hed, zero_div]
    rw [hsum_eq]
    linarith [hM₀ M₀ le_rfl]
  -- Pick uniform decay rate `ρ_D < 1` over `d ∈ D`
  have hρ_exists : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ d ∈ D, ∀ K : ℕ, 1 ≤ K → ∀ n : ℕ, Goldbach.Linnik.orbitProb K d n ≤ 1 / (d : ℝ) + ρ ^ K := by
    choose ρf hρ0 hρ1 hρbd using fun (d : D) => orbitProb_le_inv_add_pow (hD_elig d.1 d.2)
    by_cases hDe : D.Nonempty
    · let ρ : ℝ := D.attach.sup' (Finset.Nonempty.attach hDe) ρf
      refine ⟨ρ, ?_, (Finset.sup'_lt_iff _).mpr fun d _ => hρ1 d, fun d hd K hK n => ?_⟩
      · obtain ⟨d0, hd0⟩ := hDe
        exact (hρ0 ⟨d0, hd0⟩).trans (Finset.le_sup' ρf (Finset.mem_attach D ⟨d0, hd0⟩))
      · have hle := hρbd ⟨d, hd⟩ K hK n
        have hρd : ρf ⟨d, hd⟩ ≤ ρ := Finset.le_sup' ρf (Finset.mem_attach D ⟨d, hd⟩)
        have hpow := pow_le_pow_left₀ (hρ0 ⟨d, hd⟩) hρd K
        linarith
    · refine ⟨0, le_rfl, zero_lt_one, fun d hd => absurd ⟨d, hd⟩ hDe⟩
  obtain ⟨ρ, hρ0, hρ1, hρbd⟩ := hρ_exists
  let W_D : ℝ := ∑ d ∈ D, Goldbach.Linnik.hWeight d
  have hWD_nn : 0 ≤ W_D := Finset.sum_nonneg fun d _ => Goldbach.Linnik.hWeight_nonneg d
  have htend_ρ : Tendsto (fun K : ℕ => ρ ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  obtain ⟨K₁, hK₁⟩ := (htend_ρ.eventually (gt_mem_nhds (show 0 < (ε / 4) / (W_D + 1) by positivity))).exists_forall_of_atTop
  -- Choose Rankin parameters `j, K_r` from `lk_arithmetic.2.1`
  obtain ⟨C_h, hCh_pos, hCh_bd⟩ := Goldbach.lk_arithmetic_of.2.1
  obtain ⟨j, hj⟩ := exists_nat_gt (16 * C_h / ε)
  have hj_pos : 0 < j := by
    have : (0 : ℝ) < 16 * C_h / ε := by positivity
    exact_mod_cast this.trans hj
  let K_r : ℝ := 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε + 1
  have hKr1 : 1 ≤ K_r := by
    dsimp [K_r]
    linarith [show 0 ≤ 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε by positivity]
  have hlogKr : 0 ≤ Real.log K_r := Real.log_nonneg hKr1
  refine ⟨max 2 K₁, le_max_left _ _, ?_⟩
  intro K hK
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) (le_trans (le_max_left _ _) hK)
  have hK_ρ : W_D * ρ ^ K ≤ ε / 4 := by
    have hlt := hK₁ K (le_trans (le_max_right _ _) hK)
    have h1 : W_D * ρ ^ K ≤ (W_D + 1) * ρ ^ K :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ0 K)
    have h2 : (W_D + 1) * ρ ^ K < ε / 4 := by
      have := mul_lt_mul_of_pos_left hlt (show 0 < W_D + 1 by positivity)
      have heq : (W_D + 1) * (ε / 4 / (W_D + 1)) = ε / 4 := by field_simp [(show W_D + 1 ≠ 0 by positivity)]
      linarith
    linarith
  let OrdSum : ℝ := ∑ d ∈ D, Goldbach.Linnik.hWeight d * ((K : ℝ) * (Goldbach.Linnik.ord d : ℝ))
  have hOrdSum_nn : 0 ≤ OrdSum := Finset.sum_nonneg fun d _ => by
    have := Goldbach.Linnik.hWeight_nonneg d; positivity
  let M_l : ℝ := max (1 + 16 * C_h * (1 + Real.log K_r) / ε) (1 + 4 * OrdSum / ε)
  have hev := Goldbach.LinnikAssembly.tendsto_Y.eventually
    (Goldbach.LkG.tail_eventually Goldbach.lk_cutoff_of hK1 M_l)
  filter_upwards [hev, eventually_ge_atTop 2] with X hX hX2
  obtain ⟨hl_M, hK2l_lt, hlog_le_l⟩ := hX
  set N := Goldbach.Y X
  set l := Goldbach.Linnik.ell N
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by
    have h1 : 1 ≤ 1 + 16 * C_h * (1 + Real.log K_r) / ε := by
      have : 0 ≤ 16 * C_h * (1 + Real.log K_r) / ε := by positivity
      linarith
    exact h1.trans ((le_max_left _ _).trans hl_M)
  have hl_pos : 0 < l := by exact_mod_cast (show (0 : ℝ) < (l : ℝ) by linarith)
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by dsimp [N, Goldbach.Y]; exact_mod_cast (by omega : 1 ≤ 2 * X)
  let B : ℝ := K_r * (N : ℝ) ^ ((j : ℝ)⁻¹)
  have hNj1 : 1 ≤ (N : ℝ) ^ ((j : ℝ)⁻¹) := Real.one_le_rpow hN_ge1 (by positivity)
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  let S : Finset ℕ := (Finset.Icc 1 ⌊B⌋₊).filter (fun d => d ∉ D)
  -- Show uniform bound for EVERY fixed `t₁ : Fin K → Fin l`
  have hfixed : ∀ t₁ : Fin K → Fin l,
      (∑ t₂ : Fin K → Fin l,
        if Goldbach.Linnik.powSum t₁ ≠ Goldbach.Linnik.powSum t₂ then
          Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass
            (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))
        else 0) / ((l : ℝ) ^ K) ≤ 1 + ε := by
    intro t₁
    set m₁ := Goldbach.Linnik.powSum t₁
    have hlk_pos : (0 : ℝ) < (l : ℝ) ^ K := pow_pos hlR K
    -- For each `t₂` with `m₁ ≠ powSum t₂`, split `localMass (Nat.dist m₁ (powSum t₂))`
    have hterm_le : ∀ t₂ : Fin K → Fin l,
        (if m₁ ≠ Goldbach.Linnik.powSum t₂ then
          Goldbach.Linnik.localMass (Nat.dist m₁ (Goldbach.Linnik.powSum t₂))
        else 0) ≤
        (∑ d ∈ D, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0)) +
        (∑ d ∈ S, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0)) +
        ε / 4 := by
      intro t₂
      by_cases hne : m₁ ≠ Goldbach.Linnik.powSum t₂
      · rw [if_pos hne]
        set h := Nat.dist m₁ (Goldbach.Linnik.powSum t₂)
        have hh_ne : h ≠ 0 := by unfold h Nat.dist; omega
        have hh_le_N : h ≤ N := by
          have h1 : m₁ ≤ K * 2 ^ l := Goldbach.LinnikAssembly.powSum_le t₁
          have h2 : Goldbach.Linnik.powSum t₂ ≤ K * 2 ^ l := Goldbach.LinnikAssembly.powSum_le t₂
          have h3 : h ≤ max m₁ (Goldbach.Linnik.powSum t₂) := by
            unfold h Nat.dist; omega
          exact h3.trans ((max_le h1 h2).trans hK2l_lt.le)
        rw [Goldbach.LkG.localMass_split hh_ne D hB_pos.le]
        have hdvd_iff : ∀ d : ℕ, d ∣ h ↔ m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] := by
          intro d
          rcases le_total m₁ (Goldbach.Linnik.powSum t₂) with hle | hle
          · have : h = Goldbach.Linnik.powSum t₂ - m₁ := Nat.dist_eq_sub_of_le hle
            rw [this, ← Nat.modEq_iff_dvd' hle]
          · have : h = m₁ - Goldbach.Linnik.powSum t₂ := Nat.dist_eq_sub_of_le_right hle
            rw [this, Nat.ModEq.comm, ← Nat.modEq_iff_dvd' hle]
        have hD_eq : ∑ d ∈ D, (if d ∣ h then Goldbach.Linnik.hWeight d else 0) =
            ∑ d ∈ D, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_; simp only [hdvd_iff d]; split_ifs <;> ring
        have hS_eq : ∑ d ∈ S, (if d ∣ h then Goldbach.Linnik.hWeight d else 0) =
            ∑ d ∈ S, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_; simp only [hdvd_iff d]; split_ifs <;> ring
        have htail_le : ∑ d ∈ h.divisors.filter (fun d : ℕ => d ∉ D ∧ B < (d : ℝ)), Goldbach.Linnik.hWeight d ≤ ε / 4 := by
          calc ∑ d ∈ h.divisors.filter (fun d : ℕ => d ∉ D ∧ B < (d : ℝ)), Goldbach.Linnik.hWeight d
              ≤ ∑ d ∈ h.divisors.filter (fun d : ℕ => B < (d : ℝ)), Goldbach.Linnik.hWeight d :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
                  simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2⟩)
                  (fun d _ _ => Goldbach.Linnik.hWeight_nonneg d)
            _ ≤ 6 ^ (6 ^ j + 1) * (N : ℝ) ^ ((j : ℝ)⁻¹) / B :=
                Goldbach.LkG.rankin_tail hh_ne hh_le_N hj_pos hB_pos
            _ ≤ ε / 4 := by
                rw [div_le_iff₀ hB_pos]
                dsimp only [B]
                have hKe : (6 : ℝ) ^ (6 ^ j + 1) ≤ ε / 4 * K_r := by
                  dsimp only [K_r]
                  have heq : 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε * ε = 4 * (6 : ℝ) ^ (6 ^ j + 1) := by field_simp [hε.ne']
                  nlinarith
                nlinarith [hNj1]
        rw [hD_eq, hS_eq]
        linarith
      · rw [if_neg hne]
        have h1 : 0 ≤ ∑ d ∈ D, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun d _ => mul_nonneg (Goldbach.Linnik.hWeight_nonneg d) (by split_ifs <;> norm_num)
        have h2 : 0 ≤ ∑ d ∈ S, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun d _ => mul_nonneg (Goldbach.Linnik.hWeight_nonneg d) (by split_ifs <;> norm_num)
        linarith
    have hrp : ∀ d : ℕ, (∑ t₂ : Fin K → Fin l,
        (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0)) / ((l : ℝ) ^ K) =
        Goldbach.Linnik.residueProb l K d m₁ := by
      intro d
      unfold Goldbach.Linnik.residueProb
      rw [Finset.sum_boole]
    have hsum_all : (∑ t₂ : Fin K → Fin l,
        if m₁ ≠ Goldbach.Linnik.powSum t₂ then
          Goldbach.Linnik.localMass (Nat.dist m₁ (Goldbach.Linnik.powSum t₂))
        else 0) / ((l : ℝ) ^ K) ≤
        (∑ d ∈ D, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁) +
        (∑ d ∈ S, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁) +
        ε / 4 := by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t₂ _ => hterm_le t₂
      have hdiv := div_le_div_of_nonneg_right hs hlk_pos.le
      have hcard_univ : ((Finset.univ : Finset (Fin K → Fin l)).card : ℝ) = (l : ℝ) ^ K := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
      have hR : (∑ t₂ : Fin K → Fin l,
            ((∑ d ∈ D, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0)) +
             (∑ d ∈ S, Goldbach.Linnik.hWeight d * (if m₁ ≡ Goldbach.Linnik.powSum t₂ [MOD d] then (1 : ℝ) else 0)) +
             ε / 4)) / ((l : ℝ) ^ K) =
          (∑ d ∈ D, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁) +
          (∑ d ∈ S, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁) + ε / 4 := by
        simp only [Finset.sum_add_distrib, add_div]
        congr 1
        · congr 1
          · rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc, hrp d]
          · rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc, hrp d]
        · rw [Finset.sum_const, nsmul_eq_mul, hcard_univ, mul_div_cancel_left₀ _ hlk_pos.ne']
      linarith [hdiv, hR]
    -- Bound the `D` sum
    have hD_bd : ∑ d ∈ D, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁ ≤
        (∑ d ∈ D, Goldbach.Linnik.hWeight d / (d : ℝ)) + ε / 4 + ε / 4 := by
      have h1 : ∑ d ∈ D, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁ ≤
          ∑ d ∈ D, Goldbach.Linnik.hWeight d *
            (1 / (d : ℝ) + ρ ^ K + (K : ℝ) * (Goldbach.Linnik.ord d : ℝ) / (l : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        apply mul_le_mul_of_nonneg_left _ (Goldbach.Linnik.hWeight_nonneg d)
        have horb := (abs_sub_le_iff.mp (Goldbach.lk_orbit_of l K d m₁ hl_pos (hD_elig d hd))).1
        have hdec := hρbd d hd K hK1 m₁
        linarith
      have h2 : (∑ d ∈ D, Goldbach.Linnik.hWeight d *
            (1 / (d : ℝ) + ρ ^ K + (K : ℝ) * (Goldbach.Linnik.ord d : ℝ) / (l : ℝ))) =
          (∑ d ∈ D, Goldbach.Linnik.hWeight d / (d : ℝ)) + W_D * ρ ^ K + OrdSum / (l : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun d _ => by ring
          · rw [← Finset.sum_mul]
        · rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun d _ => by ring
      have h3 : OrdSum / (l : ℝ) ≤ ε / 4 := by
        rw [div_le_iff₀ hlR]
        have hl2 : 1 + 4 * OrdSum / ε ≤ (l : ℝ) := (le_max_right _ _).trans hl_M
        have heq : (4 * OrdSum / ε) * (ε / 4) = OrdSum := by field_simp [hε.ne']
        nlinarith
      linarith [h1, h2, h3, hK_ρ]
    -- Bound the `S` sum
    have hS_bd : ∑ d ∈ S, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁ ≤
        ε / 8 + ε / 8 := by
      have h1 : ∑ d ∈ S, Goldbach.Linnik.hWeight d * Goldbach.Linnik.residueProb l K d m₁ ≤
          ∑ d ∈ S, (Goldbach.Linnik.orderTerm d + Goldbach.Linnik.hWeight d / (l : ℝ)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        by_cases hed : Goldbach.Linnik.eligible d
        · have hinv := Goldbach.LkG.residueProb_le_inv hed hl_pos hK1 m₁
          have hmul := mul_le_mul_of_nonneg_left hinv (Goldbach.Linnik.hWeight_nonneg d)
          unfold Goldbach.Linnik.orderTerm
          linarith [show Goldbach.Linnik.hWeight d * (1 / (Goldbach.Linnik.ord d : ℝ) + 1 / (l : ℝ)) =
            Goldbach.Linnik.hWeight d / (Goldbach.Linnik.ord d : ℝ) + Goldbach.Linnik.hWeight d / (l : ℝ) by ring]
        · unfold Goldbach.Linnik.orderTerm Goldbach.Linnik.hWeight
          rw [if_neg hed]; simp
      rw [Finset.sum_add_distrib, ← Finset.sum_div] at h1
      have hord_S : ∑ d ∈ S, Goldbach.Linnik.orderTerm d ≤ ε / 8 := by
        have hdisj : Disjoint D S := Finset.disjoint_right.mpr fun d hd => (Finset.mem_filter.mp hd).2
        have hunion := hsum_ord.sum_le_tsum (D ∪ S) (fun d _ => Goldbach.Linnik.orderTerm_nonneg d)
        rw [Finset.sum_union hdisj] at hunion
        change (∑ d ∈ D, Goldbach.Linnik.orderTerm d) + (∑ d ∈ S, Goldbach.Linnik.orderTerm d) ≤
          Goldbach.Linnik.sigma at hunion
        linarith [hD_tail]
      have hW_S : (∑ d ∈ S, Goldbach.Linnik.hWeight d) / (l : ℝ) ≤ ε / 8 := by
        have hfl_pos : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hsub : ∑ d ∈ S, Goldbach.Linnik.hWeight d ≤ ∑ d ∈ Finset.Icc 1 ⌊B⌋₊, Goldbach.Linnik.hWeight d :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => Goldbach.Linnik.hWeight_nonneg d
        have hlogB : Real.log (⌊B⌋₊ : ℝ) ≤ Real.log K_r + Real.log (N : ℝ) / (j : ℝ) := by
          have hfl_le : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB_pos.le
          have h1' : Real.log (⌊B⌋₊ : ℝ) ≤ Real.log B := Real.log_le_log (by exact_mod_cast hfl_pos) hfl_le
          have h2' : Real.log B = Real.log K_r + Real.log (N : ℝ) / (j : ℝ) := by
            dsimp only [B]
            rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne',
              Real.log_rpow (by linarith), div_eq_mul_inv, mul_comm]
          linarith
        have hCh : ∑ d ∈ S, Goldbach.Linnik.hWeight d ≤ C_h * (1 + Real.log K_r) + C_h * Real.log (N : ℝ) / (j : ℝ) := by
          have hb := hCh_bd ⌊B⌋₊ hfl_pos
          have hmono := mul_le_mul_of_nonneg_left (show 1 + Real.log (⌊B⌋₊ : ℝ) ≤ 1 + Real.log K_r + Real.log (N : ℝ) / (j : ℝ) by linarith) hCh_pos.le
          have hdist : C_h * (1 + Real.log K_r + Real.log (N : ℝ) / (j : ℝ)) =
              C_h * (1 + Real.log K_r) + C_h * Real.log (N : ℝ) / (j : ℝ) := by ring
          linarith only [hsub, hb, hmono, hdist]
        rw [div_le_iff₀ hlR]
        have hpartA : C_h * (1 + Real.log K_r) ≤ (ε / 16) * (l : ℝ) := by
          have hl1 : 1 + 16 * C_h * (1 + Real.log K_r) / ε ≤ (l : ℝ) := (le_max_left _ _).trans hl_M
          have heq : (16 * C_h * (1 + Real.log K_r) / ε) * (ε / 16) = C_h * (1 + Real.log K_r) := by field_simp [hε.ne']
          nlinarith
        have hpartB : C_h * Real.log (N : ℝ) / (j : ℝ) ≤ (ε / 16) * (l : ℝ) := by
          have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
          rw [div_le_iff₀ hjR]
          have hC_j : C_h ≤ (ε / 16) * (j : ℝ) := by
            have := (div_lt_iff₀ hε).mp hj
            linarith
          have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
          calc C_h * Real.log (N : ℝ) ≤ ((ε / 16) * (j : ℝ)) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right hC_j hlog_nn
            _ ≤ ((ε / 16) * (j : ℝ)) * (l : ℝ) :=
                mul_le_mul_of_nonneg_left hlog_le_l (by positivity)
            _ = (ε / 16) * (l : ℝ) * (j : ℝ) := by ring
        linarith
      linarith [h1, hord_S, hW_S]
    -- Multiply by `C₂`
    have hC2_sum : Goldbach.Linnik.C₂ * ((∑ t₂ : Fin K → Fin l,
        if m₁ ≠ Goldbach.Linnik.powSum t₂ then
          Goldbach.Linnik.localMass (Nat.dist m₁ (Goldbach.Linnik.powSum t₂))
        else 0) / ((l : ℝ) ^ K)) ≤ 1 + ε := by
      have hmul := mul_le_mul_of_nonneg_left (show (∑ t₂ : Fin K → Fin l,
          if m₁ ≠ Goldbach.Linnik.powSum t₂ then
            Goldbach.Linnik.localMass (Nat.dist m₁ (Goldbach.Linnik.powSum t₂))
          else 0) / ((l : ℝ) ^ K) ≤
          (∑ d ∈ D, Goldbach.Linnik.hWeight d / (d : ℝ)) + ε by linarith [hsum_all, hD_bd, hS_bd]) hC2_pos.le
      have hD1 := C2_mul_sum_hWeight_div_le_one D hD_elig
      nlinarith [hmul, hD1, hC2_lt1, hε]
    have hlhs : (∑ t₂ : Fin K → Fin l,
        if m₁ ≠ Goldbach.Linnik.powSum t₂ then
          Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass (Nat.dist m₁ (Goldbach.Linnik.powSum t₂))
        else 0) / ((l : ℝ) ^ K) =
        Goldbach.Linnik.C₂ * ((∑ t₂ : Fin K → Fin l,
          if m₁ ≠ Goldbach.Linnik.powSum t₂ then
            Goldbach.Linnik.localMass (Nat.dist m₁ (Goldbach.Linnik.powSum t₂))
          else 0) / ((l : ℝ) ^ K)) := by
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun t₂ _ => ?_; split_ifs <;> ring
    linarith [hlhs, hC2_sum]
  -- Average `hfixed` over `t₁ : Fin K → Fin l`
  have hlk_pos : (0 : ℝ) < (l : ℝ) ^ K := pow_pos hlR K
  have hcard_univ : ((Finset.univ : Finset (Fin K → Fin l)).card : ℝ) = (l : ℝ) ^ K := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have h2K : (l : ℝ) ^ (2 * K) = (l : ℝ) ^ K * (l : ℝ) ^ K := by rw [two_mul, pow_add]
  dsimp only
  rw [h2K, ← div_div, Finset.sum_div]
  calc (∑ t₁ : Fin K → Fin l, (∑ t₂ : Fin K → Fin l,
          if Goldbach.Linnik.powSum t₁ ≠ Goldbach.Linnik.powSum t₂ then
            Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass
              (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))
          else 0) / (l : ℝ) ^ K) / (l : ℝ) ^ K
      ≤ (∑ _t₁ : Fin K → Fin l, (1 + ε)) / (l : ℝ) ^ K :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun t₁ _ => hfixed t₁) hlk_pos.le
    _ = 1 + ε := by rw [Finset.sum_const, nsmul_eq_mul, hcard_univ, mul_div_cancel_left₀ _ hlk_pos.ne']

/-! ### 4. Diagonal pair count `powSum t₁ = powSum t₂` ≤ `2 * l ^ (2 * K - 2)` -/

private lemma two_pow_add_eq_iff {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have h1 : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hac | hca
    · have hdvd1 : 2 ^ (a + 1) ∣ 2 ^ c + 2 ^ d :=
        dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
      rw [← heq] at hdvd1
      by_cases hab' : a = b
      · subst hab'
        have heq2 : 2 ^ (a + 1) = 2 ^ c + 2 ^ d := by
          have : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by ring
          omega
        have hle_c : 2 ^ (a + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos_d : 0 < 2 ^ d := Nat.two_pow_pos d
        omega
      · have hdvd_b : 2 ^ (a + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
        have hdvd_a : 2 ^ (a + 1) ∣ 2 ^ a := (Nat.dvd_add_left hdvd_b).mp hdvd1
        have hle := Nat.le_of_dvd (Nat.two_pow_pos a) hdvd_a
        have hlt : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
    · have hdvd1 : 2 ^ (c + 1) ∣ 2 ^ a + 2 ^ b :=
        dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
      rw [heq] at hdvd1
      by_cases hcd' : c = d
      · subst hcd'
        have heq2 : 2 ^ (c + 1) = 2 ^ a + 2 ^ b := by
          have : 2 ^ c + 2 ^ c = 2 ^ (c + 1) := by ring
          omega
        have hle_a : 2 ^ (c + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos_b : 0 < 2 ^ b := Nat.two_pow_pos b
        omega
      · have hdvd_d : 2 ^ (c + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 (by omega)
        have hdvd_c : 2 ^ (c + 1) ∣ 2 ^ c := (Nat.dvd_add_left hdvd_d).mp hdvd1
        have hle := Nat.le_of_dvd (Nat.two_pow_pos c) hdvd_c
        have hlt : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
  subst h1
  have hbd : 2 ^ b = 2 ^ d := by omega
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) hbd⟩

private lemma card_pair_two_pow_eq_le (l C : ℕ) :
    ((Finset.univ : Finset (Fin l × Fin l)).filter
      (fun p => 2 ^ (p.1.val + 1) + 2 ^ (p.2.val + 1) = C)).card ≤ 2 := by
  set S := (Finset.univ : Finset (Fin l × Fin l)).filter
    (fun p => 2 ^ (p.1.val + 1) + 2 ^ (p.2.val + 1) = C)
  rcases S.eq_empty_or_nonempty with hemp | ⟨p0, hp0⟩
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le 2
  · have hp0_eq : 2 ^ (p0.1.val + 1) + 2 ^ (p0.2.val + 1) = C := (Finset.mem_filter.mp hp0).2
    have hsub : S ⊆ {p0, (p0.2, p0.1)} := by
      intro p hp
      have hp_eq : 2 ^ (p.1.val + 1) + 2 ^ (p.2.val + 1) = C := (Finset.mem_filter.mp hp).2
      have hcomb : 2 ^ (p.1.val + 1) + 2 ^ (p.2.val + 1) = 2 ^ (p0.1.val + 1) + 2 ^ (p0.2.val + 1) :=
        hp_eq.trans hp0_eq.symm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases le_total p.1.val p.2.val with h12 | h21
      · rcases le_total p0.1.val p0.2.val with h01 | h02
        · obtain ⟨ha, hb⟩ := two_pow_add_eq_iff (by omega) (by omega) hcomb
          left; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · have hcomb' : 2 ^ (p.1.val + 1) + 2 ^ (p.2.val + 1) = 2 ^ (p0.2.val + 1) + 2 ^ (p0.1.val + 1) := by omega
          obtain ⟨ha, hb⟩ := two_pow_add_eq_iff (by omega) (by omega) hcomb'
          right; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      · rcases le_total p0.1.val p0.2.val with h01 | h02
        · have hcomb' : 2 ^ (p.2.val + 1) + 2 ^ (p.1.val + 1) = 2 ^ (p0.1.val + 1) + 2 ^ (p0.2.val + 1) := by omega
          obtain ⟨ha, hb⟩ := two_pow_add_eq_iff (by omega) (by omega) hcomb'
          right; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        · have hcomb' : 2 ^ (p.2.val + 1) + 2 ^ (p.1.val + 1) = 2 ^ (p0.2.val + 1) + 2 ^ (p0.1.val + 1) := by omega
          obtain ⟨ha, hb⟩ := two_pow_add_eq_iff (by omega) (by omega) hcomb'
          left; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

private lemma card_powSum_eq_le {K l : ℕ} (hK : 2 ≤ K) (C : ℕ) :
    ((Finset.univ : Finset (Fin K → Fin l)).filter (fun t => Goldbach.Linnik.powSum t = C)).card ≤
      2 * l ^ (K - 2) := by
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let tail : Fin (K - 2) → Fin K := fun j => ⟨j.val + 2, by omega⟩
  let proj : (Fin K → Fin l) → (Fin (K - 2) → Fin l) := fun t j => t (tail j)
  let Tset := (Finset.univ : Finset (Fin K → Fin l)).filter (fun t => Goldbach.Linnik.powSum t = C)
  have hfib : Tset.card = ∑ r : Fin (K - 2) → Fin l, (Tset.filter (fun t => proj t = r)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  have hbound : ∀ r : Fin (K - 2) → Fin l, (Tset.filter (fun t => proj t = r)).card ≤ 2 := by
    intro r
    let Rsum : ℕ := ∑ j : Fin (K - 2), 2 ^ ((r j).val + 1)
    by_cases hRC : Rsum ≤ C
    · have hinj : Set.InjOn (fun t : Fin K → Fin l => (t i0, t i1))
          ((Tset.filter (fun t => proj t = r)) : Set (Fin K → Fin l)) := by
        intro t1 ht1 t2 ht2 hpair
        have hr1 : proj t1 = r := (Finset.mem_filter.mp ht1).2
        have hr2 : proj t2 = r := (Finset.mem_filter.mp ht2).2
        have hp0 : t1 i0 = t2 i0 := congrArg Prod.fst hpair
        have hp1 : t1 i1 = t2 i1 := congrArg Prod.snd hpair
        funext j
        by_cases hj0 : j.val = 0
        · have : j = i0 := Fin.ext hj0; rw [this, hp0]
        · by_cases hj1 : j.val = 1
          · have : j = i1 := Fin.ext hj1; rw [this, hp1]
          · let j' : Fin (K - 2) := ⟨j.val - 2, by omega⟩
            have hj_eq : tail j' = j := Fin.ext (by dsimp [tail, j']; omega)
            have h1 := congrFun hr1 j'
            have h2 := congrFun hr2 j'
            dsimp only [proj] at h1 h2
            rw [hj_eq] at h1 h2
            exact h1.trans h2.symm
      have hmaps : Set.MapsTo (fun t : Fin K → Fin l => (t i0, t i1))
          ((Tset.filter (fun t => proj t = r)) : Set (Fin K → Fin l))
          (((Finset.univ : Finset (Fin l × Fin l)).filter
            (fun p => 2 ^ (p.1.val + 1) + 2 ^ (p.2.val + 1) = C - Rsum)) : Set (Fin l × Fin l)) := by
        intro t ht
        have hT := Finset.mem_filter.mp ht
        have hsum : Goldbach.Linnik.powSum t = C := (Finset.mem_filter.mp hT.1).2
        have hr : proj t = r := hT.2
        have hsplit : Goldbach.Linnik.powSum t = 2 ^ ((t i0).val + 1) + 2 ^ ((t i1).val + 1) + Rsum := by
          unfold Goldbach.Linnik.powSum
          have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin K)) (fun i => 2 ^ ((t i).val + 1)) (Finset.mem_univ i0)).symm
          have h2 := (Finset.add_sum_erase (Finset.univ.erase i0) (fun i => 2 ^ ((t i).val + 1))
            (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)).symm
          rw [h1, h2, ← add_assoc]
          congr 1
          dsimp only [Rsum]
          refine (Finset.sum_bij (fun (j : Fin (K - 2)) _ => tail j) ?_ ?_ ?_ ?_).symm
          · intro j _
            exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [tail, i1] at this; omega,
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [tail, i0] at this; omega,
                Finset.mem_univ _⟩⟩
          · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [tail] at this; omega)
          · intro i hi
            have hi1' : i ≠ i1 := (Finset.mem_erase.mp hi).1
            have hi0' : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hv0 : i.val ≠ 0 := fun h => hi0' (Fin.ext h)
            have hv1 : i.val ≠ 1 := fun h => hi1' (Fin.ext h)
            exact ⟨⟨i.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [tail]; omega)⟩
          · intro j _
            have := congrFun hr j
            dsimp only [proj] at this
            rw [this]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (card_pair_two_pow_eq_le l (C - Rsum))
    · have hemp : Tset.filter (fun t => proj t = r) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun t ht hr => hRC ?_
        have hsum : Goldbach.Linnik.powSum t = C := (Finset.mem_filter.mp ht).2
        rw [← hsum]
        unfold Goldbach.Linnik.powSum
        calc Rsum = ∑ j : Fin (K - 2), 2 ^ ((t (tail j)).val + 1) := by
              dsimp only [Rsum]
              refine Finset.sum_congr rfl fun j _ => by rw [← congrFun hr j]
          _ = ∑ i ∈ Finset.univ.image tail, 2 ^ ((t i).val + 1) := by
              rw [Finset.sum_image]
              intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [tail] at this; omega)
          _ ≤ ∑ i : Fin K, 2 ^ ((t i).val + 1) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le 2
  calc ∑ r : Fin (K - 2) → Fin l, (Tset.filter (fun t => proj t = r)).card
      ≤ ∑ _r : Fin (K - 2) → Fin l, 2 := Finset.sum_le_sum fun r _ => hbound r
    _ = 2 * l ^ (K - 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul, mul_comm]

/-! ### 5. Model first and second moments on `I = Icc (K * 2^l + 1) (Y X)` -/

private lemma sum_modelR_odd_Ioc_approx {Q0 A B : ℕ} (hQ2 : 2 ≤ Q0) (hAB : A ≤ B) :
    |(∑ m ∈ (Finset.Ioc A B).filter Odd, Goldbach.modelR Q0 m) - ((B : ℝ) - (A : ℝ))| ≤
      Goldbach.weightTotal Q0 := by
  have hexp : ∑ m ∈ (Finset.Ioc A B).filter Odd, Goldbach.modelR Q0 m =
      ∑ d ∈ Finset.Icc 1 Q0, Goldbach.modelWeight Q0 d *
        ((((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℕ) : ℝ) := by
    unfold Goldbach.modelR
    simp_rw [Finset.sum_filter (s := Finset.Icc 1 Q0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hodd_sum : ∑ d ∈ (Finset.Icc 1 Q0).filter Odd, Goldbach.modelWeight Q0 d / (d : ℝ) = 2 := by
    have h1 := Goldbach.modelWeight_key Q0 1 one_pos
    have h2 := Goldbach.modelWeight_key Q0 2 (by decide)
    rw [if_pos (by omega : 1 ≤ Q0)] at h1
    rw [if_pos hQ2] at h2
    have hmu1 : ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) / (Nat.totient 1 : ℝ) = 1 := by simp
    have hmu2 : ((ArithmeticFunction.moebius 2 : ℤ) : ℝ) / (Nat.totient 2 : ℝ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two]
      norm_num
    rw [hmu1] at h1
    rw [hmu2] at h2
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Q0) (fun d => 2 ∣ d)
      (fun d => Goldbach.modelWeight Q0 d / (d : ℝ))
    have hall : (Finset.Icc 1 Q0).filter (fun d => 1 ∣ d) = Finset.Icc 1 Q0 := by
      ext d; simp
    have hnot2 : (Finset.Icc 1 Q0).filter (fun d => ¬ 2 ∣ d) = (Finset.Icc 1 Q0).filter Odd := by
      ext d
      simp only [Finset.mem_filter, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero, and_congr_right_iff]
      intro _; omega
    rw [hall] at h1
    rw [hnot2] at hsplit
    linarith [h1, h2, hsplit]
  have hmain : ((B : ℝ) - (A : ℝ)) =
      ∑ d ∈ Finset.Icc 1 Q0, Goldbach.modelWeight Q0 d *
        (if Odd d then ((B : ℝ) - (A : ℝ)) / (2 * (d : ℝ)) else 0) := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    have heq : ∑ d ∈ (Finset.Icc 1 Q0).filter Odd, Goldbach.modelWeight Q0 d * (((B : ℝ) - (A : ℝ)) / (2 * (d : ℝ))) =
        (((B : ℝ) - (A : ℝ)) / 2) * ∑ d ∈ (Finset.Icc 1 Q0).filter Odd, Goldbach.modelWeight Q0 d / (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [heq, hodd_sum]; ring
  rw [hexp, hmain, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Finset.Icc 1 Q0,
      |Goldbach.modelWeight Q0 d * ((((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℕ) : ℝ) -
        Goldbach.modelWeight Q0 d * (if Odd d then ((B : ℝ) - (A : ℝ)) / (2 * (d : ℝ)) else 0)| ≤
      |Goldbach.modelWeight Q0 d| := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← mul_sub, abs_mul]
    by_cases hodd : Odd d
    · rw [if_pos hodd]
      have hfilt : (Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m) =
          (Finset.Ioc A B).filter (fun m => m ≡ 0 [MOD d] ∧ m ≡ 1 [MOD 2]) := by
        ext m; simp only [Finset.mem_filter, Nat.odd_iff, Nat.ModEq, Nat.zero_mod, Nat.one_mod]
        constructor
        · rintro ⟨hm, ho, hdvd⟩; exact ⟨hm, Nat.mod_eq_zero_of_dvd hdvd, ho⟩
        · rintro ⟨hm, h0, h1⟩; exact ⟨hm, h1, Nat.dvd_of_mod_eq_zero h0⟩
      rw [hfilt]
      have hcp := Goldbach.ModelCount.card_pair_bound A B d 2 1 (by omega) (by decide) hAB
      have hgterm : Goldbach.ModelCount.gterm d 2 1 = 1 / (2 * (d : ℝ)) := by
        unfold Goldbach.ModelCount.gterm
        have hgcd : Nat.gcd d 2 = 1 := Nat.coprime_two_right.mpr hodd
        rw [hgcd, if_pos (one_dvd 1)]
        push_cast; ring
      rw [hgterm, mul_one_div] at hcp
      calc |Goldbach.modelWeight Q0 d| *
            |((((Finset.Ioc A B).filter (fun m => m ≡ 0 [MOD d] ∧ m ≡ 1 [MOD 2])).card : ℕ) : ℝ) -
              ((B : ℝ) - (A : ℝ)) / (2 * (d : ℝ))|
          ≤ |Goldbach.modelWeight Q0 d| * 1 := mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
        _ = |Goldbach.modelWeight Q0 d| := mul_one _
    · rw [if_neg hodd]
      have hemp : (Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun m _ hm => hodd ?_
        have h2d : 2 ∣ d := by
          rw [Nat.odd_iff] at hodd; omega
        have h2m : 2 ∣ m := h2d.trans hm.2
        have hmo := hm.1
        rw [Nat.odd_iff] at hmo; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, sub_zero, abs_zero, mul_zero]
      exact abs_nonneg _
  calc |∑ d ∈ Finset.Icc 1 Q0,
          (Goldbach.modelWeight Q0 d *
            ((((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℕ) : ℝ) -
          Goldbach.modelWeight Q0 d *
            (if Odd d then ((B : ℝ) - (A : ℝ)) / (2 * (d : ℝ)) else 0))|
      ≤ ∑ d ∈ Finset.Icc 1 Q0,
          |Goldbach.modelWeight Q0 d *
            ((((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℕ) : ℝ) -
          Goldbach.modelWeight Q0 d *
            (if Odd d then ((B : ℝ) - (A : ℝ)) / (2 * (d : ℝ)) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 Q0, |Goldbach.modelWeight Q0 d| := Finset.sum_le_sum hterm
    _ = Goldbach.weightTotal Q0 := rfl

private lemma sum_modelR_pair_Ioc_approx (Q0 A B a b : ℕ) (hAB : A ≤ B) (ha : a ≤ A) (hb : b ≤ A) :
    |(∑ n ∈ Finset.Ioc A B, Goldbach.modelR Q0 (n - a) * Goldbach.modelR Q0 (n - b)) -
        ((B : ℝ) - (A : ℝ)) * Goldbach.ModelCount.sing Q0 (Nat.dist a b)| ≤
      (Goldbach.weightTotal Q0) ^ 2 := by
  -- Reduce by symmetry to `a ≤ b`, setting `m = n - b`, `h = b - a = Nat.dist a b`
  have hsym : ∀ u v : ℕ, u ≤ A → v ≤ A → u ≤ v →
      |(∑ n ∈ Finset.Ioc A B, Goldbach.modelR Q0 (n - u) * Goldbach.modelR Q0 (n - v)) -
          ((B : ℝ) - (A : ℝ)) * Goldbach.ModelCount.sing Q0 (v - u)| ≤
        (Goldbach.weightTotal Q0) ^ 2 := by
    intro u v hu hv huv
    set h := v - u
    have hshift : ∑ n ∈ Finset.Ioc A B, Goldbach.modelR Q0 (n - u) * Goldbach.modelR Q0 (n - v) =
        ∑ m ∈ Finset.Ioc (A - v) (B - v), Goldbach.modelR Q0 m * Goldbach.modelR Q0 (m + h) := by
      refine Finset.sum_bij (fun n _ => n - v) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro n1 hn1 n2 hn2 heq
        have h1 := (Finset.mem_Ioc.mp hn1).1
        have h2 := (Finset.mem_Ioc.mp hn2).1
        omega
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
        exact ⟨m + v, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have h1 := (Finset.mem_Ioc.mp hn).1
        have heq : n - v + h = n - u := by omega
        rw [heq, mul_comm]
    rw [hshift]
    have hexp : ∑ m ∈ Finset.Ioc (A - v) (B - v), Goldbach.modelR Q0 m * Goldbach.modelR Q0 (m + h) =
        ∑ d1 ∈ Finset.Icc 1 Q0, ∑ d2 ∈ Finset.Icc 1 Q0,
          Goldbach.modelWeight Q0 d1 * Goldbach.modelWeight Q0 d2 *
            ((((Finset.Ioc (A - v) (B - v)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h)).card : ℕ) : ℝ) := by
      simp_rw [Goldbach.modelR]
      exact Goldbach.ModelCount.pair_expand _ (Finset.Icc 1 Q0) (fun m => m) (fun m => m + h)
        (Goldbach.modelWeight Q0)
    rw [hexp]
    unfold Goldbach.ModelCount.sing
    have hdiff : ∀ d1 ∈ Finset.Icc 1 Q0, ∀ d2 ∈ Finset.Icc 1 Q0,
        |((((Finset.Ioc (A - v) (B - v)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h)).card : ℕ) : ℝ) -
          ((B : ℝ) - (A : ℝ)) * Goldbach.ModelCount.gterm d1 d2 h| ≤ 1 := by
      intro d1 hd1 d2 hd2
      have h1 : 0 < d1 := (Finset.mem_Icc.mp hd1).1
      have h2 : 0 < d2 := (Finset.mem_Icc.mp hd2).1
      have hle : h ≤ d2 * h := Nat.le_mul_of_pos_left h h2
      have hset : (Finset.Ioc (A - v) (B - v)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h) =
          (Finset.Ioc (A - v) (B - v)).filter (fun m => m ≡ 0 [MOD d1] ∧ m ≡ d2 * h - h [MOD d2]) := by
        ext m
        have key : d2 ∣ m + h ↔ m ≡ d2 * h - h [MOD d2] := by
          have hz : d2 * h ≡ 0 [MOD d2] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d2 h)
          constructor
          · intro hd
            have e1 : m + h ≡ (d2 * h - h) + h [MOD d2] := by
              rw [Nat.sub_add_cancel hle]
              exact (Nat.modEq_zero_iff_dvd.mpr hd).trans hz.symm
            exact Nat.ModEq.add_right_cancel' h e1
          · intro hm
            have e1 : m + h ≡ (d2 * h - h) + h [MOD d2] := Nat.ModEq.add_right h hm
            rw [Nat.sub_add_cancel hle] at e1
            exact Nat.modEq_zero_iff_dvd.mp (e1.trans hz)
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, hd1, hd2⟩ => ⟨hm, Nat.modEq_zero_iff_dvd.mpr hd1, key.mp hd2⟩,
          fun ⟨hm, hd1, hd2⟩ => ⟨hm, Nat.modEq_zero_iff_dvd.mp hd1, key.mpr hd2⟩⟩
      rw [hset]
      have hb' := Goldbach.ModelCount.card_pair_bound (A - v) (B - v) d1 d2 (d2 * h - h) h1 h2 (by omega)
      have hiff : Nat.gcd d1 d2 ∣ d2 * h - h ↔ Nat.gcd d1 d2 ∣ h :=
        Nat.dvd_sub_iff_right hle (Dvd.dvd.mul_right (Nat.gcd_dvd_right d1 d2) h)
      have hlen : ((B - v : ℕ) : ℝ) - ((A - v : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hv]; ring
      rw [hlen, Goldbach.ModelCount.gterm_congr d1 d2 _ _ hiff] at hb'
      exact hb'
    have hq := Goldbach.ModelCount.quad_error (Finset.Icc 1 Q0) (Goldbach.modelWeight Q0)
      (fun d1 d2 => ((((Finset.Ioc (A - v) (B - v)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h)).card : ℕ) : ℝ))
      (fun d1 d2 => Goldbach.ModelCount.gterm d1 d2 h) ((B : ℝ) - (A : ℝ)) 1 hdiff
    simpa [one_mul, Goldbach.weightTotal] using hq
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact hsym a b ha hb hab
  · rw [Nat.dist_eq_sub_of_le_right hba]
    have hcomm : ∑ n ∈ Finset.Ioc A B, Goldbach.modelR Q0 (n - a) * Goldbach.modelR Q0 (n - b) =
        ∑ n ∈ Finset.Ioc A B, Goldbach.modelR Q0 (n - b) * Goldbach.modelR Q0 (n - a) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    exact hsym b a hb ha hba

set_option maxHeartbeats 800000 in
theorem model_L2_close_to_two (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ᶠ X : ℕ in atTop,
        let l := Goldbach.Linnik.ell (Goldbach.Y X)
        let I := Finset.Icc (K * 2 ^ l + 1) (Goldbach.Y X)
        ∑ n ∈ I.filter Odd, (modelAvg X K n - 2) ^ 2 ≤ δ * (Goldbach.Y X : ℝ) := by
  have hε_pos : 0 < δ / 8 := by positivity
  obtain ⟨K₀, hK₀2, hmass⟩ := avg_localMass_dist_le (δ / 8) hε_pos
  refine ⟨K₀, hK₀2, ?_⟩
  intro K hK
  have hK2 : 2 ≤ K := le_trans hK₀2 hK
  have hK1 : 1 ≤ K := by omega
  have hev_tail := Goldbach.LinnikAssembly.tendsto_Y.eventually
    (Goldbach.LkG.tail_eventually Goldbach.lk_cutoff_of hK1 1)
  have hev_arith := Goldbach.lk_arithmetic_of.2.2 (δ / 8) hε_pos
  have hev_mass := hmass K hK
  -- Asymptotic smallness of `weightTotal(Q₀ X)^2 / X` and `log(2X) / l^2`
  have hwt_small : ∀ᶠ X : ℕ in atTop,
      (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2 + 4 * Goldbach.weightTotal (Goldbach.Q₀ X) + 2 ≤
        (δ / 4) * (Goldbach.Y X : ℝ) := by
    have h1 : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 / 3 : ℝ)) * (1 + Real.log (2 * (X : ℝ))) ^ 4) atTop (𝓝 0) := by
      have hlog := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
      have ht : Tendsto (fun X : ℕ => Real.log (2 * (X : ℝ)) ^ (4 : ℝ) / (2 * (X : ℝ)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
        hlog.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using ht.const_mul 32)
      filter_upwards [eventually_ge_atTop 2] with X hX
      have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have hlog1 : (1 : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
        have h4 : Real.exp 1 ≤ 2 * (X : ℝ) := by linarith [Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le (by linarith)).mpr h4
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h2x : (2 * (X : ℝ)) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) :=
        Real.mul_rpow (by norm_num) (by linarith)
      have h2le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
        simpa using this
      have hpow4 : (1 + Real.log (2 * (X : ℝ))) ^ 4 ≤ 16 * Real.log (2 * (X : ℝ)) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (2 * (X : ℝ)) := by linarith
        have := pow_le_pow_left₀ (by linarith) this 4
        linarith [show (2 * Real.log (2 * (X : ℝ))) ^ 4 = 16 * Real.log (2 * (X : ℝ)) ^ 4 by ring]
      rw [Real.rpow_neg (by linarith), ← div_eq_inv_mul]
      calc (1 + Real.log (2 * (X : ℝ))) ^ 4 / (X : ℝ) ^ (1 / 3 : ℝ)
          ≤ (16 * Real.log (2 * (X : ℝ)) ^ (4 : ℝ)) / (X : ℝ) ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_right hpow4 (by positivity)
        _ ≤ 32 * (Real.log (2 * (X : ℝ)) ^ (4 : ℝ) / (2 * (X : ℝ)) ^ (1 / 3 : ℝ)) := by
            rw [h2x, mul_div_assoc']
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hnn : 0 ≤ Real.log (2 * (X : ℝ)) ^ (4 : ℝ) := Real.rpow_nonneg (by linarith) _
            have hX3 : 0 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2le hnn]
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < δ / 100 by positivity)), eventually_ge_atTop 100] with X hX hX100
    have hX1 : 1 ≤ X := by omega
    have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    have hwt1 := Goldbach.LinnikAssembly.weightTotal_le hX1
    have hwt2 := Goldbach.LinnikAssembly.weightTotal_sq_le hX1
    have hwt_nn := Goldbach.LinnikAssembly.weightTotal_nonneg (Goldbach.Q₀ X)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hX13 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    have hL1 : 1 ≤ 1 + Real.log (2 * (X : ℝ)) := by
      have : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX1R])
      linarith only [this]
    have hL24 : (1 + Real.log (2 * (X : ℝ))) ^ 2 ≤ (1 + Real.log (2 * (X : ℝ))) ^ 4 := by
      have : 1 ≤ (1 + Real.log (2 * (X : ℝ))) ^ 2 := by nlinarith only [hL1]
      nlinarith only [this, hL1]
    have hcomb : (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2 + 4 * Goldbach.weightTotal (Goldbach.Q₀ X) + 2 ≤
        25 * (X : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 4 := by
      unfold Goldbach.L Goldbach.x at hwt1 hwt2
      have hX23_ge1 : 1 ≤ (X : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hX1R (by norm_num)
      have hL4_ge1 : 1 ≤ (1 + Real.log (2 * (X : ℝ))) ^ 4 := by nlinarith only [hL1, hL24]
      nlinarith only [hwt1, hwt2, hX13, hL24, hX23_ge1, hL4_ge1]
    have hsplit_pow : (X : ℝ) ^ (2 / 3 : ℝ) = (X : ℝ) * (X : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_one_add' hXpos.le (by norm_num)]; congr 1; norm_num
    rw [hsplit_pow] at hcomb
    unfold Goldbach.Y; push_cast
    have hmul := mul_le_mul_of_nonneg_left hX.le (by positivity : 0 ≤ 25 * (X : ℝ))
    have hrearr : 25 * (X : ℝ) * ((X : ℝ) ^ (-(1 / 3 : ℝ)) * (1 + Real.log (2 * (X : ℝ))) ^ 4) =
        25 * ((X : ℝ) * (X : ℝ) ^ (-(1 / 3 : ℝ))) * (1 + Real.log (2 * (X : ℝ))) ^ 4 := by ring
    have hrhs : 25 * (X : ℝ) * (δ / 100) ≤ (δ / 4) * (2 * (X : ℝ)) := by nlinarith only [hδ, hXpos]
    linarith only [hcomb, hmul, hrearr, hrhs]
  have hdiag_small : ∀ᶠ X : ℕ in atTop,
      2 * (3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))) / ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ 2) ≤ δ / 8 := by
    have ht : Tendsto (fun X : ℕ => 6 * (1 + Real.log (Goldbach.Y X : ℝ)) / ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h1 := Goldbach.lk_cutoff_of.2.1.comp Goldbach.LinnikAssembly.tendsto_Y
      have h2 := Goldbach.lk_cutoff_of.1.comp Goldbach.LinnikAssembly.tendsto_Y
      have hinv : Tendsto (fun X : ℕ => ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h2)
      have hmul := (hinv.add h1).mul hinv
      rw [zero_add, mul_zero] at hmul
      have hmul6 : Tendsto (fun X : ℕ =>
          6 * ((((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ))⁻¹ +
            Real.log (Goldbach.Y X : ℝ) / (Goldbach.Linnik.ell (Goldbach.Y X) : ℝ)) *
            ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ))⁻¹)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using hmul.const_mul 6
      refine hmul6.congr' ?_
      filter_upwards [h2.eventually_ge_atTop 1] with X hX
      have hX' : 1 ≤ Goldbach.Linnik.ell (Goldbach.Y X) := hX
      have hl0 : (Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ≠ 0 := by exact_mod_cast (by omega : Goldbach.Linnik.ell (Goldbach.Y X) ≠ 0)
      field_simp [hl0]
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < δ / 8 by positivity)), eventually_ge_atTop 10] with X hX hX10
    have hQpos : 1 ≤ Goldbach.Q₀ X := by
      unfold Goldbach.Q₀ Goldbach.x
      exact Nat.le_floor (by norm_num; exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
    have hQle : (Goldbach.Q₀ X : ℝ) ≤ (Goldbach.Y X : ℝ) := by
      unfold Goldbach.Q₀ Goldbach.x Goldbach.Y
      have h1 : (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h2 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num : (1 / 3 : ℝ) ≤ 1)
      push_cast; linarith
    have hlog_le : Real.log (Goldbach.Q₀ X : ℝ) ≤ Real.log (Goldbach.Y X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQpos) hQle
    have hdiv_le : 2 * (3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))) / ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ 2) ≤
        6 * (1 + Real.log (Goldbach.Y X : ℝ)) / ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith
    exact hdiv_le.trans hX.le
  filter_upwards [hev_tail, hev_arith, hev_mass, hwt_small, hdiag_small, eventually_ge_atTop 10]
    with X htail harith hmassX hwtX hdiagX hX10
  obtain ⟨hl1, hK2l_lt, _⟩ := htail
  set N := Goldbach.Y X
  set l := Goldbach.Linnik.ell N
  set A := K * 2 ^ l
  set I := Finset.Icc (A + 1) N
  have hQ2 : 2 ≤ Goldbach.Q₀ X := by
    unfold Goldbach.Q₀ Goldbach.x
    rw [Nat.le_floor_iff (by positivity)]
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) := by norm_num; exact_mod_cast (by omega : 8 ≤ X)
    have := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    norm_num at this
    exact this
  have hQ1 : 1 ≤ Goldbach.Q₀ X := by omega
  have hl_pos : 0 < l := by exact_mod_cast (show (0 : ℝ) < (l : ℝ) by linarith)
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hlk_pos : (0 : ℝ) < (l : ℝ) ^ K := pow_pos hlR K
  have hl2k_pos : (0 : ℝ) < (l : ℝ) ^ (2 * K) := pow_pos hlR (2 * K)
  have hI_eq : I = Finset.Ioc A N := by
    ext n; simp only [I, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hI_card : (I.card : ℝ) = (N : ℝ) - (A : ℝ) := by
    rw [hI_eq, Nat.card_Ioc, Nat.cast_sub hK2l_lt.le]
  have hI_card_le : (I.card : ℝ) ≤ (N : ℝ) := by linarith only [hI_card, Nat.cast_nonneg (α := ℝ) A]
  -- (a) First moment lower bound on `I.filter Odd`: `∑ n ∈ I.filter Odd, modelAvg X K n ≥ (I.card : ℝ) - weightTotal (Q₀ X)`
  have hfirst : (I.card : ℝ) - Goldbach.weightTotal (Goldbach.Q₀ X) ≤
      ∑ n ∈ I.filter Odd, modelAvg X K n := by
    unfold modelAvg
    rw [← Finset.sum_div, Finset.sum_comm]
    have hcard_univ : ((Finset.univ : Finset (Fin K → Fin l)).card : ℝ) = (l : ℝ) ^ K := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    have heach : ∀ t : Fin K → Fin l,
        (I.card : ℝ) - Goldbach.weightTotal (Goldbach.Q₀ X) ≤
          ∑ n ∈ I.filter Odd, Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t) := by
      intro t
      set a := Goldbach.Linnik.powSum t
      have ha_le : a ≤ A := Goldbach.LinnikAssembly.powSum_le t
      have ha_even : Even a := Goldbach.LinnikAssembly.powSum_even t
      have hshift : ∑ n ∈ I.filter Odd, Goldbach.modelR (Goldbach.Q₀ X) (n - a) =
          ∑ m ∈ (Finset.Ioc (A - a) (N - a)).filter Odd, Goldbach.modelR (Goldbach.Q₀ X) m := by
        refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hnI, hno⟩ := Finset.mem_filter.mp hn
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
          have hmo : Odd (n - a) := by
            obtain ⟨k, hk⟩ := hno; obtain ⟨j, hj⟩ := ha_even
            exact ⟨k - j, by omega⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hmo⟩
        · intro n1 hn1 n2 hn2 heq
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).1
          omega
        · intro m hm
          obtain ⟨hmI, hmo⟩ := Finset.mem_filter.mp hm
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hmI
          have hno : Odd (m + a) := by
            obtain ⟨k, hk⟩ := hmo; obtain ⟨j, hj⟩ := ha_even
            exact ⟨k + j, by omega⟩
          exact ⟨m + a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hno⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift]
      have hap := sum_modelR_odd_Ioc_approx hQ2 (by omega : A - a ≤ N - a)
      have hlen : ((N - a : ℕ) : ℝ) - ((A - a : ℕ) : ℝ) = (I.card : ℝ) := by
        rw [hI_card, Nat.cast_sub (by omega), Nat.cast_sub ha_le]; ring
      rw [hlen] at hap
      linarith [(abs_sub_le_iff.mp hap).2]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t _ => heach t
    rw [Finset.sum_const, nsmul_eq_mul, hcard_univ] at hsum
    exact (le_div_iff₀ hlk_pos).mpr (by linarith)
  -- (b) Second moment upper bound on `I`: `∑ n ∈ I, (modelAvg X K n)^2 ≤ (2 + δ/2) * (I.card : ℝ) + weightTotal(Q₀ X)^2`
  have hsecond : ∑ n ∈ I, (modelAvg X K n) ^ 2 ≤
      (2 + δ / 2) * (I.card : ℝ) + (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2 := by
    have hexpand : ∑ n ∈ I, (modelAvg X K n) ^ 2 =
        (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
          ∑ n ∈ I, Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₁) *
            Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₂)) / ((l : ℝ) ^ (2 * K)) := by
      have hsq : ∀ n ∈ I, (modelAvg X K n) ^ 2 =
          (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
            Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₁) *
              Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₂)) / ((l : ℝ) ^ (2 * K)) := by
        intro n _
        unfold modelAvg
        rw [div_pow, ← pow_mul, mul_comm K 2, pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl hsq, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
    rw [hexpand]
    have hpair_bd : ∀ t₁ t₂ : Fin K → Fin l,
        (∑ n ∈ I, Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₁) *
          Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₂)) ≤
        (I.card : ℝ) * Goldbach.ModelCount.sing (Goldbach.Q₀ X)
          (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂)) +
        (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2 := by
      intro t₁ t₂
      have hap := sum_modelR_pair_Ioc_approx (Goldbach.Q₀ X) A N
        (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂) hK2l_lt.le
        (Goldbach.LinnikAssembly.powSum_le t₁) (Goldbach.LinnikAssembly.powSum_le t₂)
      rw [← hI_card, ← hI_eq] at hap
      linarith only [(abs_sub_le_iff.mp hap).1]
    have hcard_univ2 : ((Finset.univ : Finset (Fin K → Fin l)).card : ℝ) = (l : ℝ) ^ K := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    have htot_sum : (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
          ∑ n ∈ I, Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₁) *
            Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t₂)) / ((l : ℝ) ^ (2 * K)) ≤
        (I.card : ℝ) * ((∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
          Goldbach.ModelCount.sing (Goldbach.Q₀ X)
            (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))) / ((l : ℝ) ^ (2 * K))) +
        (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2 := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t₁ _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t₂ _ => hpair_bd t₁ t₂
      have hdiv := div_le_div_of_nonneg_right h1 hl2k_pos.le
      have hR : (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
            ((I.card : ℝ) * Goldbach.ModelCount.sing (Goldbach.Q₀ X)
              (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂)) +
              (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2)) / ((l : ℝ) ^ (2 * K)) =
          (I.card : ℝ) * ((∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
            Goldbach.ModelCount.sing (Goldbach.Q₀ X)
              (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))) / ((l : ℝ) ^ (2 * K))) +
          (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
        congr 1
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_univ2]
        have h2K : (l : ℝ) ^ K * ((l : ℝ) ^ K * (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2) =
            (l : ℝ) ^ (2 * K) * (Goldbach.weightTotal (Goldbach.Q₀ X)) ^ 2 := by
          rw [two_mul, pow_add]; ring
        rw [h2K, mul_div_cancel_left₀ _ hl2k_pos.ne']
      linarith [hdiv, hR]
    -- Bound the averaged `sing (Q₀ X) (Nat.dist (powSum t₁) (powSum t₂))` ≤ `2 + δ / 2`
    have hsing_avg : (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
          Goldbach.ModelCount.sing (Goldbach.Q₀ X)
            (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))) / ((l : ℝ) ^ (2 * K)) ≤
        2 + δ / 2 := by
      have hsplit_term : ∀ t₁ t₂ : Fin K → Fin l,
          Goldbach.ModelCount.sing (Goldbach.Q₀ X)
            (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂)) ≤
          (if Goldbach.Linnik.powSum t₁ = Goldbach.Linnik.powSum t₂ then
            3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))
          else 0) +
          (if Goldbach.Linnik.powSum t₁ ≠ Goldbach.Linnik.powSum t₂ then
            2 * Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass
              (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))
          else 0) + δ / 8 := by
        intro t₁ t₂
        by_cases heq : Goldbach.Linnik.powSum t₁ = Goldbach.Linnik.powSum t₂
        · rw [if_pos heq, if_neg (not_not.mpr heq), add_zero]
          have hd0 : Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂) = 0 := by
            unfold Nat.dist; omega
          rw [hd0, Goldbach.ModelCount.sing_zero]
          have hsg := Goldbach.ModelCount.selbergG_le (Goldbach.Q₀ X) hQ1
          linarith only [hsg, hδ]
        · rw [if_neg heq, if_pos heq, zero_add]
          set h := Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂)
          have hh_pos : 0 < h := by unfold h Nat.dist; omega
          have hh_le_N : h ≤ N := by
            have h1 := Goldbach.LinnikAssembly.powSum_le t₁
            have h2 := Goldbach.LinnikAssembly.powSum_le t₂
            have h3 : h ≤ max (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂) := by
              unfold h Nat.dist; omega
            exact h3.trans ((max_le h1 h2).trans hK2l_lt.le)
          have hh_even : Even h := by
            obtain ⟨k1, hk1⟩ := Goldbach.LinnikAssembly.powSum_even t₁
            obtain ⟨k2, hk2⟩ := Goldbach.LinnikAssembly.powSum_even t₂
            rcases le_total (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂) with hle | hle
            · rw [show h = Goldbach.Linnik.powSum t₂ - Goldbach.Linnik.powSum t₁ from Nat.dist_eq_sub_of_le hle]
              exact ⟨k2 - k1, by omega⟩
            · rw [show h = Goldbach.Linnik.powSum t₁ - Goldbach.Linnik.powSum t₂ from Nat.dist_eq_sub_of_le_right hle]
              exact ⟨k1 - k2, by omega⟩
          rw [Goldbach.GeneralTargets.sing_eq_singularTrunc]
          have ha := (abs_sub_le_iff.mp (harith h hh_pos hh_le_N hh_even)).1
          have hser : Goldbach.Linnik.series h = 2 * Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass h := by
            unfold Goldbach.Linnik.series; rw [if_pos ⟨hh_pos, hh_even⟩]
          linarith
      have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t₁ _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t₂ _ => hsplit_term t₁ t₂
      have hdiv_le := div_le_div_of_nonneg_right hsum_le hl2k_pos.le
      -- Diagonal part ≤ δ / 8
      have hdiag_part : (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
            if Goldbach.Linnik.powSum t₁ = Goldbach.Linnik.powSum t₂ then
              3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))
            else 0) / ((l : ℝ) ^ (2 * K)) ≤ δ / 8 := by
        have hlog_nn : 0 ≤ 3 * (1 + Real.log (Goldbach.Q₀ X : ℝ)) := by
          have := Real.log_natCast_nonneg (Goldbach.Q₀ X); linarith
        have hinner : ∀ t₁ : Fin K → Fin l,
            (∑ t₂ : Fin K → Fin l,
              if Goldbach.Linnik.powSum t₁ = Goldbach.Linnik.powSum t₂ then
                3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))
              else 0) ≤
            (2 * (l : ℝ) ^ (K - 2)) * (3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))) := by
          intro t₁
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hlog_nn
          have hfilt_eq : (Finset.univ : Finset (Fin K → Fin l)).filter
              (fun t₂ => Goldbach.Linnik.powSum t₁ = Goldbach.Linnik.powSum t₂) =
            (Finset.univ : Finset (Fin K → Fin l)).filter
              (fun t₂ => Goldbach.Linnik.powSum t₂ = Goldbach.Linnik.powSum t₁) := by
            ext t₂; simp only [Finset.mem_filter, eq_comm]
          rw [hfilt_eq]
          exact_mod_cast card_powSum_eq_le hK2 (Goldbach.Linnik.powSum t₁)
        have h1 : (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
              if Goldbach.Linnik.powSum t₁ = Goldbach.Linnik.powSum t₂ then
                3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))
              else 0) ≤
            (l : ℝ) ^ K * ((2 * (l : ℝ) ^ (K - 2)) * (3 * (1 + Real.log (Goldbach.Q₀ X : ℝ)))) := by
          have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Fin l))) fun t₁ _ => hinner t₁
          simpa only [Finset.sum_const, nsmul_eq_mul, hcard_univ2] using this
        have h2 : (l : ℝ) ^ K * ((2 * (l : ℝ) ^ (K - 2)) * (3 * (1 + Real.log (Goldbach.Q₀ X : ℝ)))) /
            ((l : ℝ) ^ (2 * K)) =
            2 * (3 * (1 + Real.log (Goldbach.Q₀ X : ℝ))) / ((l : ℝ) ^ 2) := by
          have hexp : (l : ℝ) ^ (2 * K) = (l : ℝ) ^ K * (l : ℝ) ^ (K - 2) * (l : ℝ) ^ 2 := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hexp]
          have hne1 : (l : ℝ) ^ K ≠ 0 := hlk_pos.ne'
          have hne2 : (l : ℝ) ^ (K - 2) ≠ 0 := (pow_pos hlR (K - 2)).ne'
          have hne3 : (l : ℝ) ^ 2 ≠ 0 := (pow_pos hlR 2).ne'
          field_simp [hne1, hne2, hne3]
        exact (div_le_div_of_nonneg_right h1 hl2k_pos.le).trans (by rw [h2]; exact hdiagX)
      -- Off-diagonal part ≤ 2 * (1 + δ / 8)
      have hoff_part : (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
            if Goldbach.Linnik.powSum t₁ ≠ Goldbach.Linnik.powSum t₂ then
              2 * Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass
                (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))
            else 0) / ((l : ℝ) ^ (2 * K)) ≤ 2 * (1 + δ / 8) := by
        have hfactor : (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
              if Goldbach.Linnik.powSum t₁ ≠ Goldbach.Linnik.powSum t₂ then
                2 * Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass
                  (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))
              else 0) =
            2 * (∑ t₁ : Fin K → Fin l, ∑ t₂ : Fin K → Fin l,
              if Goldbach.Linnik.powSum t₁ ≠ Goldbach.Linnik.powSum t₂ then
                Goldbach.Linnik.C₂ * Goldbach.Linnik.localMass
                  (Nat.dist (Goldbach.Linnik.powSum t₁) (Goldbach.Linnik.powSum t₂))
              else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          split_ifs <;> ring
        rw [hfactor, mul_div_assoc]
        linarith [hmassX]
      -- Constant part = δ / 8
      have hconst_part : (∑ _t₁ : Fin K → Fin l, ∑ _t₂ : Fin K → Fin l, δ / 8) / ((l : ℝ) ^ (2 * K)) = δ / 8 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_univ2]
        have h2K : (l : ℝ) ^ K * ((l : ℝ) ^ K * (δ / 8)) = (l : ℝ) ^ (2 * K) * (δ / 8) := by
          rw [two_mul, pow_add]; ring
        rw [h2K, mul_div_cancel_left₀ _ hl2k_pos.ne']
      simp only [Finset.sum_add_distrib, add_div] at hdiv_le
      linarith [hdiv_le, hdiag_part, hoff_part, hconst_part]
    have hmul_I := mul_le_mul_of_nonneg_left hsing_avg (Nat.cast_nonneg I.card)
    linarith only [htot_sum, hmul_I]
  -- (c) Combine first and second moments
  have hodd_card_le : 2 * ((I.filter Odd).card : ℝ) ≤ (I.card : ℝ) + 1 := by
    have hinj : ((I.filter Odd).image (fun n => n - 1)) ⊆ Finset.Icc A N := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdisj : Disjoint (I.filter Odd) ((I.filter Odd).image (fun n => n - 1)) := by
      refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn2
      have ho1 := (Finset.mem_filter.mp hn1).2
      have ho2 := (Finset.mem_filter.mp hm).2
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      obtain ⟨k1, hk1⟩ := ho1; obtain ⟨k2, hk2⟩ := ho2
      omega
    have hunion : (I.filter Odd) ∪ ((I.filter Odd).image (fun n => n - 1)) ⊆ Finset.Icc A N :=
      Finset.union_subset (fun n hn => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩) hinj
    have hcard_img : ((I.filter Odd).image (fun n => n - 1)).card = (I.filter Odd).card := by
      apply Finset.card_image_of_injOn
      intro n1 hn1 n2 hn2 heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).1
      dsimp only at heq; omega
    have hcard_Icc : (Finset.Icc A N).card = I.card + 1 := by
      dsimp [I]; rw [Nat.card_Icc, Nat.card_Icc]; omega
    have hcard_le := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcard_img, hcard_Icc] at hcard_le
    exact_mod_cast (by omega : 2 * (I.filter Odd).card ≤ I.card + 1)
  have hvar : ∑ n ∈ I.filter Odd, (modelAvg X K n - 2) ^ 2 ≤
      (∑ n ∈ I, (modelAvg X K n) ^ 2) - 4 * (∑ n ∈ I.filter Odd, modelAvg X K n) +
        4 * ((I.filter Odd).card : ℝ) := by
    have h1 : ∑ n ∈ I.filter Odd, (modelAvg X K n - 2) ^ 2 =
        (∑ n ∈ I.filter Odd, (modelAvg X K n) ^ 2) - 4 * (∑ n ∈ I.filter Odd, modelAvg X K n) +
          4 * ((I.filter Odd).card : ℝ) := by
      have hexp : ∀ n ∈ I.filter Odd, (modelAvg X K n - 2) ^ 2 =
          (modelAvg X K n) ^ 2 - 4 * modelAvg X K n + 4 := fun n _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have h2 : ∑ n ∈ I.filter Odd, (modelAvg X K n) ^ 2 ≤ ∑ n ∈ I, (modelAvg X K n) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    linarith only [h1, h2]
  have hI_delta : (δ / 2) * (I.card : ℝ) ≤ (δ / 2) * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hI_card_le (by positivity)
  have hdistI : (2 + δ / 2) * (I.card : ℝ) = 2 * (I.card : ℝ) + (δ / 2) * (I.card : ℝ) := by ring
  have hdN_nn : 0 ≤ δ * (N : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg N)
  change ∑ n ∈ I.filter Odd, (modelAvg X K n - 2) ^ 2 ≤ δ * (N : ℝ)
  linarith only [hvar, hsecond, hfirst, hodd_card_le, hI_delta, hwtX, hdistI, hdN_nn]

end

end Gallagher1975
