import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelEuler

/-!
# U3 Gowers Norm Smallness for the W-Tricked Rough Model

Proves `lambdaQ_U3_small` (for the box `U^3([1, H])` norm `u3BoxPow8`) and
`lambdaQ_U3_gowers_small` (for the nonnegative interval-supported Gowers `U^3([1, H])` norm
`u3GowersPow8`).
-/

namespace MrtTt2018

open Finset Real
open scoped ArithmeticFunction.Moebius

noncomputable section

private lemma domain_u3_small_core
    {E : Finset (Fin 4 → ℤ)} {H w b : ℕ}
    (hw : 2 ≤ w) (hb : Nat.Coprime b (primorial w)) (hwQ : w ≤ roughQ H)
    (hH16 : 16 ≤ H) (hD8 : (sieveD H) ^ 8 ≤ H) (hbk1 : 1 ≤ brunK (roughQ H) (sieveD H))
    (hchern : Real.exp (1154 + 57 * Real.log (Real.log (roughQ H : ℝ)) -
        (2 * brunK (roughQ H) (sieveD H) : ℝ)) ≤
      Real.exp (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)))
    (hrem : (Real.exp 8 * (Real.log (roughQ H : ℝ)) ^ 3) ^ 8 * ((sieveD H : ℝ) ^ 16 / (H : ℝ)) ≤
      Real.exp (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)))
    (hE_pos : ∀ v ∈ E, ∀ ω : Fin 3 → Bool, 0 ≤ linForm ω v)
    {Kcard Klat : ℝ} (hKcard : 0 ≤ Kcard) (hKlat : 0 ≤ Klat)
    (hE_card : (E.card : ℝ) ≤ Kcard * (H : ℝ) ^ 4)
    (hE_lat : ∀ (L : ℕ) [NeZero L], L ≤ H → ∀ R : Finset (Fin 4 → ZMod L),
      |((E.filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) -
        (E.card : ℝ) * ((R.card : ℝ) / ((L : ℝ) ^ 4))| ≤ Klat * (L : ℝ) * (H : ℝ) ^ 3) :
    |((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E, ∏ ω : Fin 3 → Bool,
        (lambdaQW (roughQ H) w b (linForm ω v).toNat - 1)| ≤
      256 * ((Kcard * (14000 * Real.exp 3500)) / (w : ℝ) +
        (24 * Kcard + 9 * Klat) * Real.exp (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))) := by
  set Q := roughQ H; set D := sieveD H; set k := brunK Q D
  set W := primorial w; set Pset := (Finset.Ioc w Q).filter Nat.Prime
  set P := ∏ p ∈ Pset, p; set M : ℝ := ((P : ℕ) : ℝ) / (Nat.totient P : ℝ)
  have hQ2 : 2 ≤ Q := roughQ_ge_two hH16
  have hD1 : 1 ≤ D := sieveD_ge_one (by omega)
  have hPset_all : ∀ p ∈ Pset, p.Prime ∧ w < p ∧ p ≤ Q ∧ Nat.Coprime W p := fun p hp => by
    rcases mem_filter.mp hp with ⟨hI, hpp⟩; rcases mem_Ioc.mp hI with ⟨h1, h2⟩
    exact ⟨hpp, h1, h2, (coprime_primorial_primorialIoc w Q).coprime_dvd_right (Finset.dvd_prod_of_mem _ hp)⟩
  have hPset_lat : ∀ p ∈ Pset, p.Prime ∧ p ≤ Q ∧ Nat.Coprime W p := fun p hp =>
    ⟨(hPset_all p hp).1, (hPset_all p hp).2.2.1, (hPset_all p hp).2.2.2⟩
  have hPp : ∀ p ∈ Pset, p.Prime := fun p hp => (hPset_all p hp).1
  have hPQ : ∀ p ∈ Pset, p.Prime ∧ p ≤ Q := fun p hp => ⟨(hPset_all p hp).1, (hPset_all p hp).2.2.1⟩
  have hM1 : 1 ≤ M := prod_primes_div_totient_ge_one hPp
  have hM8 : M ^ 8 ≤ (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) ^ 8 :=
    pow_le_pow_left₀ (by positivity) (prod_primes_div_totient_le hQ2 hPQ) 8
  have hpow_le : Q ^ (2 * k) ≤ D := pow_two_mul_brunK_le hQ2 hD1
  have hE_ratio : (E.card : ℝ) / ((H : ℝ) ^ 4) ≤ Kcard := (div_le_iff₀ (by positivity)).mpr hE_card
  have hE_ratio_nn : 0 ≤ (E.card : ℝ) / ((H : ℝ) ^ 4) := by positivity
  let f : ℕ → ℝ := fun m => lambdaQW Q w b m
  let fp : ℕ → ℝ := fun m => sieveTypeI Pset (brunWtUpper Pset k) (W * m + b)
  let fm : ℕ → ℝ := fun m => sieveTypeI Pset (brunWtLower Pset k) (W * m + b)
  have hsand : ∀ m : ℕ, 0 ≤ f m ∧ f m ≤ fp m ∧ fm m ≤ f m := fun m => by
    have hs := brun_sandwich hPp k (W * m + b)
    have hW := lambdaQW_eq_coprime_Ioc hwQ hb m
    unfold primorialIoc at hW
    change (sieveTypeI Pset (brunWtLower Pset k) (W * m + b) ≤
      if (W * m + b).Coprime (∏ p ∈ Pset, p) then ((∏ p ∈ Pset, p : ℕ) : ℝ) / ((∏ p ∈ Pset, p).totient : ℝ) else 0) ∧
      (if (W * m + b).Coprime (∏ p ∈ Pset, p) then ((∏ p ∈ Pset, p : ℕ) : ℝ) / ((∏ p ∈ Pset, p).totient : ℝ) else 0) ≤
      sieveTypeI Pset (brunWtUpper Pset k) (W * m + b) at hs
    rw [← hW] at hs
    exact ⟨lambdaQW_nonneg Q w b m, hs.2, hs.1⟩
  set expErr : ℝ := Real.exp (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))
  have hcorr : ∀ S : Finset (Fin 3 → Bool),
      |((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat) - (E.card : ℝ) / ((H : ℝ) ^ 4)| ≤
        (Kcard * (14000 * Real.exp 3500)) / (w : ℝ) + (24 * Kcard + 9 * Klat) * expErr := by
    intro S
    have hS8 : S.card ≤ 8 := (Finset.card_le_univ S).trans (by decide)
    have hMS_le : M ^ S.card ≤ M ^ 8 := pow_le_pow_right₀ hM1 hS8
    have hM_rem : M ^ S.card * (Klat * ((D : ℝ) ^ 16 / (H : ℝ))) ≤ Klat * expErr := by
      calc M ^ S.card * (Klat * ((D : ℝ) ^ 16 / (H : ℝ)))
          = Klat * (M ^ S.card * ((D : ℝ) ^ 16 / (H : ℝ))) := by ring
        _ ≤ Klat * ((Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) ^ 8 * ((D : ℝ) ^ 16 / (H : ℝ))) := by
            gcongr; exact hMS_le.trans hM8
        _ ≤ Klat * expErr := mul_le_mul_of_nonneg_left hrem hKlat
    obtain ⟨heul, htail⟩ := assign_sum_euler_and_tail (b := b) (k := k) hw hQ2 hPset_all S
    set Dom := Fintype.piFinset fun ω : Fin 3 → Bool => if ω ∈ S then P.divisors else {1}
    have hfp_eq : ((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat) =
        M ^ S.card * (((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E,
          ∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), brunWtUpper Pset k d) := by
      have h1 : ∀ v ∈ E, (∏ ω ∈ S, fp (linForm ω v).toNat) =
          M ^ S.card * ∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), brunWtUpper Pset k d := by
        intro v _; unfold fp sieveTypeI; rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring
    have hfp_lat := tuple_typeI_avg_err (b := b) (by omega) hD1 hD8 hPset_lat hE_pos hKlat hE_lat S
      (fun _ => brunWtUpper Pset k) (fun _ d => abs_brunWtUpper_le_one Pset k d)
      (fun _ d hd => by unfold brunWtUpper at hd; by_contra h; exact hd (by simp [h])) hpow_le (by omega)
    have htrunc :
        |M ^ S.card * (∑ d ∈ Dom, (∏ ω ∈ S, brunWtUpper Pset k (d ω)) *
            (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))) -
         M ^ S.card * (∑ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) *
            (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)))| ≤
        16 * expErr := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      have hterm : ∀ d ∈ Dom,
          |(∏ ω ∈ S, brunWtUpper Pset k (d ω)) *
              (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) -
           (∏ ω ∈ S, (μ (d ω) : ℝ)) *
              (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))| ≤
          ∑ ω₀ ∈ S, if 2 * k ≤ (d ω₀).primeFactors.card then
            2 * (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))
          else 0 := by
        intro d hd
        set dens := ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)
        have hdens_nn : 0 ≤ dens := Finset.prod_nonneg fun p hp => by
          have hp0 : p ≠ 0 := (hPp p hp).ne_zero; have : NeZero p := ⟨hp0⟩
          rw [dite_eq_left hp0]; exact localDensity_nonneg W b p _
        by_cases hall : ∀ ω ∈ S, (d ω).primeFactors.card ≤ 2 * k
        · have heq : ∏ ω ∈ S, brunWtUpper Pset k (d ω) = ∏ ω ∈ S, (μ (d ω) : ℝ) := by
            refine Finset.prod_congr rfl fun ω hω => ?_
            have hωm := Fintype.mem_piFinset.mp hd ω; simp only [hω, ↓reduceIte] at hωm
            have hdP : d ω ∣ ∏ p ∈ Pset, p := (Nat.mem_divisors.mp hωm).1
            unfold brunWtUpper; simp [hdP, hall ω hω]
          rw [heq, sub_self, abs_zero]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        · push Not at hall; obtain ⟨ω₀, hω₀, hgt⟩ := hall
          have h1 : |∏ ω ∈ S, brunWtUpper Pset k (d ω)| ≤ 1 := by
            rw [Finset.abs_prod]
            exact (prod_le_prod_nn (fun _ _ => abs_nonneg _) fun ω _ => abs_brunWtUpper_le_one Pset k (d ω)).trans (by simp)
          have h2 : |∏ ω ∈ S, (μ (d ω) : ℝ)| ≤ 1 := by
            rw [Finset.abs_prod]
            have hmu1 : ∀ ω ∈ S, |(μ (d ω) : ℝ)| ≤ 1 := fun ω _ => by
              by_cases hsq : Squarefree (d ω)
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
            exact (prod_le_prod_nn (fun _ _ => abs_nonneg _) hmu1).trans (by simp)
          have h3 : |(∏ ω ∈ S, brunWtUpper Pset k (d ω)) * dens - (∏ ω ∈ S, (μ (d ω) : ℝ)) * dens| ≤ 2 * dens := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hdens_nn]
            refine mul_le_mul_of_nonneg_right ?_ hdens_nn
            linarith [abs_sub (∏ ω ∈ S, brunWtUpper Pset k (d ω)) (∏ ω ∈ S, (μ (d ω) : ℝ))]
          have hsingle := Finset.single_le_sum (f := fun ω => if 2 * k ≤ (d ω).primeFactors.card then 2 * dens else 0)
            (fun _ _ => by split_ifs <;> positivity) hω₀
          exact h3.trans (by simpa [show 2 * k ≤ (d ω₀).primeFactors.card by omega] using hsingle)
      calc M ^ S.card * |∑ d ∈ Dom, _|
          ≤ M ^ S.card * ∑ d ∈ Dom, ∑ ω₀ ∈ S, if 2 * k ≤ (d ω₀).primeFactors.card then
              2 * (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) else 0 :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
        _ = ∑ ω₀ ∈ S, 2 * (M ^ S.card * ∑ d ∈ Dom.filter (fun d => 2 * k ≤ (d ω₀).primeFactors.card),
              (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω₀ _ => ?_; rw [← Finset.sum_filter, ← Finset.mul_sum]; ring
        _ ≤ ∑ _ω₀ ∈ S, 2 * expErr :=
            Finset.sum_le_sum fun ω₀ hω₀ => mul_le_mul_of_nonneg_left ((htail ω₀ hω₀).trans hchern) (by norm_num)
        _ ≤ 16 * expErr := by
            rw [Finset.sum_const, nsmul_eq_mul]; have : (S.card : ℝ) ≤ 8 := by exact_mod_cast hS8
            nlinarith [Real.exp_pos (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))]
    have hfp_err :
        |((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat) - (E.card : ℝ) / ((H : ℝ) ^ 4)| ≤
        (Kcard * (14000 * Real.exp 3500)) / (w : ℝ) + (16 * Kcard + Klat) * expErr := by
      set A1 := ((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat)
      set A2 := ((E.card : ℝ) / ((H : ℝ) ^ 4)) * (M ^ S.card * ∑ d ∈ Dom, (∏ ω ∈ S, brunWtUpper Pset k (d ω)) *
        (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)))
      set A3 := ((E.card : ℝ) / ((H : ℝ) ^ 4)) * (M ^ S.card * ∑ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) *
        (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)))
      set A4 := (E.card : ℝ) / ((H : ℝ) ^ 4)
      have hd1 : |A1 - A2| ≤ Klat * expErr := by
        have hrew : A1 - A2 = M ^ S.card * (((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E,
            ∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), brunWtUpper Pset k d) -
          ((E.card : ℝ) / ((H : ℝ) ^ 4)) * (∑ d ∈ Dom, (∏ ω ∈ S, brunWtUpper Pset k (d ω)) *
            ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))) := by
          have hA1 : A1 = M ^ S.card * (((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E,
              ∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), brunWtUpper Pset k d) :=
            hfp_eq
          rw [hA1]; dsimp only [A2]; ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hfp_lat (by positivity)).trans hM_rem
      have hd2 : |A2 - A3| ≤ 16 * Kcard * expErr := by
        have hrew : A2 - A3 = ((E.card : ℝ) / ((H : ℝ) ^ 4)) *
          (M ^ S.card * (∑ d ∈ Dom, (∏ ω ∈ S, brunWtUpper Pset k (d ω)) *
              (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))) -
           M ^ S.card * (∑ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) *
              (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)))) := by
          dsimp only [A2, A3]; ring
        rw [hrew, abs_mul, abs_of_nonneg hE_ratio_nn]
        calc _ ≤ Kcard * (16 * expErr) := mul_le_mul hE_ratio htrunc (abs_nonneg _) hKcard
          _ = 16 * Kcard * expErr := by ring
      have hd3 : |A3 - A4| ≤ (Kcard * (14000 * Real.exp 3500)) / (w : ℝ) := by
        have hrew : A3 - A4 = ((E.card : ℝ) / ((H : ℝ) ^ 4)) *
          (M ^ S.card * ∑ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) *
            (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) - 1) := by
          dsimp only [A3, A4]; ring
        rw [hrew, abs_mul, abs_of_nonneg hE_ratio_nn]
        calc _ ≤ Kcard * ((14000 * Real.exp 3500) / (w : ℝ)) := mul_le_mul hE_ratio heul (abs_nonneg _) hKcard
          _ = (Kcard * (14000 * Real.exp 3500)) / (w : ℝ) := by ring
      linarith [abs_sub_le A1 A2 A4, abs_sub_le A2 A3 A4]
    have hdiff_f :
        |((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat) -
         ((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat)| ≤
        (8 * Kcard + 8 * Klat) * expErr := by
      have hpw : ∀ v ∈ E,
          0 ≤ (∏ ω ∈ S, fp (linForm ω v).toNat) - (∏ ω ∈ S, f (linForm ω v).toNat) ∧
          (∏ ω ∈ S, fp (linForm ω v).toNat) - (∏ ω ∈ S, f (linForm ω v).toNat) ≤
            ∑ ω₀ ∈ S, (fp (linForm ω₀ v).toNat - fm (linForm ω₀ v).toNat) *
              ∏ ω ∈ S.erase ω₀, fp (linForm ω v).toNat := fun v _ =>
        prod_sub_prod_le_sum S (fun ω => f (linForm ω v).toNat) (fun ω => fp (linForm ω v).toNat)
          (fun ω => fm (linForm ω v).toNat) (fun ω _ => hsand _)
      have hnn : 0 ≤ ((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat) -
          ((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => (hpw v hv).1)
      rw [abs_of_nonneg hnn, ← mul_sub, ← Finset.sum_sub_distrib]
      have hbound_each : ∀ ω₀ ∈ S,
          ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E,
            (fp (linForm ω₀ v).toNat - fm (linForm ω₀ v).toNat) *
              ∏ ω ∈ S.erase ω₀, fp (linForm ω v).toNat ≤
          (Kcard + Klat) * expErr := by
        intro ω₀ hω₀
        let wt₀ : (Fin 3 → Bool) → ℕ → ℝ := fun ω d =>
          if ω = ω₀ then brunWtUpper Pset k d - brunWtLower Pset k d else brunWtUpper Pset k d
        have hprod_eq : ∀ v ∈ E,
            (fp (linForm ω₀ v).toNat - fm (linForm ω₀ v).toNat) *
              ∏ ω ∈ S.erase ω₀, fp (linForm ω v).toNat =
            M ^ S.card * ∏ ω ∈ S,
              ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), wt₀ ω d := by
          intro v _
          have hfac : (fp (linForm ω₀ v).toNat - fm (linForm ω₀ v).toNat) *
              ∏ ω ∈ S.erase ω₀, fp (linForm ω v).toNat =
              ∏ ω ∈ S, (M * ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), wt₀ ω d) := by
            rw [← Finset.mul_prod_erase S _ hω₀]; congr 1
            · unfold fp fm sieveTypeI wt₀; rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun d _ => (ite_eq_left rfl).symm
            · refine Finset.prod_congr rfl fun ω hω => ?_
              have hne : ω ≠ ω₀ := (mem_erase.mp hω).1
              unfold fp sieveTypeI wt₀; congr 1
              exact Finset.sum_congr rfl fun d _ => (ite_eq_right hne).symm
          rw [hfac, Finset.prod_mul_distrib, Finset.prod_const]
        have hwt₀_abs : ∀ ω d, |wt₀ ω d| ≤ 1 := by
          intro ω d; dsimp only [wt₀]
          split_ifs
          · rw [brunWtUpper_sub_lower_eq hPp hbk1 d]; split_ifs <;> norm_num
          · exact abs_brunWtUpper_le_one Pset k d
        have hwt₀_supp : ∀ ω d, wt₀ ω d ≠ 0 → d ∣ ∏ p ∈ Pset, p ∧ d.primeFactors.card ≤ 2 * k := by
          intro ω d hd; dsimp only [wt₀] at hd
          split_ifs at hd
          · rw [brunWtUpper_sub_lower_eq hPp hbk1 d] at hd
            by_contra h
            have h' : ¬ (d ∣ ∏ p ∈ Pset, p ∧ d.primeFactors.card = 2 * k) := fun ⟨a, b⟩ => h ⟨a, by omega⟩
            exact hd (by simp [h'])
          · unfold brunWtUpper at hd; by_contra h; exact hd (by simp [h])
        have hlat₀ := tuple_typeI_avg_err (b := b) (by omega) hD1 hD8 hPset_lat hE_pos hKlat hE_lat S
          wt₀ hwt₀_abs hwt₀_supp hpow_le (by omega)
        have hmain_le :
            M ^ S.card * ∑ d ∈ Dom, (∏ ω ∈ S, wt₀ ω (d ω)) *
              (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) ≤
            expErr := by
          have hterm : ∀ d ∈ Dom,
              (∏ ω ∈ S, wt₀ ω (d ω)) *
                (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) ≤
              if 2 * k ≤ (d ω₀).primeFactors.card then
                ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)
              else 0 := by
            intro d hd
            set dens := ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)
            have hdens_nn : 0 ≤ dens := Finset.prod_nonneg fun p hp => by
              have hp0 : p ≠ 0 := (hPp p hp).ne_zero; have : NeZero p := ⟨hp0⟩
              rw [dite_eq_left hp0]; exact localDensity_nonneg W b p _
            by_cases hcard : 2 * k ≤ (d ω₀).primeFactors.card
            · simp only [hcard, ↓reduceIte]
              have hprod1 : ∏ ω ∈ S, wt₀ ω (d ω) ≤ 1 := by
                refine (le_abs_self _).trans ?_; rw [Finset.abs_prod]
                exact (prod_le_prod_nn (fun _ _ => abs_nonneg _) fun ω _ => hwt₀_abs ω (d ω)).trans (by simp)
              exact (mul_le_mul_of_nonneg_right hprod1 hdens_nn).trans (by rw [one_mul])
            · simp only [hcard, ↓reduceIte]
              have hz : wt₀ ω₀ (d ω₀) = 0 := by
                dsimp only [wt₀]; rw [ite_eq_left rfl, brunWtUpper_sub_lower_eq hPp hbk1 (d ω₀)]
                have hnot : ¬ (d ω₀ ∣ ∏ p ∈ Pset, p ∧ (d ω₀).primeFactors.card = 2 * k) := fun ⟨_, hc⟩ => hcard (by omega)
                exact ite_eq_right hnot
              rw [Finset.prod_eq_zero hω₀ hz, zero_mul]
          calc _ ≤ M ^ S.card * ∑ d ∈ Dom.filter (fun d => 2 * k ≤ (d ω₀).primeFactors.card),
                (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) := by
                rw [Finset.sum_filter]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
            _ ≤ expErr := (htail ω₀ hω₀).trans hchern
        rw [Finset.sum_congr rfl hprod_eq, ← Finset.mul_sum]
        have hrew : ((H : ℝ) ^ 4)⁻¹ * (M ^ S.card * ∑ v ∈ E,
            ∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), wt₀ ω d) =
            ((E.card : ℝ) / ((H : ℝ) ^ 4)) * (M ^ S.card * ∑ d ∈ Dom, (∏ ω ∈ S, wt₀ ω (d ω)) *
              ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) +
            M ^ S.card * (((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E,
              ∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), wt₀ ω d) -
              ((E.card : ℝ) / ((H : ℝ) ^ 4)) * (∑ d ∈ Dom, (∏ ω ∈ S, wt₀ ω (d ω)) *
                ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))) := by
          ring
        rw [hrew]
        have h1' : ((E.card : ℝ) / ((H : ℝ) ^ 4)) * (M ^ S.card * ∑ d ∈ Dom, (∏ ω ∈ S, wt₀ ω (d ω)) *
              ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) ≤
            Kcard * expErr :=
          (mul_le_mul_of_nonneg_left hmain_le hE_ratio_nn).trans
            (mul_le_mul_of_nonneg_right hE_ratio (Real.exp_pos _).le)
        have h2' : M ^ S.card * _ ≤ Klat * expErr :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_left hlat₀ (by positivity)).trans hM_rem)
        linarith
      calc ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E, ((∏ ω ∈ S, fp (linForm ω v).toNat) - (∏ ω ∈ S, f (linForm ω v).toNat))
          ≤ ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E, ∑ ω₀ ∈ S,
              (fp (linForm ω₀ v).toNat - fm (linForm ω₀ v).toNat) * ∏ ω ∈ S.erase ω₀, fp (linForm ω v).toNat :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => (hpw v hv).2) (by positivity)
        _ = ∑ ω₀ ∈ S, ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E,
              (fp (linForm ω₀ v).toNat - fm (linForm ω₀ v).toNat) * ∏ ω ∈ S.erase ω₀, fp (linForm ω v).toNat := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ _ω₀ ∈ S, (Kcard + Klat) * expErr := Finset.sum_le_sum hbound_each
        _ = (S.card : ℝ) * ((Kcard + Klat) * expErr) := by simp
        _ ≤ 8 * ((Kcard + Klat) * expErr) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS8) (by positivity)
        _ = (8 * Kcard + 8 * Klat) * expErr := by ring
    have htri := abs_sub_le (((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat))
      (((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat)) ((E.card : ℝ) / ((H : ℝ) ^ 4))
    have hcomm : |((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat) -
        ((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat)| =
        |((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, fp (linForm ω v).toNat) -
        ((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat)| := abs_sub_comm _ _
    linarith
  have hexp_cube : ∀ v : Fin 4 → ℤ,
      (∏ ω : Fin 3 → Bool, (f (linForm ω v).toNat - 1)) =
      ∑ S ∈ (Finset.univ : Finset (Fin 3 → Bool)).powerset,
        ((-1 : ℝ) ^ (8 - S.card)) * (∏ ω ∈ S, f (linForm ω v).toNat) := by
    intro v
    have h1 : ∏ ω : Fin 3 → Bool, (f (linForm ω v).toNat - 1) =
        ∏ ω : Fin 3 → Bool, (f (linForm ω v).toNat + (-1 : ℝ)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const, mul_comm]; congr 2
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ,
      show Fintype.card (Fin 3 → Bool) = 8 by decide]
  have hcancel : ∑ S ∈ (Finset.univ : Finset (Fin 3 → Bool)).powerset, ((-1 : ℝ) ^ (8 - S.card)) = 0 := by
    have h := Finset.sum_pow_mul_eq_add_pow (1 : ℝ) (-1 : ℝ) (Finset.univ : Finset (Fin 3 → Bool))
    simp only [one_pow, one_mul, add_neg_cancel, Finset.card_univ,
      show Fintype.card (Fin 3 → Bool) = 8 by decide] at h
    rw [zero_pow (by norm_num)] at h
    exact h
  have hrew_all :
      ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E, ∏ ω : Fin 3 → Bool, (f (linForm ω v).toNat - 1) =
      ∑ S ∈ (Finset.univ : Finset (Fin 3 → Bool)).powerset,
        ((-1 : ℝ) ^ (8 - S.card)) *
          (((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat) - (E.card : ℝ) / ((H : ℝ) ^ 4)) := by
    set U : Finset (Finset (Fin 3 → Bool)) := (Finset.univ : Finset (Fin 3 → Bool)).powerset
    have h1 : ∑ S ∈ U, ((-1 : ℝ) ^ (8 - S.card)) * ((E.card : ℝ) / ((H : ℝ) ^ 4)) = 0 := by
      rw [← Finset.sum_mul, hcancel, zero_mul]
    have hstep1 : ∑ v ∈ E, ∏ ω : Fin 3 → Bool, (f (linForm ω v).toNat - 1) =
        ∑ v ∈ E, ∑ S ∈ U, ((-1 : ℝ) ^ (8 - S.card)) * (∏ ω ∈ S, f (linForm ω v).toNat) :=
      Finset.sum_congr rfl fun v _ => hexp_cube v
    rw [hstep1, Finset.sum_comm, Finset.mul_sum]
    have hstep2 : ∑ S ∈ U, ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E, ((-1 : ℝ) ^ (8 - S.card)) * (∏ ω ∈ S, f (linForm ω v).toNat) =
        ∑ S ∈ U, ((-1 : ℝ) ^ (8 - S.card)) * (((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat) :=
      Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]; ring
    rw [hstep2, ← sub_zero (∑ S ∈ U, _), ← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hrew_all]
  have hcard256 : ((Finset.univ : Finset (Fin 3 → Bool)).powerset.card : ℝ) = 256 := by
    rw [Finset.card_powerset, Finset.card_univ, show Fintype.card (Fin 3 → Bool) = 8 by decide]; norm_num
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin 3 → Bool)).powerset,
          |((-1 : ℝ) ^ (8 - S.card)) *
            (((H : ℝ) ^ 4)⁻¹ * (∑ v ∈ E, ∏ ω ∈ S, f (linForm ω v).toNat) - (E.card : ℝ) / ((H : ℝ) ^ 4))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin 3 → Bool)).powerset,
          ((Kcard * (14000 * Real.exp 3500)) / (w : ℝ) + (24 * Kcard + 9 * Klat) * expErr) := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hcorr S
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard256]

private lemma u3BoxPow8_eq_boxDomain (H : ℕ) (f : ℕ → ℝ) :
    u3BoxPow8 H f = ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ boxDomain H, ∏ ω : Fin 3 → Bool, f (linForm ω v).toNat := by
  unfold u3BoxPow8; congr 1
  have hprod :
      (∑ n ∈ Finset.Icc 1 H, ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H, ∑ h₃ ∈ Finset.Icc 1 H,
        ∏ ω : Fin 3 → Bool, f (cubeCorner n h₁ h₂ h₃ ω)) =
      ∑ p ∈ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H),
        ∏ ω : Fin 3 → Bool, f (cubeCorner p.1.1 p.1.2 p.2.1 p.2.2 ω) := by simp only [Finset.sum_product]
  rw [hprod]
  let φ : (ℕ × ℕ) × (ℕ × ℕ) → (Fin 4 → ℤ) := fun p i =>
    match i with | ⟨0, _⟩ => (p.1.1 : ℤ) | ⟨1, _⟩ => (p.1.2 : ℤ) | ⟨2, _⟩ => (p.2.1 : ℤ) | ⟨3, _⟩ => (p.2.2 : ℤ)
  refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_product.mp hp with ⟨h1, h2⟩
    rcases mem_product.mp h1 with ⟨hn, hh1⟩; rcases mem_product.mp h2 with ⟨hh2, hh3⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    fin_cases i
    · dsimp only [φ]; exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hn).1, by exact_mod_cast (mem_Icc.mp hn).2⟩
    · dsimp only [φ]; exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hh1).1, by exact_mod_cast (mem_Icc.mp hh1).2⟩
    · dsimp only [φ]; exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hh2).1, by exact_mod_cast (mem_Icc.mp hh2).2⟩
    · dsimp only [φ]; exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hh3).1, by exact_mod_cast (mem_Icc.mp hh3).2⟩
  · intro p₁ _ p₂ _ heq
    have h0 : (p₁.1.1 : ℤ) = (p₂.1.1 : ℤ) := congrFun heq 0
    have h1 : (p₁.1.2 : ℤ) = (p₂.1.2 : ℤ) := congrFun heq 1
    have h2 : (p₁.2.1 : ℤ) = (p₂.2.1 : ℤ) := congrFun heq 2
    have h3 : (p₁.2.2 : ℤ) = (p₂.2.2 : ℤ) := congrFun heq 3
    ext
    · exact_mod_cast h0
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3
  · intro v hv
    have h0 : 1 ≤ v 0 ∧ v 0 ≤ (H : ℤ) := mem_Icc.mp (Fintype.mem_piFinset.mp hv 0)
    have h1 : 1 ≤ v 1 ∧ v 1 ≤ (H : ℤ) := mem_Icc.mp (Fintype.mem_piFinset.mp hv 1)
    have h2 : 1 ≤ v 2 ∧ v 2 ≤ (H : ℤ) := mem_Icc.mp (Fintype.mem_piFinset.mp hv 2)
    have h3 : 1 ≤ v 3 ∧ v 3 ≤ (H : ℤ) := mem_Icc.mp (Fintype.mem_piFinset.mp hv 3)
    refine ⟨(((v 0).toNat, (v 1).toNat), ((v 2).toNat, (v 3).toNat)), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
        mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
        mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
    · funext i; fin_cases i
      · change (((v 0).toNat : ℤ)) = v 0; omega
      · change (((v 1).toNat : ℤ)) = v 1; omega
      · change (((v 2).toNat : ℤ)) = v 2; omega
      · change (((v 3).toNat : ℤ)) = v 3; omega
  · intro p _
    refine Finset.prod_congr rfl fun ω _ => ?_
    congr 1; unfold cubeCorner linForm cubeOffsetZ
    change p.1.1 + (if ω 0 then p.1.2 else 0) + (if ω 1 then p.2.1 else 0) + (if ω 2 then p.2.2 else 0) =
      ((p.1.1 : ℤ) + ((if ω 0 then (p.1.2 : ℤ) else 0) + (if ω 1 then (p.2.1 : ℤ) else 0) +
        (if ω 2 then (p.2.2 : ℤ) else 0))).toNat
    cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> simp <;> omega

private lemma u3GowersPow8_eq_gowersDomain (H : ℕ) (f : ℕ → ℝ) :
    u3GowersPow8 H f = ((H : ℝ) ^ 4)⁻¹ * ∑ v ∈ gowersDomain H, ∏ ω : Fin 3 → Bool, f (linForm ω v).toNat := by
  unfold u3GowersPow8; congr 1
  let B := Fintype.piFinset fun i : Fin 4 =>
    if i = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H
  have hprod :
      (∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h₁ ∈ Finset.Icc (-(H : ℤ)) H,
        ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) H, ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
          ∏ ω : Fin 3 → Bool,
            (if 1 ≤ n + cubeOffsetZ h₁ h₂ h₃ ω ∧ n + cubeOffsetZ h₁ h₂ h₃ ω ≤ H then
              f (n + cubeOffsetZ h₁ h₂ h₃ ω).toNat else 0)) =
      ∑ v ∈ B, ∏ ω : Fin 3 → Bool,
        (if 1 ≤ linForm ω v ∧ linForm ω v ≤ H then f (linForm ω v).toNat else 0) := by
    have h1 :
        (∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h₁ ∈ Finset.Icc (-(H : ℤ)) H,
          ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) H, ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
            ∏ ω : Fin 3 → Bool,
              (if 1 ≤ n + cubeOffsetZ h₁ h₂ h₃ ω ∧ n + cubeOffsetZ h₁ h₂ h₃ ω ≤ H then
                f (n + cubeOffsetZ h₁ h₂ h₃ ω).toNat else 0)) =
        ∑ p ∈ (Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (-(H : ℤ)) H) ×ˢ
          (Finset.Icc (-(H : ℤ)) H ×ˢ Finset.Icc (-(H : ℤ)) H),
          ∏ ω : Fin 3 → Bool,
            (if 1 ≤ p.1.1 + cubeOffsetZ p.1.2 p.2.1 p.2.2 ω ∧ p.1.1 + cubeOffsetZ p.1.2 p.2.1 p.2.2 ω ≤ H then
              f (p.1.1 + cubeOffsetZ p.1.2 p.2.1 p.2.2 ω).toNat else 0) := by simp only [Finset.sum_product]
    rw [h1]
    let φ : (ℤ × ℤ) × (ℤ × ℤ) → (Fin 4 → ℤ) := fun p i =>
      match i with | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2
    refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      rcases mem_product.mp hp with ⟨h1', h2'⟩
      rcases mem_product.mp h1' with ⟨hn, hh1⟩; rcases mem_product.mp h2' with ⟨hh2, hh3⟩
      refine Fintype.mem_piFinset.mpr fun i => ?_
      fin_cases i
      · simpa using hn
      · change p.1.2 ∈ if (1 : Fin 4) = 0 then _ else _; rw [ite_eq_right (by decide)]; exact hh1
      · change p.2.1 ∈ if (2 : Fin 4) = 0 then _ else _; rw [ite_eq_right (by decide)]; exact hh2
      · change p.2.2 ∈ if (3 : Fin 4) = 0 then _ else _; rw [ite_eq_right (by decide)]; exact hh3
    · intro p₁ _ p₂ _ heq
      have h0 : p₁.1.1 = p₂.1.1 := congrFun heq 0
      have h1' : p₁.1.2 = p₂.1.2 := congrFun heq 1
      have h2' : p₁.2.1 = p₂.2.1 := congrFun heq 2
      have h3' : p₁.2.2 = p₂.2.2 := congrFun heq 3
      ext <;> assumption
    · intro v hv
      refine ⟨((v 0, v 1), (v 2, v 3)), ?_, funext fun i => by fin_cases i <;> rfl⟩
      have h0 := Fintype.mem_piFinset.mp hv 0
      have h1' := Fintype.mem_piFinset.mp hv 1
      have h2' := Fintype.mem_piFinset.mp hv 2
      have h3' := Fintype.mem_piFinset.mp hv 3
      simp only [Fin.isValue, ↓reduceIte] at h0
      rw [ite_eq_right (by decide)] at h1' h2' h3'
      exact mem_product.mpr ⟨mem_product.mpr ⟨h0, h1'⟩, mem_product.mpr ⟨h2', h3'⟩⟩
  rw [hprod]; unfold gowersDomain; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hall : ∀ ω : Fin 3 → Bool, 1 ≤ linForm ω v ∧ linForm ω v ≤ H
  · rw [ite_eq_left hall]; exact Finset.prod_congr rfl fun ω _ => ite_eq_left (hall ω)
  · rw [ite_eq_right hall]; push Not at hall; obtain ⟨ω, hω⟩ := hall
    exact Finset.prod_eq_zero (mem_univ ω) (ite_eq_right (show ¬ (1 ≤ linForm ω v ∧ linForm ω v ≤ H) by omega))

/-- Box `U^3([1, H])` smallness of `(Λ_Q)_{b, W} - 1` for `w ≥ 2`, `gcd(b, W) = 1`, `H ≥ H₀(w)`. -/
theorem lambdaQ_U3_small :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ → ℕ,
      ∀ (w b H : ℕ), 2 ≤ w → Nat.Coprime b (primorial w) → H₀ w ≤ H →
        |u3BoxPow8 H (fun n => lambdaQW (roughQ H) w b n - 1)| ≤
          C * ((w : ℝ)⁻¹ + Real.exp (-c * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))) := by
  obtain ⟨H₁, hH₁16, hscale⟩ := u3_scale_threshold
  let c : ℝ := 1 / 400
  let C : ℝ := 256 * max (14000 * Real.exp 3500) (24 + 9 * 4)
  let H₀ : ℕ → ℕ := fun w => max H₁ (⌈Real.exp ((Real.log ((w : ℝ) + 2)) ^ (10 : ℕ))⌉₊)
  refine ⟨c, by positivity, C, by positivity, H₀, fun w b H hw hb hH => ?_⟩
  have hHH₁ : H₁ ≤ H := le_trans (le_max_left _ _) hH
  have hwQ : w ≤ roughQ H := w_le_roughQ_of_large (le_trans (le_max_right _ _) hH)
  obtain ⟨hD8, hbk1, hchern, hrem⟩ := hscale H hHH₁
  rw [u3BoxPow8_eq_boxDomain]
  have hE_pos : ∀ v ∈ boxDomain H, ∀ ω : Fin 3 → Bool, 0 ≤ linForm ω v := fun v hv ω => by
    have h0 := (mem_Icc.mp (Fintype.mem_piFinset.mp hv 0)).1
    have h1 := (mem_Icc.mp (Fintype.mem_piFinset.mp hv 1)).1
    have h2 := (mem_Icc.mp (Fintype.mem_piFinset.mp hv 2)).1
    have h3 := (mem_Icc.mp (Fintype.mem_piFinset.mp hv 3)).1
    unfold linForm cubeOffsetZ; split_ifs <;> linarith
  have hcore := domain_u3_small_core hw hb hwQ (le_trans hH₁16 hHH₁) hD8 hbk1 hchern hrem
    hE_pos (Kcard := 1) (Klat := 4) (by norm_num) (by norm_num)
    (by rw [card_boxDomain]; push_cast; linarith)
    (fun L _ _ R => boxDomain_congr_card_sub_le (by omega) R)
  have hM1 : 1 * (14000 * Real.exp 3500) ≤ max (14000 * Real.exp 3500) (24 + 9 * 4) := by
    rw [one_mul]; exact le_max_left _ _
  have hM2 : 24 * 1 + 9 * 4 ≤ max (14000 * Real.exp 3500) (24 + 9 * 4) := by
    rw [mul_one]; exact le_max_right _ _
  refine hcore.trans ?_; dsimp only [C, c]; rw [div_eq_mul_inv]
  have ht1 := mul_le_mul_of_nonneg_right hM1 (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) w))
  have ht2 := mul_le_mul_of_nonneg_right hM2 (Real.exp_pos (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))).le
  linarith

/-- Nonnegative interval-supported Gowers `U^3([1, H])` smallness of `(Λ_Q)_{b, W} - 1`. -/
theorem lambdaQ_U3_gowers_small :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ → ℕ,
      ∀ (w b H : ℕ), 2 ≤ w → Nat.Coprime b (primorial w) → H₀ w ≤ H →
        u3GowersPow8 H (fun n => lambdaQW (roughQ H) w b n - 1) ≤
          C * ((w : ℝ)⁻¹ + Real.exp (-c * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))) := by
  obtain ⟨H₁, hH₁16, hscale⟩ := u3_scale_threshold
  let c : ℝ := 1 / 400
  let C : ℝ := 256 * max (27 * (14000 * Real.exp 3500)) (24 * 27 + 9 * 30000)
  let H₀ : ℕ → ℕ := fun w => max H₁ (⌈Real.exp ((Real.log ((w : ℝ) + 2)) ^ (10 : ℕ))⌉₊)
  refine ⟨c, by positivity, C, by positivity, H₀, fun w b H hw hb hH => ?_⟩
  have hHH₁ : H₁ ≤ H := le_trans (le_max_left _ _) hH
  have hwQ : w ≤ roughQ H := w_le_roughQ_of_large (le_trans (le_max_right _ _) hH)
  obtain ⟨hD8, hbk1, hchern, hrem⟩ := hscale H hHH₁
  refine (le_abs_self _).trans ?_
  rw [u3GowersPow8_eq_gowersDomain]
  have hE_pos : ∀ v ∈ gowersDomain H, ∀ ω : Fin 3 → Bool, 0 ≤ linForm ω v := fun v hv ω => by
    have := ((mem_filter.mp hv).2 ω).1; omega
  have hcore := domain_u3_small_core hw hb hwQ (le_trans hH₁16 hHH₁) hD8 hbk1 hchern hrem
    hE_pos (Kcard := 27) (Klat := 30000) (by norm_num) (by norm_num)
    (card_gowersDomain_le H (by omega))
    (fun L _ hLH R => gowersDomain_congr_card_sub_le (by omega) hLH R)
  have hM1 : 27 * (14000 * Real.exp 3500) ≤ max (27 * (14000 * Real.exp 3500)) (24 * 27 + 9 * 30000) :=
    le_max_left _ _
  have hM2 : 24 * 27 + 9 * 30000 ≤ max (27 * (14000 * Real.exp 3500)) (24 * 27 + 9 * 30000) :=
    le_max_right _ _
  refine hcore.trans ?_; dsimp only [C, c]; rw [div_eq_mul_inv]
  have ht1 := mul_le_mul_of_nonneg_right hM1 (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) w))
  have ht2 := mul_le_mul_of_nonneg_right hM2 (Real.exp_pos (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))).le
  linarith

end

end MrtTt2018
