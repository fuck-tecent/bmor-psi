import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type1Core

/-!
`Part1Type1`: Main uniform-in-`a` smooth Type I dispersion theorem (`part1_type1_smooth_bound`)
for Part 1 Gap 1B.
-/

namespace MaynardPascadi.Part1Type1

open Complex Finset Real
open scoped FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B

noncomputable section

/-! ### 4. Main uniform-in-`a` smooth Type I dispersion theorem -/

private theorem inner_p_sum_bound_ext :
    ∃ C_p0 C_pW C_ptr : ℝ, 0 < C_p0 ∧ 0 < C_pW ∧ 0 < C_ptr ∧
      ∀ (P T_trunc : ℝ) (P_cap W L : ℕ) (E : ℤ)
        (_hP : 1 ≤ P) (_hT : 1 ≤ T_trunc) (_hPcap : ⌈3 * P⌉₊ ≤ P_cap)
        (hW : 1 ≤ W) (_hPW : P ≤ 2 * (W : ℝ) * T_trunc) (hLW : Nat.Coprime L W),
        letI : NeZero W := ⟨Nat.pos_iff_ne_zero.mp hW⟩
        ‖∑ p ∈ (Finset.Icc 1 P_cap).filter (fun p : ℕ => Nat.Coprime p W),
            ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
              (if hpW : Nat.Coprime p W then
                ZMod.stdAddChar
                  ((((E : ZMod W) * (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)) *
                    (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)))
              else 0)‖ ≤
          C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
          C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
          C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199 := by
  obtain ⟨C0, hC0, hdec0⟩ := schwartz_fourier_decay dispPhiS 0
  obtain ⟨Ctr, hCtr, htrunc⟩ := fourier_tsum_trunc_bound dispPhiS (by norm_num : 2 ≤ 200)
  refine ⟨C0, 12 * C0, Ctr, hC0, by positivity, hCtr, ?_⟩
  intro P T_trunc P_cap W L E hP hT hPcap hW hPW hLW
  letI : NeZero W := ⟨by omega⟩
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hPpos : (0 : ℝ) < P := by linarith only [hP]
  set B : ZMod W := (E : ZMod W) * (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)
  -- Group `p ∈ Icc 1 P_cap` with `(p, W) = 1` by residue class `x : (ZMod W)ˣ`
  have hLHS :
      (∑ p ∈ (Finset.Icc 1 P_cap).filter (fun p : ℕ => Nat.Coprime p W),
          ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
            (if hpW : Nat.Coprime p W then
              ZMod.stdAddChar (B * (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W))
            else 0)) =
      ∑ x : (ZMod W)ˣ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod W)) *
        ∑ p ∈ (Finset.Icc 1 P_cap).filter (fun p : ℕ => (p : ZMod W) = ((1 : ℕ) : ZMod W) * (x : ZMod W)),
          dispPhiS ((p : ℝ) / P) := by
    symm
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 P_cap).filter (fun p : ℕ => Nat.Coprime p W))
      (t := (Finset.univ : Finset (ZMod W)ˣ))
      (g := fun p : ℕ => if hp : Nat.Coprime p W then ZMod.unitOfCoprime p hp else 1)
      (f := fun p : ℕ => ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
        (if hpW : Nat.Coprime p W then ZMod.stdAddChar (B * (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)) else 0))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext p; simp only [Finset.mem_filter, Nat.cast_one, one_mul]
      constructor
      · rintro ⟨hpI, hpx⟩
        have hpcop : Nat.Coprime p W := (ZMod.isUnit_iff_coprime p W).mp (hpx ▸ x.isUnit)
        refine ⟨⟨hpI, hpcop⟩, ?_⟩
        rw [dif_pos hpcop]; ext; simpa [ZMod.unitOfCoprime] using hpx
      · rintro ⟨⟨hpI, hpcop⟩, hgx⟩
        rw [dif_pos hpcop] at hgx
        exact ⟨hpI, by rw [← hgx]; simp [ZMod.unitOfCoprime]⟩
    · intro p hp
      have hpcop : Nat.Coprime p W := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hgx : (if hp : Nat.Coprime p W then ZMod.unitOfCoprime p hp else 1) = x :=
        (Finset.mem_filter.mp hp).2
      rw [dite_eq_left hpcop] at hgx
      rw [dite_eq_left hpcop, hgx, dispPhiS_apply, mul_comm]
  rw [hLHS, poisson_kloosterman_shifted dispPhiS
    (fun x hx => by rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero])
    hPpos hW hPcap 1 B]
  simp only [Nat.cast_one, one_mul]
  -- Choose local frequency cutoff `M_w := ⌈((W : ℝ) / P) * T_trunc⌉₊ + 1`
  set M_w : ℕ := ⌈((W : ℝ) / P) * T_trunc⌉₊ + 1
  have hMw1 : 1 ≤ M_w := by dsimp only [M_w]; omega
  have hα : 0 < P / (W : ℝ) := div_pos hPpos hWpos
  have hαMw_ge : T_trunc ≤ (P / (W : ℝ)) * (M_w : ℝ) := by
    have hceil : ((W : ℝ) / P) * T_trunc ≤ (M_w : ℝ) := by
      dsimp only [M_w]; push_cast; linarith only [Nat.le_ceil (((W : ℝ) / P) * T_trunc)]
    calc T_trunc = (P / (W : ℝ)) * (((W : ℝ) / P) * T_trunc) := by field_simp [hPpos.ne', hWpos.ne']
      _ ≤ (P / (W : ℝ)) * (M_w : ℝ) := mul_le_mul_of_nonneg_left hceil hα.le
  have hαMw_le : (P / (W : ℝ)) * (M_w : ℝ) ≤ 6 * T_trunc := by
    have hceil : (M_w : ℝ) ≤ ((W : ℝ) / P) * T_trunc + 2 := by
      dsimp only [M_w]; push_cast
      linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((W : ℝ) / P) * T_trunc)]
    have hPW2 : P / (W : ℝ) ≤ 2 * T_trunc := (div_le_iff₀ hWpos).mpr (by linarith only [hPW])
    calc (P / (W : ℝ)) * (M_w : ℝ) ≤ (P / (W : ℝ)) * (((W : ℝ) / P) * T_trunc + 2) :=
          mul_le_mul_of_nonneg_left hceil hα.le
      _ = T_trunc + 2 * (P / (W : ℝ)) := by field_simp [hPpos.ne', hWpos.ne']
      _ ≤ T_trunc + 4 * T_trunc := by linarith only [hPW2]
      _ ≤ 6 * T_trunc := by linarith only [hT]
  -- Split `tsum` into `m = 0`, `1 ≤ |m| ≤ M_w`, and tail `|m| > M_w`
  have htsum_eq : (∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) =
      𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B +
      (∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
        𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) +
      ((∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) -
        (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B)) := by
    have hrew : (∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) =
        ∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B :=
      tsum_congr fun m => by rw [mul_div_assoc]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ) := Finset.mem_Icc.mpr (by omega)
    have hfin : (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) =
        𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B +
        ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B := by
      rw [← Finset.add_sum_erase _ _ h0mem, Int.cast_zero, zero_mul, Int.cast_zero]
      refine congrArg (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B + ·)
        (Finset.sum_congr ?_ (fun m _ => by rw [mul_div_assoc]))
      ext m; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    rw [hrew, hfin]; ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, htsum_eq]
  have hF0 : ∀ t : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) t‖ ≤ C0 := fun t => by
    simpa using hdec0 t
  -- Term 1: `m = 0`
  have hB0 : ‖𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B‖ ≤
      C0 * ∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0 := by
    rw [norm_mul]
    have hk0 : ‖kloostermanSum W 0 B‖ ≤ ∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0 := by
      dsimp only [B]
      rw [mul_comm (E : ZMod W), kloostermanSum_zero_mul_unit (ZMod.unitOfCoprime L hLW)⁻¹ (E : ZMod W)]
      exact norm_kloostermanSum_zero_le_divisors E
    exact mul_le_mul (hF0 0) hk0 (norm_nonneg _) hC0.le
  -- Term 2: `1 ≤ |m| ≤ M_w` (Weil bound!)
  have hBW : ‖∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
        𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B‖ ≤
      2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
            ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B‖
        ≤ ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
            C0 * ((W.divisors.card : ℝ) * Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) * Real.sqrt (W : ℝ)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul]
          have hw := norm_kloostermanSum_le_weil (m : ZMod W) B
          have hgcd_le : (((m : ZMod W).val.gcd B.val).gcd W : ℝ) ≤ (m.natAbs.gcd W : ℝ) := by
            have hd1 : ((m : ZMod W).val.gcd B.val).gcd W ∣ m.natAbs.gcd W := by
              refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
              have hdm : ((m : ZMod W).val.gcd B.val).gcd W ∣ (m : ZMod W).val :=
                (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
              have hdW : ((m : ZMod W).val.gcd B.val).gcd W ∣ W := Nat.gcd_dvd_right _ _
              have hmod : (W : ℤ) ∣ (((m : ZMod W).val : ℤ) - m) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
              have hdvdz : ((((m : ZMod W).val.gcd B.val).gcd W : ℕ) : ℤ) ∣ m := by
                have h1 : ((((m : ZMod W).val.gcd B.val).gcd W : ℕ) : ℤ) ∣ (((m : ZMod W).val : ℤ) - m) :=
                  (Int.natCast_dvd_natCast.mpr hdW).trans hmod
                have h2 : ((((m : ZMod W).val.gcd B.val).gcd W : ℕ) : ℤ) ∣ ((m : ZMod W).val : ℤ) :=
                  Int.natCast_dvd_natCast.mpr hdm
                have hd := dvd_sub h2 h1
                rwa [show ((m : ZMod W).val : ℤ) - (((m : ZMod W).val : ℤ) - m) = m by ring] at hd
              exact Int.natCast_dvd.mp hdvdz
            exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hW) hd1
          have hw2 : ‖kloostermanSum W (m : ZMod W) B‖ ≤
              (W.divisors.card : ℝ) * Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) * Real.sqrt (W : ℝ) :=
            hw.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgcd_le) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
          exact mul_le_mul (hF0 _) hw2 (norm_nonneg _) hC0.le
      _ = C0 * (W.divisors.card : ℝ) * Real.sqrt (W : ℝ) *
            ∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0), Real.sqrt ((m.natAbs.gcd W : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C0 * (W.divisors.card : ℝ) * Real.sqrt (W : ℝ) * (2 * (M_w : ℝ) * (W.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_gcd_Icc_le hMw1 hW) (by positivity)
      _ = 2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) := by ring
  -- Term 3: tail `|m| > M_w`
  have hBtr : ‖(∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) -
        (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B)‖ ≤
      Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 * (1 / (P / (W : ℝ))) := by
    have hkl_bd : ∀ m : ℤ, ‖kloostermanSum W (m : ZMod W) B‖ ≤ (W : ℝ) := fun m => by
      unfold kloostermanSum
      calc ‖∑ x : (ZMod W)ˣ, ZMod.stdAddChar ((m : ZMod W) * (x : ZMod W) + B * (↑x⁻¹ : ZMod W))‖
          ≤ ∑ x : (ZMod W)ˣ, ‖ZMod.stdAddChar ((m : ZMod W) * (x : ZMod W) + B * (↑x⁻¹ : ZMod W))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x : (ZMod W)ˣ, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            set z := (m : ZMod W) * (x : ZMod W) + B * (↑x⁻¹ : ZMod W)
            have hz : z = ((z.val : ℤ) : ZMod W) := by simp
            rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
        _ = (Nat.totient W : ℝ) := by simp [ZMod.card_units_eq_totient]
        _ ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
    have ht := htrunc hα hWpos.le hMw1 (fun m => kloostermanSum W (m : ZMod W) B) hkl_bd
    have hinv : ((P / (W : ℝ)) * (M_w : ℝ))⁻¹ ^ 199 ≤ T_trunc⁻¹ ^ 199 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith only [hT]) hαMw_ge) 199
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity))
  -- Combine all three terms and multiply by `P / W`
  have htot_in : ‖𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B +
        (∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
          𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B) +
        ((∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B) -
          (∑ m ∈ Finset.Icc (-(M_w : ℤ)) (M_w : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (P / (W : ℝ))) * kloostermanSum W (m : ZMod W) B))‖ ≤
      C0 * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
      2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) +
      Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 * (1 / (P / (W : ℝ))) := by
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_add_le (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum W 0 B)
      (∑ m ∈ (Finset.Icc (-(M_w : ℤ)) (M_w : ℤ)).filter (· ≠ 0),
        𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * P / (W : ℝ)) * kloostermanSum W (m : ZMod W) B)
    linarith only [h1, hB0, hBW, hBtr]
  calc (P / (W : ℝ)) * _
      ≤ (P / (W : ℝ)) * (C0 * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
          2 * C0 * (W.divisors.card : ℝ) ^ 2 * (M_w : ℝ) * Real.sqrt (W : ℝ) +
          Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 * (1 / (P / (W : ℝ)))) :=
        mul_le_mul_of_nonneg_left htot_in hα.le
    _ = C0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
        2 * C0 * (W.divisors.card : ℝ) ^ 2 * ((P / (W : ℝ)) * (M_w : ℝ)) * Real.sqrt (W : ℝ) +
        Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 := by field_simp [hPpos.ne', hWpos.ne']
    _ ≤ C0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
        2 * C0 * (W.divisors.card : ℝ) ^ 2 * (6 * T_trunc) * Real.sqrt (W : ℝ) +
        Ctr * (W : ℝ) * T_trunc⁻¹ ^ 199 := by
        have hmid : 2 * C0 * (W.divisors.card : ℝ) ^ 2 * ((P / (W : ℝ)) * (M_w : ℝ)) * Real.sqrt (W : ℝ) ≤
            2 * C0 * (W.divisors.card : ℝ) ^ 2 * (6 * T_trunc) * Real.sqrt (W : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαMw_le (by positivity)) (Real.sqrt_nonneg _)
        linarith only [hmid]
    _ = _ := by ring



set_option maxHeartbeats 800000 in
/-- Uniform-in-`a` smooth Type I bound for `q = d * r` (`d ~ D`, squarefree `r ~ R`, `(d, r) = 1`)
and smooth variable `k ~ K`, prime variable `p ~ P`. -/
theorem part1_type1_smooth_bound :
    ∃ C_T1 : ℝ, 0 < C_T1 ∧
      ∀ (D R L K_cap H : ℕ) (K P T_trunc D_bd : ℝ)
        (D_set P_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
        (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ),
        1 ≤ D → 1 ≤ R → 1 ≤ L → 1 ≤ H →
        1 ≤ K → 1 ≤ P → 1 ≤ T_trunc → 1 ≤ D_bd →
        ⌈3 * K⌉₊ ≤ K_cap →
        (∀ p ∈ P_set, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, Nat.Coprime (Int.natAbs (a d r)) (d * r) ∧ ‖c d r‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → n ≤ max (8 * D * R ^ 2) H → (n.divisors.card : ℝ) ≤ D_bd) →
        H ≤ D →
        (4 * (D : ℝ) * (R : ℝ) / K) * T_trunc ≤ (H : ℝ) →
        P ≤ 2 * (D : ℝ) * (R : ℝ) * T_trunc →
        ‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ)‖ ≤
          C_T1 *
            (P * D_bd ^ 2 +
              P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199 +
              Real.sqrt ((D : ℝ) * P *
                (P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 +
                  (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
                    (D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                      (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)))) := by
  obtain ⟨C_cop, C_tr, hC_cop, hC_tr, hpois_dec⟩ := type1SmoothDisc_poisson_decomp
  obtain ⟨C0, hC0, hdec0⟩ := schwartz_fourier_decay dispPhiS 0
  obtain ⟨C_p0, C_pW, C_ptr, hC_p0, hC_pW, hC_ptr, hinner_p⟩ := inner_p_sum_bound_ext
  -- Choose a clean combined constant `C_T1`
  set C_sq : ℝ := C0 ^ 2 * (512 * C_p0 + 1024 * C_pW + 2048 * C_ptr)
  refine ⟨max (max (16 * C_cop) (16 * C_tr)) (Real.sqrt C_sq + 1), by positivity, ?_⟩
  intro D R L K_cap H K P T_trunc D_bd D_set P_set R_set a c
    hD hR hL hH hK hP hT hDbd hKcap hPset hDsub hRsub hac hτ hHD hHT hPDR
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hKpos : (0 : ℝ) < K := by linarith only [hK]
  have hPpos : (0 : ℝ) < P := by linarith only [hP]
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  -- Bound `P_set.card ≤ 2 * P`, `D_set.card ≤ 2 * D`, `(R_set d).card ≤ 2 * R`
  have hPcard : (P_set.card : ℝ) ≤ 2 * P := by
    have hsub : P_set ⊆ Finset.Icc 1 ⌊2 * P⌋₊ := by
      intro p hp
      have h1 := hPset p hp
      exact Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (p : ℝ) := hP.trans h1.1; exact_mod_cast this,
        Nat.le_floor h1.2⟩
    calc (P_set.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * P⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * P⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ 2 * P := Nat.floor_le (by positivity)
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have h1 : D_set.card ≤ 2 * D := by
      calc D_set.card ≤ (Finset.Icc D (2 * D)).card := Finset.card_le_card hDsub
        _ = D + 1 := by rw [Nat.card_Icc]; omega
        _ ≤ 2 * D := by omega
    exact_mod_cast h1
  have hRcard : ∀ d ∈ D_set, ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := fun d hd => by
    have h1 : (R_set d).card ≤ 2 * R := by
      calc (R_set d).card ≤ ((Finset.Icc R (2 * R)).filter (fun r => Squarefree r ∧ d.Coprime r)).card :=
            Finset.card_le_card (hRsub d hd)
        _ ≤ (Finset.Icc R (2 * R)).card := Finset.card_filter_le _ _
        _ = R + 1 := by rw [Nat.card_Icc]; omega
        _ ≤ 2 * R := by omega
    exact_mod_cast h1
  -- Step 1: Replace `type1SmoothDisc` by the truncated `1 ≤ |h| ≤ H` exponential sum
  let mainSum : ℂ :=
    ∑ d ∈ D_set, ∑ r ∈ R_set d, c d r *
      ∑ p ∈ P_set.filter (fun p : ℕ => Nat.Coprime (p * L) (d * r)),
        (((K / ((d * r : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / ((d * r : ℕ) : ℝ)) * type1Phase (d * r) L p (a d r) h
  have hstep1_err :
      ‖(∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ)) - mainSum‖ ≤
      16 * C_cop * P * D_bd ^ 2 + 16 * C_tr * P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199 := by
    dsimp only [mainSum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ D_set, ‖∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ) -
            ∑ r ∈ R_set d, c d r * _‖
        ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d,
            (2 * P * (C_cop * D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) + C_tr * T_trunc⁻¹ ^ 199)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          rw [← mul_sub, norm_mul]
          have hdI := Finset.mem_Icc.mp (hDsub hd)
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr)).1
          have hq1 : 1 ≤ d * r := Nat.mul_pos (by omega) (by omega)
          have hq_lo : (D : ℝ) * (R : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hrI.1) (by positivity) (by positivity)
          have hq_hi : d * r ≤ 8 * D * R ^ 2 := by
            calc d * r ≤ (2 * D) * (2 * R) := Nat.mul_le_mul hdI.2 hrI.2
              _ = 4 * D * R := by ring
              _ ≤ 4 * D * R * (2 * R) := Nat.le_mul_of_pos_right _ (by omega)
              _ = 8 * D * R ^ 2 := by ring
          have hq_hi4 : ((d * r : ℕ) : ℝ) ≤ 4 * (D : ℝ) * (R : ℝ) := by
            rw [Nat.cast_mul]; have h1 : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hdI.2
            have h2 : (r : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hrI.2
            nlinarith only [h1, h2, hDpos, hRpos]
          have hdec := hpois_dec P_set L K_cap H (d * r) K (a d r) hL hq1 hH hKpos hKcap (hac d hd r hr).1
          have hτq : ((d * r).divisors.card : ℝ) ≤ D_bd := hτ (d * r) hq1 (hq_hi.trans (le_max_left _ _))
          have hcop_q : ((d * r).divisors.card : ℝ) / (Nat.totient (d * r) : ℝ) ≤
              D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) := by
            have h1 := div_totient_le_divisor_card hq1
            have hphi_pos : (0 : ℝ) < (Nat.totient (d * r) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
            have hqR_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := Nat.cast_pos.mpr hq1
            have hinv : 1 / (Nat.totient (d * r) : ℝ) ≤ ((d * r).divisors.card : ℝ) / ((d * r : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ hphi_pos hqR_pos]
              have h2 := (div_le_iff₀ hphi_pos).mp h1
              linarith only [h2]
            calc ((d * r).divisors.card : ℝ) / (Nat.totient (d * r) : ℝ)
                = ((d * r).divisors.card : ℝ) * (1 / (Nat.totient (d * r) : ℝ)) := by ring
              _ ≤ ((d * r).divisors.card : ℝ) * (((d * r).divisors.card : ℝ) / ((d * r : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
              _ = ((d * r).divisors.card : ℝ) ^ 2 / ((d * r : ℕ) : ℝ) := by ring
              _ ≤ D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) :=
                  div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hτq 2) (by positivity) hq_lo
          have htr_q : ((K / ((d * r : ℕ) : ℝ)) * (H : ℝ))⁻¹ ^ 199 ≤ T_trunc⁻¹ ^ 199 := by
            have hge : T_trunc ≤ (K / ((d * r : ℕ) : ℝ)) * (H : ℝ) := by
              have h1 : K / (4 * (D : ℝ) * (R : ℝ)) ≤ K / ((d * r : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left hKpos.le (Nat.cast_pos.mpr hq1) hq_hi4
              have h2 : T_trunc ≤ (K / (4 * (D : ℝ) * (R : ℝ))) * (H : ℝ) := by
                have h4 : (4 * (D : ℝ) * (R : ℝ)) * T_trunc ≤ K * (H : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hHT hKpos.le
                  field_simp [hKpos.ne'] at this; linarith only [this]
                rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
                linarith only [h4]
              exact h2.trans (mul_le_mul_of_nonneg_right h1 hHpos.le)
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith only [hT]) hge) 199
          calc ‖c d r‖ *
                ‖(type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ) -
                  ∑ p ∈ P_set with (p * L).Coprime (d * r),
                    (((K / ((d * r : ℕ) : ℝ)) : ℝ) : ℂ) *
                      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / ((d * r : ℕ) : ℝ)) * type1Phase (d * r) L p (a d r) h‖
              ≤ 1 * (2 * P * (C_cop * D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) + C_tr * T_trunc⁻¹ ^ 199)) := by
                refine mul_le_mul (hac d hd r hr).2 ?_ (norm_nonneg _) zero_le_one
                refine hdec.trans (mul_le_mul hPcard ?_ (by positivity) (by positivity))
                have h1 : C_cop * ((d * r).divisors.card : ℝ) / (Nat.totient (d * r) : ℝ) ≤
                    C_cop * D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) := by
                  rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hcop_q hC_cop.le
                have h2 : C_tr * ((K / ((d * r : ℕ) : ℝ)) * (H : ℝ))⁻¹ ^ 199 ≤ C_tr * T_trunc⁻¹ ^ 199 :=
                  mul_le_mul_of_nonneg_left htr_q hC_tr.le
                linarith only [h1, h2]
            _ = 2 * P * (C_cop * D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) + C_tr * T_trunc⁻¹ ^ 199) := one_mul _
      _ ≤ (2 * (D : ℝ)) * ((2 * (R : ℝ)) *
            (2 * P * (C_cop * D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) + C_tr * T_trunc⁻¹ ^ 199))) := by
          have h1 : ∑ d ∈ D_set, ∑ _r ∈ R_set d,
                (2 * P * (C_cop * D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) + C_tr * T_trunc⁻¹ ^ 199)) ≤
              ∑ _d ∈ D_set, (2 * (R : ℝ)) *
                (2 * P * (C_cop * D_bd ^ 2 / ((D : ℝ) * (R : ℝ)) + C_tr * T_trunc⁻¹ ^ 199)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
          refine h1.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = 8 * C_cop * P * D_bd ^ 2 + 8 * C_tr * P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199 := by
          field_simp [hDpos.ne', hRpos.ne']; ring
      _ ≤ 16 * C_cop * P * D_bd ^ 2 + 16 * C_tr * P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199 := by
          have hnn1 : 0 ≤ 8 * C_cop * P * D_bd ^ 2 := by positivity
          have hnn2 : 0 ≤ 8 * C_tr * P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199 := by positivity
          linarith only [hnn1, hnn2]
  -- Step 2: Cauchy–Schwarz over `(d, p) ∈ D_set ×ˢ P_set` + smooth `1_{p ∈ P_set} ≤ dispPhi(p/P)`
  set P_cap : ℕ := ⌈3 * P⌉₊
  have hP_sub : P_set ⊆ Finset.Icc 1 P_cap := by
    intro p hp
    have h1 := hPset p hp
    refine Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (p : ℝ) := hP.trans h1.1; exact_mod_cast this, ?_⟩
    rw [← Nat.cast_le (α := ℝ)]
    exact (h1.2.trans (by linarith only [hPpos] : 2 * P ≤ 3 * P)).trans (Nat.le_ceil _)
  let F_inner : ℕ → ℕ → ℂ := fun d p =>
    ∑ r ∈ R_set d,
      if Nat.Coprime (p * L) (d * r) then
        c d r * (((K / ((d * r : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / ((d * r : ℕ) : ℝ)) * type1Phase (d * r) L p (a d r) h
      else 0
  have hmain_swap : mainSum = ∑ d ∈ D_set, ∑ p ∈ P_set, F_inner d p := by
    dsimp only [mainSum, F_inner]
    refine Finset.sum_congr rfl fun d _ => ?_
    calc ∑ r ∈ R_set d, c d r * ∑ p ∈ P_set.filter (fun p : ℕ => Nat.Coprime (p * L) (d * r)), _
        = ∑ r ∈ R_set d, ∑ p ∈ P_set,
            if Nat.Coprime (p * L) (d * r) then
              c d r * (((K / ((d * r : ℕ) : ℝ)) : ℝ) : ℂ) *
                ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * K / ((d * r : ℕ) : ℝ)) * type1Phase (d * r) L p (a d r) h
            else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      _ = ∑ p ∈ P_set, ∑ r ∈ R_set d, _ := Finset.sum_comm
  -- Apply CS over `(d, p) ∈ D_set ×ˢ P_set`, then smooth `p` to `Icc 1 P_cap` with `dispPhi(p/P)`
  have hCS : ‖mainSum‖ ^ 2 ≤
      4 * (D : ℝ) * P *
        ∑ d ∈ D_set, ∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 := by
    have hcs1 : ‖mainSum‖ ^ 2 ≤ ((D_set ×ˢ P_set).card : ℝ) *
        ∑ dp ∈ D_set ×ˢ P_set, ‖F_inner dp.1 dp.2‖ ^ 2 := by
      rw [hmain_swap, ← Finset.sum_product']
      calc ‖∑ dp ∈ D_set ×ˢ P_set, F_inner dp.1 dp.2‖ ^ 2
          ≤ (∑ dp ∈ D_set ×ˢ P_set, (1 : ℝ) * ‖F_inner dp.1 dp.2‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            simpa using norm_sum_le (D_set ×ˢ P_set) (fun dp => F_inner dp.1 dp.2)
        _ ≤ (∑ _dp ∈ D_set ×ˢ P_set, (1 : ℝ) ^ 2) * ∑ dp ∈ D_set ×ˢ P_set, ‖F_inner dp.1 dp.2‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = ((D_set ×ˢ P_set).card : ℝ) * ∑ dp ∈ D_set ×ˢ P_set, ‖F_inner dp.1 dp.2‖ ^ 2 := by simp
    have hcard_dp : ((D_set ×ˢ P_set).card : ℝ) ≤ 4 * (D : ℝ) * P := by
      rw [Finset.card_product, Nat.cast_mul]
      calc (D_set.card : ℝ) * (P_set.card : ℝ) ≤ (2 * (D : ℝ)) * (2 * P) :=
            mul_le_mul hDcard hPcard (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (D : ℝ) * P := by ring
    have hsm : ∑ dp ∈ D_set ×ˢ P_set, ‖F_inner dp.1 dp.2‖ ^ 2 ≤
        ∑ d ∈ D_set, ∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun d _ => ?_
      calc ∑ p ∈ P_set, ‖F_inner d p‖ ^ 2
          = ∑ p ∈ P_set, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have h1 := hPset p hp
            have hmem : (p : ℝ) / P ∈ Set.Icc (1 : ℝ) 2 :=
              ⟨(one_le_div hPpos).mpr h1.1, (div_le_iff₀ hPpos).mpr h1.2⟩
            rw [dispPhi_eq_one hmem, one_mul]
        _ ≤ ∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))
    exact hcs1.trans (mul_le_mul hcard_dp hsm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  -- Step 3: Expand `‖F_inner d p‖²`, swap `p` inside, apply `inner_p_sum_bound`!
  have hQ_bound :
      ∑ d ∈ D_set, ∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 ≤
      C0 ^ 2 * (128 * C_p0 * P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 +
        (256 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
          512 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
        (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2) := by
    -- Rewrite each `d`-term as a real part of the expanded `(r₁, r₂, h₁, h₂)` sum with inner `p`-sum
    have hexpand_d : ∀ d ∈ D_set,
        (∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2) ≤
        C0 ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 *
          ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            if Nat.Coprime L (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) then
              ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  let g := Nat.gcd r₁ r₂
                  let s₁ := r₁ / g
                  let s₂ := r₂ / g
                  let W := d * g * s₁ * s₂
                  let E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
                  (C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
                    C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                    C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199)
            else 0 := by
      intro d hd
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hd1 : 1 ≤ d := by omega
      -- Express `∑_p dispPhi(p/P) * ‖F_inner d p‖²` as the norm of the complex sum
      have hre_eq : ((∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 : ℝ) : ℂ) =
          ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            c d r₁ * starRingEnd ℂ (c d r₂) *
            (((K / ((d * r₁ : ℕ) : ℝ)) : ℝ) : ℂ) * (((K / ((d * r₂ : ℕ) : ℝ)) : ℝ) : ℂ) *
            ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ)) *
                starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ))) *
                ∑ p ∈ Finset.Icc 1 P_cap,
                  if Nat.Coprime (p * L) (d * r₁) ∧ Nat.Coprime (p * L) (d * r₂) then
                    ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                      (type1Phase (d * r₁) L p (a d r₁) h₁ * starRingEnd ℂ (type1Phase (d * r₂) L p (a d r₂) h₂))
                  else 0 := by
        have h1 : ((∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 : ℝ) : ℂ) =
            ∑ p ∈ Finset.Icc 1 P_cap, ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
              (F_inner d p * starRingEnd ℂ (F_inner d p)) := by
          push_cast; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [h1]
        have h2 : ∀ p ∈ Finset.Icc 1 P_cap,
            ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) * (F_inner d p * starRingEnd ℂ (F_inner d p)) =
            ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              c d r₁ * starRingEnd ℂ (c d r₂) *
              (((K / ((d * r₁ : ℕ) : ℝ)) : ℝ) : ℂ) * (((K / ((d * r₂ : ℕ) : ℝ)) : ℝ) : ℂ) *
              ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ)) *
                  starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ))) *
                  (if Nat.Coprime (p * L) (d * r₁) ∧ Nat.Coprime (p * L) (d * r₂) then
                    ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                      (type1Phase (d * r₁) L p (a d r₁) h₁ * starRingEnd ℂ (type1Phase (d * r₂) L p (a d r₂) h₂))
                  else 0) := by
          intro p _
          dsimp only [F_inner]
          rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          by_cases hc1 : Nat.Coprime (p * L) (d * r₁) <;> by_cases hc2 : Nat.Coprime (p * L) (d * r₂)
          · rw [ite_eq_left hc1, ite_eq_left hc2, map_mul, map_mul, Complex.conj_ofReal, map_sum]
            have hL1 : ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                ((c d r₁ * (((K / ((d * r₁ : ℕ) : ℝ)) : ℝ) : ℂ) *
                    ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                      𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ)) * type1Phase (d * r₁) L p (a d r₁) h₁) *
                  (starRingEnd ℂ (c d r₂) * (((K / ((d * r₂ : ℕ) : ℝ)) : ℝ) : ℂ) *
                    ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                      starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ)) *
                        type1Phase (d * r₂) L p (a d r₂) h₂))) =
                c d r₁ * starRingEnd ℂ (c d r₂) *
                  (((K / ((d * r₁ : ℕ) : ℝ)) : ℝ) : ℂ) * (((K / ((d * r₂ : ℕ) : ℝ)) : ℝ) : ℂ) *
                  (((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                    ((∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ)) * type1Phase (d * r₁) L p (a d r₁) h₁) *
                     (∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                        starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ)) *
                          type1Phase (d * r₂) L p (a d r₂) h₂)))) := by ring
            rw [hL1]
            refine congrArg (fun z : ℂ => c d r₁ * starRingEnd ℂ (c d r₂) *
              (((K / ((d * r₁ : ℕ) : ℝ)) : ℝ) : ℂ) * (((K / ((d * r₂ : ℕ) : ℝ)) : ℝ) : ℂ) * z) ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₂ _ => ?_
            rw [ite_eq_left ⟨hc1, hc2⟩, map_mul]; ring
          · rw [ite_eq_left hc1, ite_eq_right hc2, map_zero, mul_zero, mul_zero]
            symm; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₂ _ => ?_
            rw [ite_eq_right (fun h => hc2 h.2), mul_zero, mul_zero]
          · rw [ite_eq_right hc1, zero_mul, mul_zero]
            symm; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₂ _ => ?_
            rw [ite_eq_right (fun h => hc1 h.1), mul_zero, mul_zero]
          · rw [ite_eq_right hc1, zero_mul, mul_zero]
            symm; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₂ _ => ?_
            rw [ite_eq_right (fun h => hc1 h.1), mul_zero, mul_zero]
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [← Finset.mul_sum]
      have hnn : 0 ≤ ∑ p ∈ Finset.Icc 1 P_cap, dispPhi ((p : ℝ) / P) * ‖F_inner d p‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
      rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hre_eq]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r₁ hr₁ => ?_
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r₂ hr₂ => ?_
      obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
      obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
      have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
      have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
      set g := Nat.gcd r₁ r₂
      set s₁ := r₁ / g
      set s₂ := r₂ / g
      set W := d * g * s₁ * s₂
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left r₂ hr1_pos
      have hs1_pos : 1 ≤ s₁ := Nat.div_pos (Nat.le_of_dvd hr1_pos (Nat.gcd_dvd_left r₁ r₂)) hg_pos
      have hs2_pos : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd hr2_pos (Nat.gcd_dvd_right r₁ r₂)) hg_pos
      have hW1 : W = (d * r₁) * s₂ := by dsimp only [W, s₁, g]; rw [mul_assoc d, Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)]
      have hW2 : W = (d * r₂) * s₁ := by dsimp only [W, s₂, g]; rw [show d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) = d * (Nat.gcd r₁ r₂ * (r₂ / Nat.gcd r₁ r₂)) * (r₁ / Nat.gcd r₁ r₂) by ring, Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)]
      have hW_pos : 1 ≤ W := by rw [hW1]; exact Nat.mul_pos (Nat.mul_pos hd1 hr1_pos) hs2_pos
      have hcop_iff : ∀ p : ℕ, (Nat.Coprime (p * L) (d * r₁) ∧ Nat.Coprime (p * L) (d * r₂)) ↔
          (Nat.Coprime L W ∧ Nat.Coprime p W) := fun p => by
        have h1 : ∀ n : ℕ, (Nat.Coprime n (d * r₁) ∧ Nat.Coprime n (d * r₂)) ↔ Nat.Coprime n W := fun n => by
          constructor
          · rintro ⟨hn1, hn2⟩
            have hns2 : Nat.Coprime n s₂ := hn2.coprime_dvd_right
              ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₂)).trans (dvd_mul_left r₂ d))
            rw [hW1]; exact hn1.mul_right hns2
          · intro hnW
            exact ⟨hnW.coprime_dvd_right ⟨s₂, hW1⟩, hnW.coprime_dvd_right ⟨s₁, hW2⟩⟩
        rw [h1 (p * L), Nat.coprime_mul_iff_left, and_comm]
      by_cases hLW : Nat.Coprime L W
      · rw [ite_eq_left hLW]
        -- Pull out outer coefficient `‖c₁ * conj c₂ * (K/(d r₁)) * (K/(d r₂))‖ ≤ (K/(D*R))²`
        rw [norm_mul]
        have hcoef_le : ‖c d r₁ * starRingEnd ℂ (c d r₂) *
            (((K / ((d * r₁ : ℕ) : ℝ)) : ℝ) : ℂ) * (((K / ((d * r₂ : ℕ) : ℝ)) : ℝ) : ℂ)‖ ≤
            (K / ((D : ℝ) * (R : ℝ))) ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (div_pos hKpos (Nat.cast_pos.mpr (Nat.mul_pos hd1 hr1_pos))),
            abs_of_pos (div_pos hKpos (Nat.cast_pos.mpr (Nat.mul_pos hd1 hr2_pos)))]
          have hc12 : ‖c d r₁‖ * ‖c d r₂‖ ≤ 1 := by
            have := mul_le_mul (hac d hd r₁ hr₁).2 (hac d hd r₂ hr₂).2 (norm_nonneg _) zero_le_one
            linarith only [this]
          have hq1_ge : (D : ℝ) * (R : ℝ) ≤ ((d * r₁ : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast (Finset.mem_Icc.mp hr1I).1) (by positivity) (by positivity)
          have hq2_ge : (D : ℝ) * (R : ℝ) ≤ ((d * r₂ : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast (Finset.mem_Icc.mp hr2I).1) (by positivity) (by positivity)
          have hK1 : K / ((d * r₁ : ℕ) : ℝ) ≤ K / ((D : ℝ) * (R : ℝ)) :=
            div_le_div_of_nonneg_left hKpos.le (by positivity) hq1_ge
          have hK2 : K / ((d * r₂ : ℕ) : ℝ) ≤ K / ((D : ℝ) * (R : ℝ)) :=
            div_le_div_of_nonneg_left hKpos.le (by positivity) hq2_ge
          have hK12 : (K / ((d * r₁ : ℕ) : ℝ)) * (K / ((d * r₂ : ℕ) : ℝ)) ≤ (K / ((D : ℝ) * (R : ℝ))) ^ 2 := by
            rw [sq]; exact mul_le_mul hK1 hK2 (by positivity) (by positivity)
          calc ‖c d r₁‖ * ‖c d r₂‖ * (K / ((d * r₁ : ℕ) : ℝ)) * (K / ((d * r₂ : ℕ) : ℝ))
              = (‖c d r₁‖ * ‖c d r₂‖) * ((K / ((d * r₁ : ℕ) : ℝ)) * (K / ((d * r₂ : ℕ) : ℝ))) := by ring
            _ ≤ 1 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 := mul_le_mul hc12 hK12 (by positivity) zero_le_one
            _ = _ := one_mul _
        have hsum_h : ‖∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ)) *
                starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ))) *
                ∑ p ∈ Finset.Icc 1 P_cap,
                  if Nat.Coprime (p * L) (d * r₁) ∧ Nat.Coprime (p * L) (d * r₂) then
                    ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                      (type1Phase (d * r₁) L p (a d r₁) h₁ * starRingEnd ℂ (type1Phase (d * r₂) L p (a d r₂) h₂))
                  else 0‖ ≤
            C0 ^ 2 * ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                let E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
                (C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
                  C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                  C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199) := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun h₁ _ => (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun h₂ _ => ?_
          rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
          have hF1 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ))‖ ≤ C0 := by simpa using hdec0 _
          have hF2 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ))‖ ≤ C0 := by simpa using hdec0 _
          have hF12 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ))‖ *
              ‖𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ))‖ ≤ C0 ^ 2 := by
            rw [sq]; exact mul_le_mul hF1 hF2 (norm_nonneg _) hC0.le
          -- Apply `inner_p_sum_bound`!
          have hPW : P ≤ 2 * (W : ℝ) * T_trunc := by
            have hW_ge : (D : ℝ) * (R : ℝ) ≤ (W : ℝ) := by
              rw [hW1, Nat.cast_mul, Nat.cast_mul]
              have h1 : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdI.1
              have h2 : (R : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr1I).1
              have h3 : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs2_pos
              calc (D : ℝ) * (R : ℝ) = (D : ℝ) * (R : ℝ) * 1 := (mul_one _).symm
                _ ≤ (d : ℝ) * (r₁ : ℝ) * (s₂ : ℝ) :=
                  mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 zero_le_one (by positivity)
            have hWT : 2 * (D : ℝ) * (R : ℝ) * T_trunc ≤ 2 * (W : ℝ) * T_trunc := by
              have := mul_le_mul_of_nonneg_right hW_ge (by positivity : 0 ≤ T_trunc)
              linarith only [this]
            linarith only [hPDR, hWT]
          letI : NeZero W := ⟨by omega⟩
          set E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
          have hp_eq : (∑ p ∈ Finset.Icc 1 P_cap,
              if Nat.Coprime (p * L) (d * r₁) ∧ Nat.Coprime (p * L) (d * r₂) then
                ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                  (type1Phase (d * r₁) L p (a d r₁) h₁ * starRingEnd ℂ (type1Phase (d * r₂) L p (a d r₂) h₂))
              else 0) =
            ∑ p ∈ (Finset.Icc 1 P_cap).filter (fun p : ℕ => Nat.Coprime p W),
              ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                (if hpW : Nat.Coprime p W then
                  ZMod.stdAddChar
                    ((((E : ZMod W) * (↑(ZMod.unitOfCoprime L hLW)⁻¹ : ZMod W)) *
                      (↑(ZMod.unitOfCoprime p hpW)⁻¹ : ZMod W)))
                else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpW : Nat.Coprime p W
            · rw [ite_eq_left ((hcop_iff p).mpr ⟨hLW, hpW⟩), ite_eq_left hpW, dite_eq_left hpW]
              congr 1
              exact type1Phase_mul_conj_eq hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2 (a d r₁) (a d r₂) h₁ h₂ hLW hpW
            · rw [ite_eq_right (fun h => hpW ((hcop_iff p).mp h).2), ite_eq_right hpW]
          rw [hp_eq]
          have hin := hinner_p P T_trunc P_cap W L E hP hT le_rfl hW_pos hPW hLW
          exact mul_le_mul hF12 hin (norm_nonneg _) (sq_nonneg C0)
        calc ‖c d r₁ * starRingEnd ℂ (c d r₂) * _ * _‖ * ‖∑ h₁ ∈ _, ∑ h₂ ∈ _, _‖
            ≤ (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (C0 ^ 2 * _) :=
              mul_le_mul hcoef_le hsum_h (norm_nonneg _) (by positivity)
          _ = C0 ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * _ := by ring
      · rw [ite_eq_right hLW, mul_zero]
        have hzero : ∀ h₁ h₂ : ℤ,
            (∑ p ∈ Finset.Icc 1 P_cap,
              if Nat.Coprime (p * L) (d * r₁) ∧ Nat.Coprime (p * L) (d * r₂) then
                ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                  (type1Phase (d * r₁) L p (a d r₁) h₁ * starRingEnd ℂ (type1Phase (d * r₂) L p (a d r₂) h₂))
              else 0) = 0 := fun h₁ h₂ =>
          Finset.sum_eq_zero fun p _ => by
            rw [ite_eq_right (fun h => hLW ((hcop_iff p).mp h).1)]
        have htot0 : (∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
            ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h₁ : ℝ) * K / ((d * r₁ : ℕ) : ℝ)) *
              starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * K / ((d * r₂ : ℕ) : ℝ))) *
              ∑ p ∈ Finset.Icc 1 P_cap,
                if Nat.Coprime (p * L) (d * r₁) ∧ Nat.Coprime (p * L) (d * r₂) then
                  ((dispPhi ((p : ℝ) / P) : ℝ) : ℂ) *
                    (type1Phase (d * r₁) L p (a d r₁) h₁ * starRingEnd ℂ (type1Phase (d * r₂) L p (a d r₂) h₂))
                else 0) = 0 :=
          Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => by rw [hzero h₁ h₂, mul_zero]
        rw [htot0, mul_zero, norm_zero]
    -- Now sum `hexpand_d` over `d ∈ D_set` and bound the `m = 0` part and `m ≠ 0` + tail part separately!
    refine (Finset.sum_le_sum hexpand_d).trans ?_
    rw [← Finset.mul_sum]
    have hsum_d_le :
        (∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
          if Nat.Coprime L (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) then
            ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                let g := Nat.gcd r₁ r₂
                let s₁ := r₁ / g
                let s₂ := r₂ / g
                let W := d * g * s₁ * s₂
                let E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
                (C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
                  C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                  C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199)
          else 0) ≤
        128 * C_p0 * P * (D : ℝ) * (R : ℝ) * (H : ℝ) * D_bd ^ 4 +
        (256 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
          512 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
          (D : ℝ) * (R : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
      -- Bound each `d ∈ D_set` separately
      have hper_d : ∀ d ∈ D_set,
          (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            if Nat.Coprime L (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) then
              ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  let g := Nat.gcd r₁ r₂
                  let s₁ := r₁ / g
                  let s₂ := r₂ / g
                  let W := d * g * s₁ * s₂
                  let E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
                  (C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
                    C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                    C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199)
            else 0) ≤
          64 * C_p0 * P * (R : ℝ) * (H : ℝ) * D_bd ^ 4 +
          (128 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
            256 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
            (R : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
        intro d hd
        have hdI := Finset.mem_Icc.mp (hDsub hd)
        have hd1 : 1 ≤ d := by omega
        -- Drop the `if Nat.Coprime L W` guard (every term is `≥ 0`) and split `m = 0` from `Weil + tail`
        have hdrop : ∀ r₁ ∈ R_set d, ∀ r₂ ∈ R_set d,
            (if Nat.Coprime L (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) then
              ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  let g := Nat.gcd r₁ r₂
                  let s₁ := r₁ / g
                  let s₂ := r₂ / g
                  let W := d * g * s₁ * s₂
                  let E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
                  (C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
                    C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                    C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199)
            else 0) ≤
            (C_p0 * P *
              (∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0))) +
            (4 * (H : ℝ) ^ 2 *
              (4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)) := by
          intro r₁ hr₁ r₂ hr₂
          obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
          obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
          have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
          have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
          set g := Nat.gcd r₁ r₂
          set s₁ := r₁ / g
          set s₂ := r₂ / g
          set W := d * g * s₁ * s₂
          have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left r₂ hr1_pos
          have hgs1 : g * s₁ = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)
          have hgs2 : g * s₂ = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)
          have hs1_pos : 1 ≤ s₁ := Nat.div_pos (Nat.le_of_dvd hr1_pos (Nat.gcd_dvd_left r₁ r₂)) hg_pos
          have hs2_pos : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd hr2_pos (Nat.gcd_dvd_right r₁ r₂)) hg_pos
          have hW_pos : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hg_pos) hs1_pos) hs2_pos
          have hW_le : W ≤ 8 * D * R ^ 2 := by
            have h1 : d ≤ 2 * D := hdI.2
            have h2 : g * s₁ ≤ 2 * R := hgs1.symm ▸ (Finset.mem_Icc.mp hr1I).2
            have h3 : s₂ ≤ 2 * R := (Nat.div_le_self r₂ g).trans (Finset.mem_Icc.mp hr2I).2
            calc W = d * (g * s₁) * s₂ := by dsimp only [W]; ring
              _ ≤ (2 * D) * (2 * R) * (2 * R) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
              _ = 8 * D * R ^ 2 := by ring
          have hτW : (W.divisors.card : ℝ) ≤ D_bd := hτ W hW_pos (hW_le.trans (le_max_left _ _))
          -- Coprimality of `d * g`, `s₁`, `s₂` (since `r₁ = g * s₁`, `r₂ = g * s₂` squarefree!)
          have hcop_gs1 : g.Coprime s₁ := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hg1
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
            have hpp : p * p ∣ r₁ := by
              rw [← hgs1]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g s₁)) (hpg.trans (Nat.gcd_dvd_right g s₁))
            exact hp.not_isUnit (hsq1 p hpp)
          have hcop_gs2 : g.Coprime s₂ := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hg1
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
            have hpp : p * p ∣ r₂ := by
              rw [← hgs2]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g s₂)) (hpg.trans (Nat.gcd_dvd_right g s₂))
            exact hp.not_isUnit (hsq2 p hpp)
          have hcop_s1s2 : s₁.Coprime s₂ := Nat.coprime_div_gcd_div_gcd hg_pos
          have hcop_ds1 : d.Coprime s₁ := hdr1.coprime_dvd_right ⟨g, by rw [mul_comm, hgs1]⟩
          have hcop_ds2 : d.Coprime s₂ := hdr2.coprime_dvd_right ⟨g, by rw [mul_comm, hgs2]⟩
          have hcop_dg_s1 : (d * g).Coprime s₁ := hcop_ds1.mul_left hcop_gs1
          have hcop_dg_s2 : (d * g).Coprime s₂ := hcop_ds2.mul_left hcop_gs2
          have hcop_dgs1_s2 : (d * g * s₁).Coprime s₂ := hcop_dg_s2.mul_left hcop_s1s2
          by_cases hLW : Nat.Coprime L W
          · rw [ite_eq_left hLW]
            -- Split inner `(h₁, h₂)` sum into `m = 0` part and `Weil + tail` part
            have hsplit_sum :
                (∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    let E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
                    (C_p0 * (P / (W : ℝ)) * (∑ e ∈ W.divisors, if (e : ℤ) ∣ E then (e : ℝ) else 0) +
                      C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                      C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199)) =
                (∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    C_p0 * (P / (W : ℝ)) *
                      (∑ e ∈ W.divisors, if (e : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (e : ℝ) else 0)) +
                (∑ _h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  ∑ _h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    (C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                      C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun h₂ _ => by ring
            rw [hsplit_sum]
            -- Bound Part A (`m = 0`) using multiplicativity over `d * g`, `s₁`, `s₂`
            have hpartA :
                (∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    C_p0 * (P / (W : ℝ)) *
                      (∑ e ∈ W.divisors, if (e : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (e : ℝ) else 0)) ≤
                C_p0 * P * ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  (3 * D_bd ^ 2 / (s₁ : ℝ)) * (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun h₁ _ => ?_
              -- For fixed `h₁`, factor `∑_{e ∣ W, e ∣ E} e` into `(d * g) * s₁ * s₂`!
              have hfac : ∀ h₂ : ℤ,
                  (∑ e ∈ W.divisors, if (e : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (e : ℝ) else 0) ≤
                  (s₂ : ℝ) * D_bd *
                    (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) *
                    (∑ edg ∈ (d * g).divisors, if (edg : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (edg : ℝ) else 0) := by
                intro h₂
                set E : ℤ := h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)
                have hmul1 := sum_divisors_dvd_mul_coprime (Nat.mul_pos (Nat.mul_pos hd1 hg_pos) hs1_pos) hs2_pos hcop_dgs1_s2 E
                have hmul2 := sum_divisors_dvd_mul_coprime (Nat.mul_pos hd1 hg_pos) hs1_pos hcop_dg_s1 E
                have hW_eq : (d * g * s₁ * s₂) = W := rfl
                rw [← hW_eq, hmul1, hmul2]
                -- Factor 1 (`e₁ ∣ s₁`): `(e₁ : ℤ) ∣ E ↔ (e₁ : ℤ) ∣ h₁`
                have hs1_eq : (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ E then (e₁ : ℝ) else 0) =
                    ∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun e₁ he₁ => ?_
                  have he1s1 : e₁ ∣ s₁ := Nat.dvd_of_mem_divisors he₁
                  have hcop_a1 : Nat.Coprime (Int.natAbs (a d r₁)) e₁ :=
                    (hac d hd r₁ hr₁).1.coprime_dvd_right (he1s1.trans ⟨d * g, by rw [← mul_assoc, mul_comm d, ← hgs1]; ring⟩)
                  have hcop_s2e : Nat.Coprime s₂ e₁ := hcop_s1s2.symm.coprime_dvd_right he1s1
                  have hiff : (e₁ : ℤ) ∣ E ↔ (e₁ : ℤ) ∣ h₁ := by
                    have hsub : (e₁ : ℤ) ∣ h₂ * a d r₂ * (s₁ : ℤ) :=
                      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr he1s1) _
                    have h1 : (e₁ : ℤ) ∣ E ↔ (e₁ : ℤ) ∣ h₁ * (a d r₁ * (s₂ : ℤ)) := by
                      dsimp only [E]
                      rw [show h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ) =
                        h₁ * (a d r₁ * (s₂ : ℤ)) - h₂ * a d r₂ * (s₁ : ℤ) by ring]
                      exact dvd_sub_left hsub
                    rw [h1]
                    have hcopZ : IsCoprime (a d r₁ * (s₂ : ℤ)) (e₁ : ℤ) := by
                      have haZ : IsCoprime (a d r₁) (e₁ : ℤ) := by
                        have h := Nat.isCoprime_iff_coprime.mpr hcop_a1
                        rcases Int.natAbs_eq (a d r₁) with hpos | hneg
                        · rwa [← hpos] at h
                        · obtain ⟨u, v, huv⟩ := h; exact ⟨-u, v, by linear_combination huv - u * hneg⟩
                      exact haZ.mul_left (Nat.isCoprime_iff_coprime.mpr hcop_s2e)
                    exact ⟨fun hd => hcopZ.symm.dvd_of_dvd_mul_right hd, fun hd => dvd_mul_of_dvd_left hd _⟩
                  by_cases h : (e₁ : ℤ) ∣ h₁
                  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
                  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
                -- Factor 2 (`e₂ ∣ s₂`): `≤ s₂ * τ(s₂) ≤ s₂ * D_bd`
                have hs2_le : (∑ e₂ ∈ s₂.divisors, if (e₂ : ℤ) ∣ E then (e₂ : ℝ) else 0) ≤ (s₂ : ℝ) * D_bd := by
                  have hs2_leW : s₂ ≤ 8 * D * R ^ 2 :=
                    (Nat.le_of_dvd hW_pos (dvd_mul_left s₂ _)).trans hW_le
                  have hτs2 : (s₂.divisors.card : ℝ) ≤ D_bd := hτ s₂ hs2_pos (hs2_leW.trans (le_max_left _ _))
                  calc _ ≤ ∑ _e₂ ∈ s₂.divisors, (s₂ : ℝ) := Finset.sum_le_sum fun e₂ he₂ => by
                        split_ifs
                        · exact_mod_cast Nat.le_of_dvd hs2_pos (Nat.dvd_of_mem_divisors he₂)
                        · exact Nat.cast_nonneg s₂
                    _ = (s₂.divisors.card : ℝ) * (s₂ : ℝ) := by simp
                    _ ≤ D_bd * (s₂ : ℝ) := mul_le_mul_of_nonneg_right hτs2 (Nat.cast_nonneg s₂)
                    _ = (s₂ : ℝ) * D_bd := by ring
                rw [hs1_eq]
                calc (∑ edg ∈ (d * g).divisors, if (edg : ℤ) ∣ E then (edg : ℝ) else 0) *
                        (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) *
                        (∑ e₂ ∈ s₂.divisors, if (e₂ : ℤ) ∣ E then (e₂ : ℝ) else 0)
                    ≤ (∑ edg ∈ (d * g).divisors, if (edg : ℤ) ∣ E then (edg : ℝ) else 0) *
                        (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) * ((s₂ : ℝ) * D_bd) :=
                      mul_le_mul_of_nonneg_left hs2_le (mul_nonneg
                        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
                  _ = _ := by ring
              -- Sum `edg` over `h₂ ∈ [-H, H]` via `card_int_Icc_linear_dvd_le`!
              have hsum_h2 :
                  ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    (∑ edg ∈ (d * g).divisors,
                      if (edg : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (edg : ℝ) else 0) ≤
                  3 * ((d * g : ℕ) : ℝ) * D_bd := by
                calc _ ≤ ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                        ∑ edg ∈ (d * g).divisors,
                          if (edg : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - (a d r₂ * (s₁ : ℤ)) * h₂) then (edg : ℝ) else 0 := by
                      refine (Finset.sum_le_sum fun h₂ _ => le_of_eq ?_).trans
                        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
                      refine Finset.sum_congr rfl fun edg _ => by
                        rw [show h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ) =
                          h₁ * a d r₁ * (s₂ : ℤ) - (a d r₂ * (s₁ : ℤ)) * h₂ by ring]
                  _ = ∑ edg ∈ (d * g).divisors,
                        (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter
                          (fun h₂ : ℤ => (edg : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - (a d r₂ * (s₁ : ℤ)) * h₂))).card : ℝ) *
                          (edg : ℝ) := by
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun edg _ => ?_
                      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ _edg ∈ (d * g).divisors, (3 * ((d * g : ℕ) : ℝ)) := by
                      refine Finset.sum_le_sum fun edg hedg => ?_
                      have hedg1 : 1 ≤ edg := Nat.pos_of_mem_divisors hedg
                      have hedg_dg : edg ∣ d * g := Nat.dvd_of_mem_divisors hedg
                      have hcop_a2 : Nat.Coprime (Int.natAbs (a d r₂)) edg :=
                        (hac d hd r₂ hr₂).1.coprime_dvd_right (hedg_dg.trans ⟨s₂, by rw [mul_assoc, hgs2]⟩)
                      have hcop_s1e : Nat.Coprime s₁ edg := hcop_dg_s1.symm.coprime_dvd_right hedg_dg
                      have hcopZ : IsCoprime (a d r₂ * (s₁ : ℤ)) (edg : ℤ) := by
                        have haZ : IsCoprime (a d r₂) (edg : ℤ) := by
                          have h := Nat.isCoprime_iff_coprime.mpr hcop_a2
                          rcases Int.natAbs_eq (a d r₂) with hpos | hneg
                          · rwa [← hpos] at h
                          · obtain ⟨u, v, huv⟩ := h; exact ⟨-u, v, by linear_combination huv - u * hneg⟩
                        exact haZ.mul_left (Nat.isCoprime_iff_coprime.mpr hcop_s1e)
                      have hcnt := card_int_Icc_linear_dvd_le hH hedg1 (h₁ * a d r₁ * (s₂ : ℤ)) (a d r₂ * (s₁ : ℤ)) hcopZ
                      have hmul_le : (2 * (H : ℝ) / (edg : ℝ) + 1) * (edg : ℝ) ≤ 3 * ((d * g : ℕ) : ℝ) := by
                        have hedg_pos : (0 : ℝ) < (edg : ℝ) := Nat.cast_pos.mpr hedg1
                        have hedg_le : (edg : ℝ) ≤ ((d * g : ℕ) : ℝ) := by
                          exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd1 hg_pos) hedg_dg
                        have hH_le : (H : ℝ) ≤ ((d * g : ℕ) : ℝ) := by
                          have : H ≤ d * g := hHD.trans (hdI.1.trans (Nat.le_mul_of_pos_right d hg_pos))
                          exact_mod_cast this
                        have hrew : (2 * (H : ℝ) / (edg : ℝ) + 1) * (edg : ℝ) = 2 * (H : ℝ) + (edg : ℝ) := by
                          field_simp [hedg_pos.ne']
                        linarith only [hrew, hedg_le, hH_le]
                      exact (mul_le_mul_of_nonneg_right hcnt (Nat.cast_nonneg edg)).trans hmul_le
                  _ = ((d * g).divisors.card : ℝ) * (3 * ((d * g : ℕ) : ℝ)) := by simp
                  _ ≤ D_bd * (3 * ((d * g : ℕ) : ℝ)) := by
                      have hdg_le : d * g ≤ 8 * D * R ^ 2 :=
                        (Nat.le_of_dvd hW_pos ⟨s₁ * s₂, by dsimp only [W]; ring⟩).trans hW_le
                      exact mul_le_mul_of_nonneg_right
                        (hτ (d * g) (Nat.mul_pos hd1 hg_pos) (hdg_le.trans (le_max_left _ _))) (by positivity)
                  _ = 3 * ((d * g : ℕ) : ℝ) * D_bd := by ring
              calc ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                      C_p0 * (P / (W : ℝ)) *
                        (∑ e ∈ W.divisors, if (e : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (e : ℝ) else 0)
                  ≤ ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                      C_p0 * (P / (W : ℝ)) * ((s₂ : ℝ) * D_bd *
                        (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) *
                        (∑ edg ∈ (d * g).divisors, if (edg : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (edg : ℝ) else 0)) :=
                    Finset.sum_le_sum fun h₂ _ => mul_le_mul_of_nonneg_left (hfac h₂) (by positivity)
                _ = (C_p0 * (P / (W : ℝ)) * (s₂ : ℝ) * D_bd *
                      (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) *
                      ∑ h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                        (∑ edg ∈ (d * g).divisors, if (edg : ℤ) ∣ (h₁ * a d r₁ * (s₂ : ℤ) - h₂ * a d r₂ * (s₁ : ℤ)) then (edg : ℝ) else 0) := by
                    symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                _ ≤ (C_p0 * (P / (W : ℝ)) * (s₂ : ℝ) * D_bd *
                      (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) *
                      (3 * ((d * g : ℕ) : ℝ) * D_bd) :=
                    mul_le_mul_of_nonneg_left hsum_h2 (mul_nonneg (by positivity)
                      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
                _ = C_p0 * P * ((3 * D_bd ^ 2 / (s₁ : ℝ)) *
                      (∑ e₁ ∈ s₁.divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) := by
                    have hW_cast : (W : ℝ) = ((d * g : ℕ) : ℝ) * (s₁ : ℝ) * (s₂ : ℝ) := by
                      dsimp only [W]; push_cast; ring
                    have hdg_pos : (0 : ℝ) < ((d * g : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd1 hg_pos)
                    have hs1R : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs1_pos
                    have hs2R : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs2_pos
                    rw [hW_cast]; field_simp [hdg_pos.ne', hs1R.ne', hs2R.ne']
            -- Bound Part B (`Weil + tail`)
            have hcard_H : (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 2 * (H : ℝ) := by
              have h1 : ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)).card ≤ 2 * H := by
                have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr (by omega)
                have heq : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0) =
                    (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                rw [heq, Finset.card_erase_of_mem h0, Int.card_Icc]; omega
              exact_mod_cast h1
            have hWR : (W : ℝ) ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hW_le
            have hsqW : Real.sqrt (W : ℝ) ≤ 4 * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) := by
              calc Real.sqrt (W : ℝ) ≤ Real.sqrt (8 * ((D : ℝ) * (R : ℝ) ^ 2)) :=
                    Real.sqrt_le_sqrt (by linarith only [hWR])
                _ = Real.sqrt 8 * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
                _ ≤ 4 * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
                    rw [Real.sqrt_le_left (by norm_num)]; norm_num
            have hpartB :
                (∑ _h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  ∑ _h₂ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    (C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                      C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199)) ≤
                4 * (H : ℝ) ^ 2 *
                  (4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                    8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hcard2 : (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)).card : ℝ) *
                  (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 4 * (H : ℝ) ^ 2 := by
                calc _ ≤ (2 * (H : ℝ)) * (2 * (H : ℝ)) := mul_le_mul hcard_H hcard_H (Nat.cast_nonneg _) (by positivity)
                  _ = 4 * (H : ℝ) ^ 2 := by ring
              have htermB : C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) +
                  C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199 ≤
                  4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                  8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199 := by
                have h1 : C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ) ≤
                    4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) := by
                  have hsqτ : (W.divisors.card : ℝ) ^ 2 ≤ D_bd ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτW 2
                  calc C_pW * (W.divisors.card : ℝ) ^ 2 * T_trunc * Real.sqrt (W : ℝ)
                      ≤ (C_pW * D_bd ^ 2 * T_trunc) * (4 * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqτ hC_pW.le) (by positivity))
                          hsqW (Real.sqrt_nonneg _) (by positivity)
                    _ = 4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) := by ring
                have h2 : C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199 ≤
                    8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199 := by
                  calc C_ptr * (W : ℝ) * T_trunc⁻¹ ^ 199
                      ≤ (C_ptr * (8 * (D : ℝ) * (R : ℝ) ^ 2)) * T_trunc⁻¹ ^ 199 :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWR hC_ptr.le) (by positivity)
                    _ = 8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199 := by ring
                linarith only [h1, h2]
              rw [← mul_assoc]
              exact mul_le_mul hcard2 htermB (by positivity) (by positivity)
            exact add_le_add hpartA hpartB
          · rw [ite_eq_right hLW]
            have hnn1 : 0 ≤ C_p0 * P * ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
            have hnn2 : 0 ≤ 4 * (H : ℝ) ^ 2 *
                (4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                  8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) := by positivity
            linarith only [hnn1, hnn2]
        refine (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hdrop r₁ hr₁ r₂ hr₂).trans ?_
        -- Split the sum over `(r₁, r₂)` into Part A (`m = 0`) and Part B (`Weil + tail`)
        have hsplit_r :
            (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              ((C_p0 * P * ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                  (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) +
                (4 * (H : ℝ) ^ 2 *
                  (4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                    8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)))) =
            (C_p0 * P * (3 * D_bd ^ 2) *
              ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                  (1 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                  (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) +
            (((R_set d).card : ℝ) ^ 2 *
              (4 * (H : ℝ) ^ 2 *
                (4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                  8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199))) := by
          simp_rw [Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) ?_ ?_
          · have hpull : (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                  C_p0 * P * ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                    (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) =
                C_p0 * P * ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                  ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                    (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₁ _ => by rw [Finset.mul_sum]
            have hswap : (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                  ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                    (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) =
                (3 * D_bd ^ 2) * ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                  ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                    (1 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                    (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) := by
              calc _ = ∑ r₁ ∈ R_set d, ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    ∑ r₂ ∈ R_set d,
                      (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                      (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) :=
                  Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
                _ = ∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
                    ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                      (3 * D_bd ^ 2 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                      (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) :=
                  Finset.sum_comm
                _ = _ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun h₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r₂ _ => by ring
            rw [hpull, hswap]; ring
          · simp only [Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsplit_r]
        -- Bound the `(r₁, r₂)` sum in Part A for each fixed `h₁ ≠ 0` by grouping by `g = gcd(r₁, r₂)`!
        have hpartA_sum :
            ∀ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                (1 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) ≤
              8 * (R : ℝ) * D_bd ^ 2 := by
          intro h₁ hh₁
          have hh1_ne : h₁ ≠ 0 := (Finset.mem_filter.mp hh₁).2
          have hh1_le : h₁.natAbs ≤ H := by
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1; omega
          have hτh1 : (h₁.natAbs.divisors.card : ℝ) ≤ D_bd :=
            hτ h₁.natAbs (Int.natAbs_pos.mpr hh1_ne) (hh1_le.trans (le_max_right _ _))
          -- For fixed `r₂ ∈ R_set d` and fixed divisor `g ∣ r₂`, `r₁ = g * s₁` with `s₁ ∈ Icc 1 (2 * R / g)`!
          -- Simpler: swap `r₂` outside, fiber `r₁` by `g = Nat.gcd r₁ r₂ ∈ r₂.divisors`!
          rw [Finset.sum_comm]
          have hper_r2 : ∀ r₂ ∈ R_set d,
              (∑ r₁ ∈ R_set d,
                (1 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) ≤
              4 * D_bd ^ 2 := by
            intro r₂ hr₂
            have hr2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr₂)).1
            have hr2_pos : 1 ≤ r₂ := by omega
            have hmaps : ∀ r₁ ∈ R_set d, Nat.gcd r₁ r₂ ∈ r₂.divisors := fun r₁ _ =>
              Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r₁ r₂, by omega⟩
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            have hper_g : ∀ g ∈ r₂.divisors,
                (∑ r₁ ∈ (R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g),
                  (1 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                  (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) ≤
                4 * D_bd := by
              intro g hg
              have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
              -- Every `r₁` in this fiber has `r₁ = g * s₁` with `s₁ ∈ Icc (R / g) (2 * R / g)` (or `Icc 1 (2 * R / g)`)!
              -- Wait: `r₁ ∈ [R, 2 R]` ⇒ `s₁ = r₁ / g ∈ [max 1 (R / g), 2 * R / g] ⊆ Icc S_g (2 * S_g)` where `S_g = max 1 (R / g)`?
              -- Careful: if `R / g = 0` (`g > R`, `g ≤ 2 * R`), then `s₁ = 1` ONLY (`1 ∈ Icc 1 2`)!
              -- And if `R / g ≥ 1`, `2 * R / g ≤ 2 * (R / g) + 1 ≤ 3 * (R / g)`:
              -- Even simpler: `1 / s₁ ≤ g / R` (since `g * s₁ = r₁ ≥ R`), so:
              -- `∑_{s₁ : g * s₁ ∈ [R, 2R]} (1 / s₁) * ∑_{e₁ ∣ s₁, e₁ ∣ h₁} e₁`
              -- `≤ (g / R) * ∑_{e₁ ∣ h₁} e₁ * #{s₁ ≤ 2 R / g : e₁ ∣ s₁}`
              -- `≤ (g / R) * ∑_{e₁ ∣ h₁} e₁ * ((2 * R / g) / e₁) ≤ (g / R) * (2 * R / g) * τ(|h₁|) ≤ 2 * τ(|h₁|)`!!
              have hstep : ∀ r₁ ∈ (R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g),
                  (1 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                    (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0) ≤
                  ((g : ℝ) / (R : ℝ)) *
                    (∑ e₁ ∈ h₁.natAbs.divisors, if e₁ ∣ (r₁ / g) then (e₁ : ℝ) else 0) := by
                intro r₁ hr₁
                obtain ⟨hr1m, hg_eq⟩ := Finset.mem_filter.mp hr₁
                rw [hg_eq]
                have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
                have hgr1 : g ∣ r₁ := hg_eq ▸ Nat.gcd_dvd_left r₁ r₂
                have hs1_pos : 1 ≤ r₁ / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgr1) hg1
                have hs1_ge : (R : ℝ) / (g : ℝ) ≤ ((r₁ / g : ℕ) : ℝ) := by
                  rw [div_le_iff₀ (Nat.cast_pos.mpr hg1)]
                  have : R ≤ r₁ / g * g := by rw [Nat.div_mul_cancel hgr1]; exact hr1I.1
                  exact_mod_cast this
                have hinv : 1 / ((r₁ / g : ℕ) : ℝ) ≤ (g : ℝ) / (R : ℝ) := by
                  calc 1 / ((r₁ / g : ℕ) : ℝ) ≤ 1 / ((R : ℝ) / (g : ℝ)) :=
                        one_div_le_one_div_of_le (div_pos hRpos (Nat.cast_pos.mpr hg1)) hs1_ge
                    _ = (g : ℝ) / (R : ℝ) := by rw [one_div_div]
                have hfilt : (r₁ / g).divisors.filter (fun e₁ : ℕ => (e₁ : ℤ) ∣ h₁) =
                    h₁.natAbs.divisors.filter (fun e₁ : ℕ => e₁ ∣ (r₁ / g)) := by
                  ext e₁; simp only [Finset.mem_filter, Nat.mem_divisors]
                  constructor
                  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨Int.natCast_dvd.mp h2, Int.natAbs_ne_zero.mpr hh1_ne⟩, h1⟩
                  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, by omega⟩, Int.natCast_dvd.mpr h1⟩
                rw [← Finset.sum_filter, hfilt, Finset.sum_filter]
                exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              refine (Finset.sum_le_sum hstep).trans ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
              have hinner_e : ∀ e₁ ∈ h₁.natAbs.divisors,
                  (∑ r₁ ∈ (R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g),
                    if e₁ ∣ r₁ / g then (e₁ : ℝ) else 0) ≤ 2 * (R : ℝ) / (g : ℝ) := by
                intro e₁ he₁
                have he1_pos : 1 ≤ e₁ := Nat.pos_of_mem_divisors he₁
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hsub : ((R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g)).filter (fun r₁ => e₁ ∣ r₁ / g) ⊆
                    (Finset.Icc 1 (2 * R / (g * e₁))).image (fun q => g * e₁ * q) := by
                  intro r₁ hr₁
                  obtain ⟨hr1g, he1d⟩ := Finset.mem_filter.mp hr₁
                  obtain ⟨hr1m, hg_eq⟩ := Finset.mem_filter.mp hr1g
                  have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
                  have hgr1 : g ∣ r₁ := hg_eq ▸ Nat.gcd_dvd_left r₁ r₂
                  obtain ⟨q, hq⟩ := he1d
                  have hmul : g * e₁ * q = r₁ := by
                    calc g * e₁ * q = g * (e₁ * q) := by ring
                      _ = g * (r₁ / g) := by rw [hq]
                      _ = r₁ := Nat.mul_div_cancel' hgr1
                  have hq1 : 1 ≤ q := by
                    by_contra hlt; push Not at hlt
                    have hq0 : q = 0 := by omega
                    subst hq0; simp at hmul; omega
                  have hqle : q ≤ 2 * R / (g * e₁) :=
                    (Nat.le_div_iff_mul_le (Nat.mul_pos hg1 he1_pos)).mpr (by rw [mul_comm, hmul]; exact hr1I.2)
                  exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, hmul⟩
                have hcard : (((R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g)).filter (fun r₁ => e₁ ∣ r₁ / g)).card ≤
                    2 * R / (g * e₁) := by
                  calc _ ≤ ((Finset.Icc 1 (2 * R / (g * e₁))).image (fun q => g * e₁ * q)).card :=
                        Finset.card_le_card hsub
                    _ ≤ (Finset.Icc 1 (2 * R / (g * e₁))).card := Finset.card_image_le
                    _ = 2 * R / (g * e₁) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
                have hle : ((2 * R / (g * e₁) : ℕ) : ℝ) * (e₁ : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hg1)]
                  have : 2 * R / (g * e₁) * (g * e₁) ≤ 2 * R := Nat.div_mul_le_self (2 * R) (g * e₁)
                  have hcast : ((2 * R / (g * e₁) : ℕ) : ℝ) * ((g : ℝ) * (e₁ : ℝ)) ≤ 2 * (R : ℝ) := by
                    exact_mod_cast this
                  linarith only [hcast]
                exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg e₁)).trans hle
              calc ((g : ℝ) / (R : ℝ)) * ∑ e₁ ∈ h₁.natAbs.divisors, _
                  ≤ ((g : ℝ) / (R : ℝ)) * ∑ _e₁ ∈ h₁.natAbs.divisors, (2 * (R : ℝ) / (g : ℝ)) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_e) (by positivity)
                _ = 2 * (h₁.natAbs.divisors.card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
                    field_simp [hRpos.ne', hgR.ne']
                _ ≤ 4 * D_bd := by linarith only [hτh1, hDbd]
            have hr2_le : r₂ ≤ 8 * D * R ^ 2 := by
              have h1 : r₂ ≤ 2 * R := hr2I.2
              calc r₂ ≤ 2 * R := h1
                _ ≤ 2 * R * (4 * D * R) := Nat.le_mul_of_pos_right _ (by positivity)
                _ = 8 * D * R ^ 2 := by ring
            have hτr2 : (r₂.divisors.card : ℝ) ≤ D_bd := hτ r₂ hr2_pos (hr2_le.trans (le_max_left _ _))
            calc ∑ g ∈ r₂.divisors, _ ≤ ∑ _g ∈ r₂.divisors, (4 * D_bd) := Finset.sum_le_sum hper_g
              _ = (r₂.divisors.card : ℝ) * (4 * D_bd) := by simp
              _ ≤ D_bd * (4 * D_bd) := mul_le_mul_of_nonneg_right hτr2 (by positivity)
              _ = 4 * D_bd ^ 2 := by ring
          calc ∑ r₂ ∈ R_set d, _ ≤ ∑ _r₂ ∈ R_set d, (4 * D_bd ^ 2) := Finset.sum_le_sum hper_r2
            _ = ((R_set d).card : ℝ) * (4 * D_bd ^ 2) := by simp
            _ ≤ (2 * (R : ℝ)) * (4 * D_bd ^ 2) := mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
            _ = 8 * (R : ℝ) * D_bd ^ 2 := by ring
        have hcard_H : (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 2 * (H : ℝ) := by
          have h1 : ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)).card ≤ 2 * H := by
            have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr (by omega)
            have heq : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0) =
                (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq, Finset.card_erase_of_mem h0, Int.card_Icc]; omega
          exact_mod_cast h1
        have hA_tot : C_p0 * P * (3 * D_bd ^ 2) *
            (∑ h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0),
              ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
                (1 / ((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ)) *
                (∑ e₁ ∈ (r₁ / Nat.gcd r₁ r₂).divisors, if (e₁ : ℤ) ∣ h₁ then (e₁ : ℝ) else 0)) ≤
            64 * C_p0 * P * (R : ℝ) * (H : ℝ) * D_bd ^ 4 := by
          calc _ ≤ C_p0 * P * (3 * D_bd ^ 2) * ((2 * (H : ℝ)) * (8 * (R : ℝ) * D_bd ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc _ ≤ ∑ _h₁ ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0), (8 * (R : ℝ) * D_bd ^ 2) :=
                      Finset.sum_le_sum hpartA_sum
                  _ = (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)).card : ℝ) * (8 * (R : ℝ) * D_bd ^ 2) := by simp
                  _ ≤ (2 * (H : ℝ)) * (8 * (R : ℝ) * D_bd ^ 2) := mul_le_mul_of_nonneg_right hcard_H (by positivity)
            _ = 48 * C_p0 * P * (R : ℝ) * (H : ℝ) * D_bd ^ 4 := by ring
            _ ≤ 64 * C_p0 * P * (R : ℝ) * (H : ℝ) * D_bd ^ 4 := by
                have : 0 ≤ 16 * C_p0 * P * (R : ℝ) * (H : ℝ) * D_bd ^ 4 := by positivity
                linarith only [this]
        have hB_tot : ((R_set d).card : ℝ) ^ 2 *
            (4 * (H : ℝ) ^ 2 *
              (4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)) ≤
            (128 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
              256 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
              (R : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
          have hR2 : ((R_set d).card : ℝ) ^ 2 ≤ 4 * (R : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg _) (hRcard d hd) 2; linarith only [this]
          calc _ ≤ (4 * (R : ℝ) ^ 2) * (4 * (H : ℝ) ^ 2 *
                (4 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                  8 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)) :=
                mul_le_mul_of_nonneg_right hR2 (by positivity)
            _ = (64 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                  128 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
                  (R : ℝ) ^ 2 * (H : ℝ) ^ 2 := by ring
            _ ≤ (128 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                  256 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
                  (R : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
                have h1 : 64 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                    128 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199 ≤
                    128 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                    256 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199 := by
                  have ha : 0 ≤ 64 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) := by positivity
                  have hb : 0 ≤ 128 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199 := by positivity
                  linarith only [ha, hb]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (sq_nonneg _)
        exact add_le_add hA_tot hB_tot
      set perD : ℝ := 64 * C_p0 * P * (R : ℝ) * (H : ℝ) * D_bd ^ 4 +
          (128 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
            256 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
            (R : ℝ) ^ 2 * (H : ℝ) ^ 2
      calc ∑ d ∈ D_set, _
          ≤ ∑ _d ∈ D_set, perD := Finset.sum_le_sum hper_d
        _ = (D_set.card : ℝ) * perD := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D : ℝ)) * perD := mul_le_mul_of_nonneg_right hDcard (by positivity)
        _ = _ := by dsimp only [perD]; ring
    calc C0 ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * ∑ d ∈ D_set, _
        ≤ C0 ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 *
            (128 * C_p0 * P * (D : ℝ) * (R : ℝ) * (H : ℝ) * D_bd ^ 4 +
              (256 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                512 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
                (D : ℝ) * (R : ℝ) ^ 2 * (H : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_d_le (by positivity)
      _ = _ := by ring
  -- Step 4: Take square root of `hCS` + `hQ_bound` and add `hstep1_err`!
  set Inside : ℝ :=
    (D : ℝ) * P *
      (P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 +
        (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
          (D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
            (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199))
  have hmain_sq : ‖mainSum‖ ^ 2 ≤ C_sq * Inside := by
    refine hCS.trans ((mul_le_mul_of_nonneg_left hQ_bound (by positivity)).trans ?_)
    dsimp only [C_sq, Inside]
    have hnn1 : 0 ≤ (D : ℝ) * P * P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 := by positivity
    have hnn2 : 0 ≤ (D : ℝ) * P * (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
        D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) := by positivity
    have hnn3 : 0 ≤ (D : ℝ) * P * (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
        (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199 := by positivity
    have hC0sq : 0 ≤ C0 ^ 2 := sq_nonneg C0
    have h1 : 512 * C_p0 ≤ 512 * C_p0 + 1024 * C_pW + 2048 * C_ptr := by linarith only [hC_pW, hC_ptr]
    have h2 : 1024 * C_pW ≤ 512 * C_p0 + 1024 * C_pW + 2048 * C_ptr := by linarith only [hC_p0, hC_ptr]
    have h3 : 2048 * C_ptr ≤ 512 * C_p0 + 1024 * C_pW + 2048 * C_ptr := by linarith only [hC_p0, hC_pW]
    have hlhs : 4 * (D : ℝ) * P * (C0 ^ 2 *
          (128 * C_p0 * P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 +
            (256 * C_pW * D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
              512 * C_ptr * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199) *
              (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2)) =
        C0 ^ 2 * ((512 * C_p0) * ((D : ℝ) * P * P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4) +
          (1024 * C_pW) * ((D : ℝ) * P * (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
            D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2)) +
          (2048 * C_ptr) * ((D : ℝ) * P * (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
            (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)) := by ring
    have hrhs : C0 ^ 2 * (512 * C_p0 + 1024 * C_pW + 2048 * C_ptr) *
          ((D : ℝ) * P * (P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4 +
            (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
              (D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2) +
                (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199))) =
        C0 ^ 2 * ((512 * C_p0 + 1024 * C_pW + 2048 * C_ptr) *
            ((D : ℝ) * P * P * (D : ℝ) * (R : ℝ) * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) * D_bd ^ 4) +
          (512 * C_p0 + 1024 * C_pW + 2048 * C_ptr) *
            ((D : ℝ) * P * (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
              D_bd ^ 2 * T_trunc * Real.sqrt ((D : ℝ) * (R : ℝ) ^ 2)) +
          (512 * C_p0 + 1024 * C_pW + 2048 * C_ptr) *
            ((D : ℝ) * P * (D : ℝ) * (R : ℝ) ^ 2 * (K / ((D : ℝ) * (R : ℝ))) ^ 2 * (H : ℝ) ^ 2 *
              (D : ℝ) * (R : ℝ) ^ 2 * T_trunc⁻¹ ^ 199)) := by ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ hC0sq
    have m1 := mul_le_mul_of_nonneg_right h1 hnn1
    have m2 := mul_le_mul_of_nonneg_right h2 hnn2
    have m3 := mul_le_mul_of_nonneg_right h3 hnn3
    linarith only [m1, m2, m3]
  have hmain_norm : ‖mainSum‖ ≤ Real.sqrt C_sq * Real.sqrt Inside := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ C_sq)]
    calc ‖mainSum‖ = Real.sqrt (‖mainSum‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C_sq * Inside) := Real.sqrt_le_sqrt hmain_sq
  have htri : ‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ)‖ ≤
      ‖(∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ)) - mainSum‖ +
      ‖mainSum‖ := by
    simpa [sub_add_cancel] using norm_add_le
      ((∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * (type1SmoothDisc P_set L K_cap (d * r) K (a d r) : ℂ)) - mainSum)
      mainSum
  set C_big : ℝ := max (max (16 * C_cop) (16 * C_tr)) (Real.sqrt C_sq + 1)
  have hC1 : 16 * C_cop ≤ C_big := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : 16 * C_tr ≤ C_big := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : Real.sqrt C_sq ≤ C_big := (by linarith : Real.sqrt C_sq ≤ Real.sqrt C_sq + 1).trans (le_max_right _ _)
  have hb1 : 16 * C_cop * (P * D_bd ^ 2) ≤ C_big * (P * D_bd ^ 2) :=
    mul_le_mul_of_nonneg_right hC1 (by positivity)
  have hb2 : 16 * C_tr * (P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199) ≤
      C_big * (P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hb3 : Real.sqrt C_sq * Real.sqrt Inside ≤ C_big * Real.sqrt Inside :=
    mul_le_mul_of_nonneg_right hC3 (Real.sqrt_nonneg _)
  have hdist : C_big * (P * D_bd ^ 2 + P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199 + Real.sqrt Inside) =
      C_big * (P * D_bd ^ 2) + C_big * (P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199) + C_big * Real.sqrt Inside := by ring
  have hrew1 : 16 * C_cop * P * D_bd ^ 2 = 16 * C_cop * (P * D_bd ^ 2) := by ring
  have hrew2 : 16 * C_tr * P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199 =
      16 * C_tr * (P * (D : ℝ) * (R : ℝ) * T_trunc⁻¹ ^ 199) := by ring
  linarith only [htri, hstep1_err, hmain_norm, hb1, hb2, hb3, hdist, hrew1, hrew2]

end
end MaynardPascadi.Part1Type1
