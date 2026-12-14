import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailClassify
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.PrimeTransfer

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- Keep the decomposition local with the original identity.

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma long_hb_sum_eq_dyadic {p : ℕ} [Fact p.Prime] (a : ℤ) (X' Z E : ℕ)
    (hZ1 : 1 ≤ Z) (hZX' : Z ≤ X') (hX'Z3 : X' < Z ^ 3) (hX'E : X' < 2 ^ E) :
    ∑ n ∈ Finset.Icc 1 X',
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * normKl p ((a : ZMod p) * (n : ZMod p)) =
    ∑ j ∈ Finset.Icc 1 3,
      (((((-1 : ℝ) ^ (j - 1)) * ((Nat.choose 3 j : ℕ) : ℝ) / (j : ℝ) : ℝ) : ℂ)) *
        ∑ r : Fin j,
          ∑ eu ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
            ∑ ev ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
              ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
                ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
                  if (∏ i, u i) * (∏ i, v i) ≤ X' then
                    (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                      normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
                  else 0 := by
  have h1 : ∑ n ∈ Finset.Icc 1 X',
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * normKl p ((a : ZMod p) * (n : ZMod p)) =
      ∑ j ∈ Finset.Icc 1 3,
        (((((-1 : ℝ) ^ (j - 1)) * ((Nat.choose 3 j : ℕ) : ℝ) / (j : ℝ) : ℝ) : ℂ)) *
          ∑ n ∈ Finset.Icc 1 X',
            ∑ mn ∈ ((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z)) ×ˢ
                    (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'))).filter
                      (fun mn => (∏ i, mn.1 i) * (∏ i, mn.2 i) = n),
              (((∏ i, ((ArithmeticFunction.moebius (mn.1 i) : ℤ) : ℝ)) *
                Real.log (∏ i : Fin j, (mn.2 i : ℝ)) : ℝ) : ℂ) *
                normKl p ((a : ZMod p) * (n : ZMod p)) := by
    have hpt : ∀ n ∈ Finset.Icc 1 X',
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * normKl p ((a : ZMod p) * (n : ZMod p)) =
        ∑ j ∈ Finset.Icc 1 3,
          (((((-1 : ℝ) ^ (j - 1)) * ((Nat.choose 3 j : ℕ) : ℝ) / (j : ℝ) : ℝ) : ℂ)) *
            ∑ mn ∈ ((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z)) ×ˢ
                    (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'))).filter
                      (fun mn => (∏ i, mn.1 i) * (∏ i, mn.2 i) = n),
              (((∏ i, ((ArithmeticFunction.moebius (mn.1 i) : ℤ) : ℝ)) *
                Real.log (∏ i : Fin j, (mn.2 i : ℝ)) : ℝ) : ℂ) *
                normKl p ((a : ZMod p) * (n : ZMod p)) := by
      intro n hn
      have hnI := Finset.mem_Icc.mp hn
      have hhb := Conjectures.Goldbach.HeathBrown1982GeneralizedVaughanIdentity 3 Z n
        (by norm_num) hZ1 hnI.1 (lt_of_le_of_lt hnI.2 hX'Z3)
      rw [hhb, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext mn
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hprod⟩
        exact ⟨⟨h1, fun i => ⟨(h2 i).1, le_trans (h2 i).2 hnI.2⟩⟩, hprod⟩
      · rintro ⟨⟨h1, h2⟩, hprod⟩
        refine ⟨⟨h1, fun i => ⟨(h2 i).1, ?_⟩⟩, hprod⟩
        have hdvd : mn.2 i ∣ n := by
          rw [← hprod]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        exact Nat.le_of_dvd (by omega) hdvd
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  rw [h1]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  have hfib : ∑ n ∈ Finset.Icc 1 X',
        ∑ mn ∈ ((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z)) ×ˢ
                (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'))).filter
                  (fun mn => (∏ i, mn.1 i) * (∏ i, mn.2 i) = n),
          (((∏ i, ((ArithmeticFunction.moebius (mn.1 i) : ℤ) : ℝ)) *
            Real.log (∏ i : Fin j, (mn.2 i : ℝ)) : ℝ) : ℂ) *
            normKl p ((a : ZMod p) * (n : ZMod p)) =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'),
          if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              (∑ r : Fin j, Real.log (v r : ℝ)) : ℝ) : ℂ) *
              normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0 := by
    have hrew1 : ∑ n ∈ Finset.Icc 1 X',
          ∑ mn ∈ ((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z)) ×ˢ
                  (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'))).filter
                    (fun mn => (∏ i, mn.1 i) * (∏ i, mn.2 i) = n),
            (((∏ i, ((ArithmeticFunction.moebius (mn.1 i) : ℤ) : ℝ)) *
              Real.log (∏ i : Fin j, (mn.2 i : ℝ)) : ℝ) : ℂ) *
              normKl p ((a : ZMod p) * (n : ZMod p)) =
        ∑ n ∈ Finset.Icc 1 X',
          ∑ mn ∈ (((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z)) ×ˢ
                  (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'))).filter
                    (fun mn => (∏ i, mn.1 i) * (∏ i, mn.2 i) ≤ X')).filter
                    (fun mn => (∏ i, mn.1 i) * (∏ i, mn.2 i) = n),
            (((∏ i, ((ArithmeticFunction.moebius (mn.1 i) : ℤ) : ℝ)) *
              Real.log (∏ i : Fin j, (mn.2 i : ℝ)) : ℝ) : ℂ) *
              normKl p ((a : ZMod p) * (((∏ i, mn.1 i) * (∏ i, mn.2 i) : ℕ) : ZMod p)) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hnle : n ≤ X' := (Finset.mem_Icc.mp hn).2
      refine Finset.sum_congr ?_ (fun mn hmn => ?_)
      · ext mn; simp only [Finset.mem_filter]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ hnle⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rw [(Finset.mem_filter.mp hmn).2]
    rw [hrew1, Finset.sum_fiberwise_of_maps_to]
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v hv => ?_))
      split_ifs with hle
      · rw [Fintype.mem_piFinset] at hv
        have hv_ne : ∀ i : Fin j, (v i : ℝ) ≠ 0 := by
          intro i; have := (Finset.mem_Icc.mp (hv i)).1; exact_mod_cast (show v i ≠ 0 by omega)
        rw [Real.log_prod (fun i _ => hv_ne i)]
      · rfl
    · intro mn hmn
      have ⟨hprod, hle⟩ := Finset.mem_filter.mp hmn
      have ⟨hu, hv⟩ := Finset.mem_product.mp hprod
      rw [Fintype.mem_piFinset] at hu hv
      have hpos : 1 ≤ (∏ i, mn.1 i) * (∏ i, mn.2 i) := Nat.mul_pos
        (Finset.one_le_prod (fun i _ => (Finset.mem_Icc.mp (hu i)).1))
        (Finset.one_le_prod (fun i _ => (Finset.mem_Icc.mp (hv i)).1))
      exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  rw [hfib]
  have hlog_swap : ∑ u ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'),
          (if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              (∑ r : Fin j, Real.log (v r : ℝ)) : ℝ) : ℂ) *
              normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0) =
      ∑ r : Fin j,
        ∑ u ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z),
          ∑ v ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'),
            if (∏ i, u i) * (∏ i, v i) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
            else 0 := by
    have hinner : ∀ (u v : Fin j → ℕ), (if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
            (∑ r : Fin j, Real.log (v r : ℝ)) : ℝ) : ℂ) *
            normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0) =
        ∑ r : Fin j, if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0 := by
      intro u v
      split_ifs
      · rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      · simp
    simp_rw [hinner]
    trans ∑ u ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 Z),
        ∑ r : Fin j,
          ∑ v ∈ Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X'),
            if (∏ i, u i) * (∏ i, v i) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
            else 0
    · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    · exact Finset.sum_comm
  rw [hlog_swap]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [sum_piFinset_biUnion E (fun _ : Fin j => Z) (fun _ => lt_of_le_of_lt hZX' hX'E)]
  refine Finset.sum_congr rfl (fun eu _ => ?_)
  trans ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ ev ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
        ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
          if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
              normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    exact sum_piFinset_biUnion E (fun _ : Fin j => X') (fun _ => hX'E) _
  · exact Finset.sum_comm

end KmsFkm.Medium

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- Assemble the full weighted sum above p for θ in [1,17/16].

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

set_option maxHeartbeats 1600000 in
lemma medium_assembly {p : ℕ} [Fact p.Prime] (a : ℤ) (ha_ne : (a : ZMod p) ≠ 0)
    (X' : ℕ) (hpX : p < X') (hXhi : (X' : ℝ) ≤ (p : ℝ) ^ (17 / 16 : ℝ))
    (hX'_ge8 : 8 ≤ X') (hlog2_div : Real.log 2 / Real.log (p : ℝ) ≤ 1 / 256)
    (ε C_d : ℝ) (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    ‖mangSum p X' a‖ ≤
      27 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε) *
        (p : ℝ) ^ (Real.log (X' : ℝ) / Real.log (p : ℝ) - 1 / 32) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_ge1 := hp1.le
  have hX'_pos : (0 : ℝ) < X' := by exact_mod_cast (show 0 < X' by omega)
  have hlogp_pos := Real.log_pos hp1
  have hlogp_nn := hlogp_pos.le
  have hlog := (div_le_iff₀ hlogp_pos).mp hlog2_div
  have hlog1 : 1 ≤ Real.log (p : ℝ) := by linarith [Real.log_two_gt_d9]
  have hCd_pos : 0 < C_d := by linarith
  have hX2 : X' ≤ p ^ 2 := by
    have h := hXhi.trans (Real.rpow_le_rpow_of_exponent_le hp_ge1 (show (17 / 16 : ℝ) ≤ (2 : ℕ) by norm_num))
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  have hP4 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) (by positivity), Real.log_rpow hp_pos]
    linarith
  let Z := ⌊(X' : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ_le_2 : (Z : ℝ) ≤ 2 * (X' : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (X' : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X' by omega)) (by norm_num)
    have h2 : (⌊(X' : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ (X' : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    dsimp only [Z]; push_cast; linarith
  have hZX' : Z ≤ X' := by
    have h1 : (X' : ℝ) ^ ((1 : ℝ) / 3) ≤ (X' : ℝ) / 2 := by
      have h8R : (8 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'_ge8
      have hcube : ((X' : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (X' : ℝ) := by
        rw [← Real.rpow_natCast ((X' : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hX'_pos.le]; norm_num
      have h2cube : (2 : ℝ) ≤ (X' : ℝ) ^ ((1 : ℝ) / 3) := by
        calc (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
              have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
              rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (X' : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) h8R (by norm_num)
      have hsq : (4 : ℝ) ≤ ((X' : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by nlinarith
      have hmul : 2 * (X' : ℝ) ^ ((1 : ℝ) / 3) ≤ ((X' : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by nlinarith
      linarith
    have : (Z : ℝ) ≤ (X' : ℝ) := le_trans hZ_le_2 (by linarith)
    exact_mod_cast this
  have hX'Z3 : X' < Z ^ 3 := by
    have h1 : (X' : ℝ) ^ ((1 : ℝ) / 3) < (Z : ℝ) := by
      dsimp only [Z]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((X' : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (Z : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    have h3 : ((X' : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (X' : ℝ) := by
      rw [← Real.rpow_natCast ((X' : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hX'_pos.le]; norm_num
    rw [h3] at h2
    exact_mod_cast h2
  let E := Nat.log 2 X' + 1
  have hX'E : X' < 2 ^ E := Nat.lt_pow_succ_log_self (by norm_num) X'
  have hE_le : (E : ℝ) ≤ 2 + 2 * Real.log (p : ℝ) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 X') ≤ (X' : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show X' ≠ 0 by omega)
    have h2 := Real.log_le_log (by positivity) (h1.trans hXhi)
    rw [Real.log_pow, Real.log_rpow hp_pos] at h2
    have hlog2 : (17 : ℝ) / 32 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : (Nat.log 2 X' : ℝ) ≤ 2 * Real.log (p : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X'))]
    dsimp only [E]; push_cast; linarith

  let θ : ℝ := Real.log (X' : ℝ) / Real.log (p : ℝ)
  have hθ_lo : 1 ≤ θ := by
    dsimp only [θ]
    rw [le_div_iff₀ hlogp_pos, one_mul]
    exact Real.log_le_log hp_pos (by exact_mod_cast hpX.le)
  have hθ_hi : θ ≤ 17 / 16 := by
    dsimp only [θ]
    rw [div_le_iff₀ hlogp_pos]
    have hl := Real.log_le_log hX'_pos hXhi
    rwa [Real.log_rpow hp_pos] at hl
  let T_tgt : ℝ := θ - 1 / 32

  let Tsub : ℕ := ⌊(p : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hTsub_ge2 : 2 ≤ Tsub := (Nat.le_floor_iff (by positivity)).mpr hP4
  have hTsub_pos : 1 ≤ Tsub := by omega
  have hTsub_le : (Tsub : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hTsub_ge : (p : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (Tsub : ℝ) := by
    have h1 : (p : ℝ) ^ ((1 : ℝ) / 10) < (Tsub : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (Tsub : ℝ) := by exact_mod_cast hTsub_ge2
    linarith

  have hbox_bd : ∀ j ∈ Finset.Icc 1 3, ∀ (r : Fin j)
      (eu ev : Fin j → ℕ),
      ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
        ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
          if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
              normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0‖ ≤
        8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
    intro j hj r eu ev
    exact long_box_bound ha_ne (Finset.mem_Icc.mp hj).2 r eu ev Z X' Tsub hZX' hX2 hX'_pos
      hZ_le_2 hTsub_pos hTsub_le hTsub_ge (1/256) ε C_d θ T_tgt rfl hlog1 hε hCd1 hDiv
      rfl hθ_lo hθ_hi rfl hlog2_div

  have hhb_bd : ‖∑ n ∈ Finset.Icc 1 X', ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        normKl p ((a : ZMod p) * (n : ZMod p))‖ ≤
      27 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
    rw [long_hb_sum_eq_dyadic a X' Z E hZ1 hZX' hX'Z3 hX'E]
    refine le_trans (norm_sum_le _ _) ?_
    have hper_j : ∀ j ∈ Finset.Icc 1 3,
        ‖(((((-1 : ℝ) ^ (j - 1)) * ((Nat.choose 3 j : ℕ) : ℝ) / (j : ℝ) : ℝ) : ℂ)) *
          ∑ r : Fin j,
            ∑ eu ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
              ∑ ev ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
                ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
                  ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
                    if (∏ i, u i) * (∏ i, v i) ≤ X' then
                      (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                        normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
                    else 0‖ ≤
        9 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
      intro j hj
      have hjI := Finset.mem_Icc.mp hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcoef : |((-1 : ℝ) ^ (j - 1)) * ((Nat.choose 3 j : ℕ) : ℝ) / (j : ℝ)| ≤ 3 := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by exact_mod_cast hjI.1 : (0 : ℝ) < (j : ℝ))]
        have hch : Nat.choose 3 j ≤ 3 := by
          rcases hjI with ⟨hj1_n, hj3_n⟩
          interval_cases j <;> decide
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjI.1
        calc ((Nat.choose 3 j : ℕ) : ℝ) / (j : ℝ) ≤ 3 / 1 := div_le_div₀ (by norm_num) (by exact_mod_cast hch) zero_lt_one hj1
          _ = 3 := div_one 3
      have hE_pow : ((E : ℝ) ^ j) * ((E : ℝ) ^ j) ≤ (3 + 2 * Real.log (p : ℝ)) ^ 6 := by
        have hE1 : (E : ℝ) ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
        have hL1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
        calc (E : ℝ) ^ j * (E : ℝ) ^ j = (E : ℝ) ^ (2 * j) := by rw [← pow_add, two_mul]
          _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ (2 * j) := pow_le_pow_left₀ (Nat.cast_nonneg E) hE1 (2 * j)
          _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 6 := pow_le_pow_right₀ hL1 (by omega)
      set Bbox : ℝ := 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt
      have hBbox_nn : 0 ≤ Bbox := by positivity
      have hsum_r : ‖∑ r : Fin j,
            ∑ eu ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
              ∑ ev ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
                ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
                  ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
                    if (∏ i, u i) * (∏ i, v i) ≤ X' then
                      (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                        normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
                    else 0‖ ≤
          3 * (3 + 2 * Real.log (p : ℝ)) ^ 6 * Bbox := by
        refine le_trans (norm_sum_le _ _) ?_
        have hper_r : ∀ r : Fin j,
            ‖∑ eu ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
              ∑ ev ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
                ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
                  ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
                    if (∏ i, u i) * (∏ i, v i) ≤ X' then
                      (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                        normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
                    else 0‖ ≤
            ((E : ℝ) ^ j * (E : ℝ) ^ j) * Bbox := by
          intro r
          refine le_trans (norm_sum_le _ _) ?_
          have h1 : ∑ eu ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
                ‖∑ ev ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
                  ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
                    ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
                      if (∏ i, u i) * (∏ i, v i) ≤ X' then
                        (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                          normKl p ((a : ZMod p) * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
                      else 0‖ ≤
              ∑ _eu ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
                ((E : ℝ) ^ j) * Bbox := by
            refine Finset.sum_le_sum (fun eu _ => le_trans (norm_sum_le _ _) ?_)
            refine le_trans (Finset.sum_le_sum (fun ev _ => hbox_bd j hj r eu ev)) ?_
            rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          refine le_trans h1 ?_
          rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
        refine le_trans (Finset.sum_le_sum (fun r _ => hper_r r)) ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hjR : (j : ℝ) ≤ 3 := by exact_mod_cast hjI.2
        calc (j : ℝ) * (((E : ℝ) ^ j * (E : ℝ) ^ j) * Bbox)
            = ((j : ℝ) * ((E : ℝ) ^ j * (E : ℝ) ^ j)) * Bbox := by ring
          _ ≤ (3 * (3 + 2 * Real.log (p : ℝ)) ^ 6) * Bbox :=
              mul_le_mul_of_nonneg_right (mul_le_mul hjR hE_pow (by positivity) (by norm_num)) hBbox_nn
      calc |((-1 : ℝ) ^ (j - 1)) * ((Nat.choose 3 j : ℕ) : ℝ) / (j : ℝ)| * _
          ≤ 3 * (3 * (3 + 2 * Real.log (p : ℝ)) ^ 6 * Bbox) :=
            mul_le_mul hcoef hsum_r (norm_nonneg _) (by norm_num)
        _ = 9 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
            dsimp only [Bbox]; ring
    refine le_trans (Finset.sum_le_sum hper_j) ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    norm_num; ring_nf; rfl
  exact hhb_bd

end KmsFkm.Medium

open Finset Fkm2014Kl
noncomputable section
namespace KmsFkm.Medium

lemma mang_trivial (p : ℕ) [Fact p.Prime] (Y : ℕ) (a : ℤ) :
    ‖mangSum p Y a‖ ≤ 20 * (Y : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s := Icc 1 Y) (fun n _ => mangTerm_le (inverseKl_bound p) a n)).trans ?_
  rw [← mul_sum]
  have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg Y)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hpsi
  have hsub : ∑ n ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ Icc 0 Y, ArithmeticFunction.vonMangoldt n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hl : Real.log 4 + 4 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) Y)]

def loss (D : ℝ) := 27 * 8192 * D ^ 12 * (4003 : ℝ) ^ 10

lemma absorb {p : ℕ} [Fact p.Prime] {Y : ℕ} (hY : 1 ≤ Y) {D : ℝ} (hD : 0 < D)
    {η : ℝ} (he : η < (1 : ℝ) / 48) :
    27 * 8192 * D ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 *
        (p : ℝ) ^ (12 * (1 / 10000 : ℝ)) *
        (p : ℝ) ^ (Real.log (Y : ℝ) / Real.log (p : ℝ) - 1 / 32) ≤
      loss D * primeScale p η Y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hl := Real.log_nonneg hp
  have hb : 3 + 2 * Real.log (p : ℝ) ≤ 4003 * (p : ℝ) ^ (1 / 2000 : ℝ) := by
    linarith [log_le_inv_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2000) hp,
      Real.one_le_rpow hp (by norm_num : (0 : ℝ) ≤ 1 / 2000)]
  have hc := pow_le_pow_left₀ (by positivity) hb 10
  rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 2000 : ℝ)),
    ← Real.rpow_mul hp0.le] at hc
  have hL : 0 < loss D := by unfold loss; positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity))
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_scale hp0 hY0 η) hL.le)
  simp only [← mul_assoc]
  unfold loss
  conv_rhs => rw [← exp_eq (p := p) hY]
  rw [mul_assoc (_ * (4003 : ℝ) ^ 10), mul_assoc (_ * (4003 : ℝ) ^ 10),
    mul_assoc (_ * (4003 : ℝ) ^ 10)]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
  exact Real.rpow_le_rpow_of_exponent_le hp (by push_cast; linarith)

theorem mang_medium {η : ℝ} (hη : 0 < η) (he : η < (1 : ℝ) / 48) :
    mangRange (fun p Y => p < Y ∧ (Y : ℝ) ≤ (p : ℝ) ^ (17 / 16 : ℝ)) η := by
  obtain ⟨D₀, _, hd₀⟩ := Conjectures.Goldbach.DivisorCountSubpower (1 / 10000) (by norm_num)
  let D := max 1 D₀
  have hd : 1 ≤ D := le_max_left _ _
  have hd' : 0 < D := by linarith
  have hl : 0 < loss D := by unfold loss; positivity
  have hdiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ D * (m : ℝ) ^ (1 / 10000 : ℝ) :=
    fun m hm => (hd₀ m hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨P, hP⟩ := exists_nat_rpow_ge 2 (1 / 256) (by norm_num)
  let Q := max 8 P
  refine ⟨max (loss D) (20 * (Q : ℝ) ^ η), hl.trans_le (le_max_left _ _), ?_⟩
  intro p _ _ Y hY hR a ha
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hs := primeScale_pos hp0 hY0 η
  rcases hR with ⟨hpy, hy⟩
  rcases le_total Q p with h | h
  · have h8 : 8 ≤ Y := (le_max_left 8 P).trans (h.trans hpy.le)
    have hlog : Real.log 2 / Real.log (p : ℝ) ≤ 1 / 256 := by
      rw [div_le_iff₀ (Real.log_pos hp)]
      have hg := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (hP p ((le_max_right 8 P).trans h))
      rwa [Real.log_rpow hp0] at hg
    exact (medium_assembly a (coprime_unit ha) Y hpy hy h8 hlog (1 / 10000) D (by norm_num) hd hdiv).trans
      ((absorb hY hd' he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le))
  · have hq := Real.rpow_le_rpow hp0.le (show (p : ℝ) ≤ Q by exact_mod_cast h) hη.le
    refine (mang_trivial p Y a).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_scale hp0 hY0 η) (by positivity))
    calc
      20 * (Y : ℝ) = 20 * (p : ℝ) ^ η * (Y * (p : ℝ) ^ (-η)) := by
        rw [Real.rpow_neg hp0.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) (by positivity)

end KmsFkm.Medium

end
