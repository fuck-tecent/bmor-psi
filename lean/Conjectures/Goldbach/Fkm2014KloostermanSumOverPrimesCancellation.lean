import Mathlib
import Conjectures.Goldbach.HeathBrown1982GeneralizedVaughanIdentity
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.BoxBounds

namespace Fkm2014Kl

open Finset KcSqrtLogInterval KcSqrtLogCutoff

/-! ## Section 6: Heath-Brown k = 3 assembly and main theorem -/

private lemma hb_sum_eq_dyadic {p : ℕ} [Fact p.Prime] (a : ℤ) (X' Z E : ℕ)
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
        (Finset.one_le_prod' (fun i _ => (Finset.mem_Icc.mp (hu i)).1))
        (Finset.one_le_prod' (fun i _ => (Finset.mem_Icc.mp (hv i)).1))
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

private lemma dyadic_box_type_II_step
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (hj3 : j ≤ 3) (r : Fin j) (eu ev : Fin j → ℕ)
    (Z X' : ℕ) (hZX' : Z ≤ X') (hX'_lt_p : X' < p)
    (ε C_d Φ T_tgt : ℝ) (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε)
    (Su Sv : Finset (Fin j))
    (hpΦ : (p : ℝ) ^ Φ = (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i)) : ℕ) : ℝ))
    (hII_lo : 2 * (Φ - T_tgt) ≤
      (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
      (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)))
    (hII_hi :
      (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
      (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)) ≤
      Φ - 2 * (Φ - T_tgt) - (1 : ℝ) / 2) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
  let M : ℕ := (∏ i ∈ Su, 2 ^ (eu i)) * (∏ i ∈ Sv, 2 ^ (ev i))
  let N : ℕ := (∏ i ∈ Suᶜ, 2 ^ (eu i)) * (∏ i ∈ Svᶜ, 2 ^ (ev i))
  have hMN : M * N = P := by
    dsimp only [M, N, P]
    have h1 := Finset.prod_mul_prod_compl Su (fun i => 2 ^ (eu i))
    have h2 := Finset.prod_mul_prod_compl Sv (fun i => 2 ^ (ev i))
    calc ((∏ i ∈ Su, 2 ^ eu i) * (∏ i ∈ Sv, 2 ^ ev i)) *
          ((∏ i ∈ Suᶜ, 2 ^ eu i) * (∏ i ∈ Svᶜ, 2 ^ ev i))
        = ((∏ i ∈ Su, 2 ^ eu i) * (∏ i ∈ Suᶜ, 2 ^ eu i)) *
          ((∏ i ∈ Sv, 2 ^ ev i) * (∏ i ∈ Svᶜ, 2 ^ ev i)) := by ring
      _ = (∏ i, 2 ^ eu i) * (∏ i, 2 ^ ev i) := by rw [h1, h2]
  have hM_pos : 1 ≤ M := Nat.mul_pos
    (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  set s : ℝ := (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
    (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ))
  have hpM : (p : ℝ) ^ s = (M : ℝ) := by
    have hs_eq : s = Real.log (M : ℝ) / Real.log (p : ℝ) := by
      show (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
        (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (M : ℝ) / Real.log (p : ℝ)
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
      congr 1
      dsimp only [M]
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (eu i))).ne')
            (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (ev i))).ne')]
      congr 1
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (eu i)).ne')]
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (ev i)).ne')]
    rw [Real.rpow_def_of_pos hp_pos, hs_eq]
    have h1 : Real.log (p : ℝ) * (Real.log (M : ℝ) / Real.log (p : ℝ)) = Real.log (M : ℝ) := by
      field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log (by exact_mod_cast hM_pos)]
  have hpN : (p : ℝ) ^ (Φ - s) = (N : ℝ) := by
    rw [Real.rpow_sub hp_pos, hpΦ, hpM]
    have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have hMN_R : (M : ℝ) * (N : ℝ) = (P : ℝ) := by exact_mod_cast hMN
    field_simp [hMR]; linarith
  have hterm1 : Real.sqrt (M : ℝ) * (N : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [Real.sqrt_eq_rpow, ← hpM, ← hpN, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hterm2 : (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ^ T_tgt := by
    rw [Real.sqrt_eq_rpow, ← hpM, ← hpN, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hII := box_type_II_bound hc hj3 Z X' hZX' hX'_lt_p eu ev r Su Sv hCd1 hε hDiv
  refine le_trans hII ?_
  have hsqL : Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤ 3 + 2 * Real.log (p : ℝ) := by
    have hge1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
    calc Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤ Real.sqrt ((3 + 2 * Real.log (p : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 + 2 * Real.log (p : ℝ) := Real.sqrt_sq (by linarith)
  have h1L : (1 + Real.log (p : ℝ)) ^ 2 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hinner : 4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
        4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
      8192 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
    have ha1 : 4096 * Real.sqrt (M : ℝ) * (N : ℝ) ≤ 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      have h1 := mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 4096)
      have h2 : (1 : ℝ) ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
      calc 4096 * Real.sqrt (M : ℝ) * (N : ℝ) = 4096 * (Real.sqrt (M : ℝ) * (N : ℝ)) := by ring
        _ ≤ 4096 * (p : ℝ) ^ T_tgt := h1
        _ = 4096 * 1 * (p : ℝ) ^ T_tgt := by ring
        _ ≤ 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    have ha2 : 4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
        4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      calc 4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ))
          = 4096 * (((M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4)) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by ring
        _ ≤ 4096 * ((p : ℝ) ^ T_tgt * (3 + 2 * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hterm2 hsqL (by positivity) (by positivity)) (by norm_num)
        _ = 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
    calc _ ≤ 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt +
          4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := add_le_add ha1 ha2
      _ = 8192 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
  have hmul_a := mul_le_mul_of_nonneg_left h1L (show 0 ≤ (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) by positivity)
  have hmul_b := mul_le_mul hmul_a hinner (by positivity) (by positivity)
  calc (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (1 + Real.log (p : ℝ)) ^ 2 *
        (4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
          4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ)))
      ≤ (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) ^ 2 *
        (8192 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt) := hmul_b
    _ = 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by ring

private lemma dyadic_box_type_I_step
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (r r₀ : Fin j) (eu ev : Fin j → ℕ)
    (Z X' : ℕ) (hZX' : Z ≤ X') (hX'_lt_p : X' < p)
    (ε C_d Φ T_tgt : ℝ) (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hpΦ : (p : ℝ) ^ Φ = (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i)) : ℕ) : ℝ))
    (hI_exp : Φ - Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ) + (1 : ℝ) / 2 ≤ T_tgt) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  have hI := box_type_I_bound hc Z X' hZX' hX'_lt_p eu ev r r₀
  refine le_trans hI ?_
  let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
  let D : ℕ := (∏ i : Fin j, 2 ^ (eu i)) *
    (∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, 2 ^ (ev i))
  have hDP : D * 2 ^ (ev r₀) = P := by
    dsimp only [D, P]
    rw [mul_assoc, mul_comm _ (2 ^ (ev r₀)), Finset.mul_prod_erase Finset.univ (fun i => 2 ^ (ev i)) (Finset.mem_univ r₀)]
  have hD_le : (D : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    have hpv : (p : ℝ) ^ (Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ)) = ((2 ^ (ev r₀) : ℕ) : ℝ) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h1 : Real.log (p : ℝ) * (Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) := by
        field_simp [hlogp_pos.ne']
      rw [h1, Real.exp_log (by exact_mod_cast Nat.one_le_pow (ev r₀) 2 (by norm_num))]
    have hpD : (D : ℝ) = (p : ℝ) ^ (Φ - Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ)) := by
      rw [Real.rpow_sub hp_pos, hpΦ, hpv]
      have hne : ((2 ^ (ev r₀) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (ev r₀)).ne'
      have hDP_R : (D : ℝ) * ((2 ^ (ev r₀) : ℕ) : ℝ) = (P : ℝ) := by exact_mod_cast hDP
      field_simp [hne]; linarith
    rw [hpD, Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hI_exp
  have hCd12 : 1 ≤ C_d ^ 12 := one_le_pow₀ hCd1
  have hp12 : 1 ≤ (p : ℝ) ^ (12 * ε) := Real.one_le_rpow hp_ge1 (by positivity)
  have h12 : (1 + 2 * Real.log (p : ℝ)) ^ 2 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h34 : (3 + 2 * Real.log (p : ℝ)) ^ 3 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 := by
    have hge1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
    calc (3 + 2 * Real.log (p : ℝ)) ^ 3 = (3 + 2 * Real.log (p : ℝ)) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 3 * (3 + 2 * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
      _ = (3 + 2 * Real.log (p : ℝ)) ^ 4 := by ring
  have hstep1 : (1 + 2 * Real.log (p : ℝ)) ^ 2 * (3 + 2 * Real.log (p : ℝ)) * ((D : ℝ) * Real.sqrt (p : ℝ)) ≤
      (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt := by
    have h1 := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ 3 + 2 * Real.log (p : ℝ))
    have h2 := mul_le_mul h1 hD_le (by positivity) (by positivity)
    calc _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := h2
      _ = (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt := by ring
  have hstep2 : (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
    have ha : (1 : ℝ) ≤ 8192 * C_d ^ 12 := by linarith
    have hb := mul_le_mul ha h34 (by positivity) (by positivity)
    have hc := mul_le_mul hb hp12 zero_le_one (by positivity)
    have hd := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p : ℝ) ^ T_tgt)
    linarith
  calc (D : ℝ) * (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))
      = (1 + 2 * Real.log (p : ℝ)) ^ 2 * (3 + 2 * Real.log (p : ℝ)) * ((D : ℝ) * Real.sqrt (p : ℝ)) := by ring
    _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt := hstep1
    _ ≤ 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := hstep2

private lemma dyadic_box_type_I2_step
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (r s₁ s₂ : Fin j) (hs12 : s₁ ≠ s₂) (hsr2 : r ≠ s₂) (eu ev : Fin j → ℕ)
    (Z X' Tsub : ℕ) (hZX' : Z ≤ X') (hX'_lt_p : X' < p)
    (hTsub_pos : 1 ≤ Tsub)
    (hTsub_le : (Tsub : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10))
    (hTsub_ge : (p : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (Tsub : ℝ))
    (ε C_d θ Φ T_tgt : ℝ) (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε)
    (hpθ : (p : ℝ) ^ θ = (X' : ℝ))
    (hpΦ : (p : ℝ) ^ Φ = (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i)) : ℕ) : ℝ))
    (he1 : Φ - (1 : ℝ) / 2 ≤ T_tgt)
    (he2 : Φ - Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ) -
      Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ) + (1 : ℝ) / 10 + (1 : ℝ) / 2 ≤ T_tgt)
    (he3 : θ - (1 : ℝ) / 10 ≤ T_tgt)
    (he4 : θ - Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ) ≤ T_tgt)
    (he5 : Φ - Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ) ≤ T_tgt) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  have hCd_pos : 0 < C_d := by linarith
  have hI2 := box_type_I2_bound hc Z X' Tsub hZX' hX'_lt_p hTsub_pos eu ev r s₁ s₂ hs12 hsr2 hCd_pos hε hDiv
  refine le_trans hI2 ?_
  let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
  let D : ℕ := (∏ i : Fin j, 2 ^ (eu i)) *
    (∏ i ∈ ((Finset.univ : Finset (Fin j)).erase s₁).erase s₂, 2 ^ (ev i))
  let N₁ : ℕ := 2 ^ (ev s₁)
  let N₂ : ℕ := 2 ^ (ev s₂)
  have hDN12 : D * N₁ * N₂ = P := by
    dsimp only [D, N₁, N₂, P]
    have hmem2 : s₂ ∈ (Finset.univ : Finset (Fin j)).erase s₁ :=
      Finset.mem_erase.mpr ⟨hs12.symm, Finset.mem_univ _⟩
    have h1 : ∏ i : Fin j, 2 ^ (ev i) =
        2 ^ (ev s₁) * (2 ^ (ev s₂) * ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase s₁).erase s₂, 2 ^ (ev i)) := by
      rw [Finset.mul_prod_erase ((Finset.univ : Finset (Fin j)).erase s₁) (fun i => 2 ^ (ev i)) hmem2,
          Finset.mul_prod_erase Finset.univ (fun i => 2 ^ (ev i)) (Finset.mem_univ s₁)]
    rw [h1]; ring
  set v1 : ℝ := Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ)
  set v2 : ℝ := Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ)
  have hpN1 : (p : ℝ) ^ v1 = (N₁ : ℝ) := by
    rw [Real.rpow_def_of_pos hp_pos]
    have h1 : Real.log (p : ℝ) * v1 = Real.log (N₁ : ℝ) := by
      show Real.log (p : ℝ) * (Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (N₁ : ℝ)
      dsimp only [N₁]; field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log (by exact_mod_cast Nat.one_le_pow (ev s₁) 2 (by norm_num))]
  have hpN2 : (p : ℝ) ^ v2 = (N₂ : ℝ) := by
    rw [Real.rpow_def_of_pos hp_pos]
    have h1 : Real.log (p : ℝ) * v2 = Real.log (N₂ : ℝ) := by
      show Real.log (p : ℝ) * (Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (N₂ : ℝ)
      dsimp only [N₂]; field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log (by exact_mod_cast Nat.one_le_pow (ev s₂) 2 (by norm_num))]
  have hpD : (D : ℝ) = (p : ℝ) ^ (Φ - v1 - v2) := by
    rw [Real.rpow_sub hp_pos, Real.rpow_sub hp_pos, hpΦ, hpN1, hpN2]
    have hN1_ne : (N₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (ev s₁)).ne'
    have hN2_ne : (N₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (ev s₂)).ne'
    have hDN_R : (D : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) = (P : ℝ) := by exact_mod_cast hDN12
    field_simp [hN1_ne, hN2_ne]; linarith
  have hb1 : ((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [hDN12, ← hpΦ, Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 he1
  have hb2 : (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    have h1 : (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) ≤
        (p : ℝ) ^ (Φ - v1 - v2) * (p : ℝ) ^ ((1 : ℝ) / 10) * (p : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hpD, Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTsub_le (by positivity)) (by positivity)
    refine le_trans h1 ?_
    rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 he2
  have hb3 : (X' : ℝ) / (Tsub : ℝ) ≤ 2 * (p : ℝ) ^ T_tgt := by
    have h1 : (X' : ℝ) / (Tsub : ℝ) ≤ (p : ℝ) ^ θ / ((p : ℝ) ^ ((1 : ℝ) / 10) / 2) := by
      rw [hpθ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hTsub_ge
    refine le_trans h1 ?_
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.rpow_sub hp_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp_ge1 he3) (by norm_num)
  have hb4 : (X' : ℝ) / (N₁ : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [← hpθ, ← hpN1, ← Real.rpow_sub hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 he4
  have hb5 : (D : ℝ) * (N₁ : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [hpD, ← hpN1, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hL_ge1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
  have h1L : 1 + Real.log (p : ℝ) ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
  have h12L : (1 + 2 * Real.log (p : ℝ)) ^ 2 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hCd_le : C_d ≤ C_d ^ 12 := le_self_pow₀ hCd1 (by norm_num)
  have hp_le : (p : ℝ) ^ (2 * ε) ≤ (p : ℝ) ^ (12 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hCd12 : 1 ≤ C_d ^ 12 := one_le_pow₀ hCd1
  have hp12 : 1 ≤ (p : ℝ) ^ (12 * ε) := Real.one_le_rpow hp_ge1 (by positivity)
  have hbracket : 4 * C_d * (p : ℝ) ^ (2 * ε) *
        ((((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
          (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
      2 * ((X' : ℝ) / (Tsub : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ)) ≤
      20 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
    have hp1 : 4 * C_d * (p : ℝ) ^ (2 * ε) *
          ((((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
            (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) ≤
        8 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      have hsum2 : (((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
            (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) ≤
          2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
        have ha1 : ((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ) ≤ (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
          calc _ ≤ 1 * (p : ℝ) ^ T_tgt := by rw [one_mul]; exact hb1
            _ ≤ (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt :=
                mul_le_mul_of_nonneg_right hL_ge1 (by positivity)
        have ha2 : (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) ≤
            (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
          calc _ ≤ (p : ℝ) ^ T_tgt * (3 + 2 * Real.log (p : ℝ)) :=
                mul_le_mul hb2 h1L (by positivity) (by positivity)
            _ = (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
        calc _ ≤ (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt +
              (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := add_le_add ha1 ha2
          _ = 2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
      have hfac : 4 * C_d * (p : ℝ) ^ (2 * ε) ≤ 4 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCd_le (by norm_num)) hp_le (by positivity) (by positivity)
      calc 4 * C_d * (p : ℝ) ^ (2 * ε) * _
          ≤ (4 * C_d ^ 12 * (p : ℝ) ^ (12 * ε)) * (2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt) :=
            mul_le_mul hfac hsum2 (by positivity) (by positivity)
        _ = 8 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
    have hp2 : 2 * ((X' : ℝ) / (Tsub : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ)) ≤
        10 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      have hsum3 : 2 * ((X' : ℝ) / (Tsub : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ)) ≤
          10 * (p : ℝ) ^ T_tgt := by linarith [hb3, hb4, hb5]
      have hfac : (1 : ℝ) ≤ C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) := by
        have ha := mul_le_mul hCd12 hp12 zero_le_one (by positivity)
        have hb := mul_le_mul ha hL_ge1 zero_le_one (by positivity)
        linarith
      have h1 := mul_le_mul_of_nonneg_left hfac (show 0 ≤ 10 * (p : ℝ) ^ T_tgt by positivity)
      linarith
    calc _ ≤ 8 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt +
          10 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := add_le_add hp1 hp2
      _ ≤ 20 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
          have hnn : 0 ≤ C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by positivity
          linarith
  have h34 : (3 + 2 * Real.log (p : ℝ)) ^ 3 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 := by
    calc (3 + 2 * Real.log (p : ℝ)) ^ 3 = (3 + 2 * Real.log (p : ℝ)) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 3 * (3 + 2 * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
      _ = (3 + 2 * Real.log (p : ℝ)) ^ 4 := by ring
  have hstep1 := mul_le_mul h12L hbracket (by positivity) (by positivity)
  have hstep2 : 20 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
    have ha : (20 : ℝ) * C_d ^ 12 ≤ 8192 * C_d ^ 12 := by linarith
    have hb := mul_le_mul ha h34 (by positivity) (by positivity)
    have hc := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (p : ℝ) ^ (12 * ε))
    exact mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p : ℝ) ^ T_tgt)
  calc (1 + 2 * Real.log (p : ℝ)) ^ 2 * _
      ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 *
          (20 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt) := hstep1
    _ = 20 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by ring
    _ ≤ 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := hstep2

private lemma dyadic_box_bound
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (hj3 : j ≤ 3) (r : Fin j) (eu ev : Fin j → ℕ)
    (Z X' Tsub : ℕ) (hZX' : Z ≤ X') (hX'_lt_p : X' < p) (hX'_pos : (0 : ℝ) < (X' : ℝ))
    (hZ_le_2 : (Z : ℝ) ≤ 2 * (X' : ℝ) ^ ((1 : ℝ) / 3))
    (hTsub_pos : 1 ≤ Tsub)
    (hTsub_le : (Tsub : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10))
    (hTsub_ge : (p : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (Tsub : ℝ))
    (η δ₀ γ ε C_d θ T_tgt : ℝ)
    (hη0 : 0 < η) (hηhi : η < (1 : ℝ) / 24)
    (hδ₀ : δ₀ = (1 : ℝ) / 24 - η) (hγ : γ = δ₀ / 20)
    (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε)
    (hθ_def : θ = Real.log (X' : ℝ) / Real.log (p : ℝ))
    (hθ_lo : 1 - 6 * η ≤ θ) (hθ_hi : θ ≤ 1)
    (hT_tgt : T_tgt = (11 / 12 : ℝ) * θ + (1 / 12 : ℝ) - η / 2 - γ)
    (hlog2_div : Real.log 2 / Real.log (p : ℝ) ≤ γ) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  have hCd_pos : 0 < C_d := by linarith
  have hpθ : (p : ℝ) ^ θ = (X' : ℝ) := by
    rw [Real.rpow_def_of_pos hp_pos, hθ_def]
    have h1 : Real.log (p : ℝ) * (Real.log (X' : ℝ) / Real.log (p : ℝ)) = Real.log (X' : ℝ) := by
      field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log hX'_pos]
  -- If any dyad Z (eu i) or dyad X' (ev i) is empty, the box sum is 0
  by_cases hemp : (∃ i : Fin j, dyad Z (eu i) = ∅) ∨ (∃ i : Fin j, dyad X' (ev i) = ∅)
  · have hzero : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
        ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
          (if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0) = 0 := by
      rcases hemp with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
      · have hpi : Fintype.piFinset (fun i : Fin j => dyad Z (eu i)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu; rw [Fintype.mem_piFinset] at hu; have := hu i₀; rw [hi₀] at this; exact Finset.notMem_empty _ this
        rw [hpi, Finset.sum_empty]
      · refine Finset.sum_eq_zero (fun _ _ => ?_)
        have hpi : Fintype.piFinset (fun i : Fin j => dyad X' (ev i)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv; rw [Fintype.mem_piFinset] at hv; have := hv i₀; rw [hi₀] at this; exact Finset.notMem_empty _ this
        rw [hpi, Finset.sum_empty]
    rw [hzero, norm_zero]; positivity
  · push Not at hemp
    have heu_le_Z : ∀ i : Fin j, 2 ^ (eu i) ≤ Z := by
      intro i
      obtain ⟨x, hx⟩ := hemp.1 i
      have hb := dyad_mem_bounds hx; omega
    let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
    have hP_pos : 1 ≤ P := Nat.mul_pos
      (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
      (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    by_cases hPX' : X' < P
    · have hzero : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
          ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
            (if (∏ i, u i) * (∏ i, v i) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
            else 0) = 0 := by
        refine Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun v hv => ?_))
        rw [Fintype.mem_piFinset] at hu hv
        have h1 : ∏ i, 2 ^ (eu i) ≤ ∏ i, u i := Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hu i)).1)
        have h2 : ∏ i, 2 ^ (ev i) ≤ ∏ i, v i := Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hv i)).1)
        have hge : P ≤ (∏ i, u i) * (∏ i, v i) := Nat.mul_le_mul h1 h2
        rw [if_neg (by omega)]
      rw [hzero, norm_zero]; positivity
    by_cases hP_small : (P : ℝ) ≤ (p : ℝ) ^ T_tgt
    · refine le_trans (norm_sum_le _ _) ?_
      have htriv_box : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
            ‖∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
              if (∏ i, u i) * (∏ i, v i) ≤ X' then
                (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                  normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              else 0‖ ≤
          2 * Real.log (p : ℝ) * (P : ℝ) := by
        have hper : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
            ‖∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
              if (∏ i, u i) * (∏ i, v i) ≤ X' then
                (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                  normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              else 0‖ ≤
            ((∏ i : Fin j, 2 ^ (ev i) : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) := by
          intro u _
          refine le_trans (norm_sum_le _ _) ?_
          have hper_v : ∀ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
              ‖if (∏ i, u i) * (∏ i, v i) ≤ X' then
                (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                  normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              else 0‖ ≤ 2 * Real.log (p : ℝ) := by
            intro v hv
            split_ifs
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have hmu : |∏ i : Fin j, (ArithmeticFunction.moebius (u i) : ℝ)| ≤ 1 :=
                abs_prod_moebius_le_one Finset.univ u
              rw [Fintype.mem_piFinset] at hv
              have hvb := dyad_mem_bounds (hv r)
              have h1 : (1 : ℝ) ≤ (v r : ℝ) := by
                have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ v r by omega)
              have hlog : |Real.log (v r : ℝ)| ≤ Real.log (p : ℝ) := by
                rw [abs_of_nonneg (Real.log_nonneg h1)]
                exact Real.log_le_log (by linarith) (by exact_mod_cast (show v r ≤ p by omega))
              have hkl := norm_normKl_le p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              calc |∏ i, (ArithmeticFunction.moebius (u i) : ℝ)| * |Real.log (v r : ℝ)| *
                    ‖normKl p _‖
                  ≤ 1 * Real.log (p : ℝ) * 2 :=
                    mul_le_mul (mul_le_mul hmu hlog (abs_nonneg _) zero_le_one) hkl (norm_nonneg _) (by positivity)
                _ = 2 * Real.log (p : ℝ) := by ring
            · rw [norm_zero]; positivity
          refine le_trans (Finset.sum_le_sum hper_v) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcv : ((Fintype.piFinset (fun i : Fin j => dyad X' (ev i))).card : ℝ) ≤
              ((∏ i : Fin j, 2 ^ (ev i) : ℕ) : ℝ) := by
            rw [Fintype.card_piFinset]; exact_mod_cast Finset.prod_le_prod' (fun i _ => dyad_card_le X' (ev i))
          exact mul_le_mul_of_nonneg_right hcv (by positivity)
        refine le_trans (Finset.sum_le_sum hper) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcu : ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) ≤
            ((∏ i : Fin j, 2 ^ (eu i) : ℕ) : ℝ) := by
          rw [Fintype.card_piFinset]; exact_mod_cast Finset.prod_le_prod' (fun i _ => dyad_card_le Z (eu i))
        have hmul := mul_le_mul_of_nonneg_right hcu (show 0 ≤ ((∏ i : Fin j, 2 ^ (ev i) : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) by positivity)
        refine le_trans hmul ?_
        dsimp only [P]; push_cast; ring_nf; rfl
      refine le_trans htriv_box ?_
      have h1 : 2 * Real.log (p : ℝ) ≤ 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) := by
        have hCd12 : 1 ≤ C_d ^ 12 := one_le_pow₀ hCd1
        have hp12 : 1 ≤ (p : ℝ) ^ (12 * ε) := Real.one_le_rpow hp_ge1 (by positivity)
        have hL1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
        have hL4 : 2 * Real.log (p : ℝ) ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 := by
          have h2 : 3 + 2 * Real.log (p : ℝ) ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 :=
            le_self_pow₀ hL1 (by norm_num)
          linarith
        have ha1 : (1 : ℝ) ≤ 8192 * C_d ^ 12 := by linarith
        have hb1 := mul_le_mul ha1 hL4 (by positivity) (by positivity)
        have hc1 := mul_le_mul hb1 hp12 zero_le_one (by positivity)
        linarith
      exact mul_le_mul h1 hP_small (Nat.cast_nonneg P) (by positivity)
    -- Main case: p^{T_tgt} < P ≤ X'
    push Not at hPX' hP_small
    set Φ : ℝ := Real.log (P : ℝ) / Real.log (p : ℝ)
    have hΦ_gt : T_tgt < Φ := by
      rw [lt_div_iff₀ hlogp_pos]
      have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (p : ℝ) ^ T_tgt) hP_small
      rwa [Real.log_rpow hp_pos] at h1
    have hΦ_le : Φ ≤ θ := by
      rw [hθ_def]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hP_pos) (by exact_mod_cast hPX')) hlogp_pos.le
    have hpΦ : (p : ℝ) ^ Φ = (P : ℝ) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h1 : Real.log (p : ℝ) * Φ = Real.log (P : ℝ) := by
        show Real.log (p : ℝ) * (Real.log (P : ℝ) / Real.log (p : ℝ)) = Real.log (P : ℝ)
        field_simp [hlogp_pos.ne']
      rw [h1, Real.exp_log (by exact_mod_cast hP_pos)]
    set Δ : ℝ := Φ - T_tgt with hΔ_def
    have hΔ_pos : 0 < Δ := sub_pos.mpr hΦ_gt
    have hΔ_le : Δ ≤ θ - T_tgt := sub_le_sub_right hΦ_le T_tgt
    set L : ℝ := 2 * Δ with hL_def
    set R : ℝ := Φ - 2 * Δ - (1 : ℝ) / 2 with hR_def
    let u_exp : Fin j → ℝ := fun i => Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)
    let v_exp : Fin j → ℝ := fun i => Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)
    have hsum_exp : (∑ i, u_exp i) + (∑ i, v_exp i) = Φ := by
      show (∑ i, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
        (∑ i, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (P : ℝ) / Real.log (p : ℝ)
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
      congr 1
      dsimp only [P]
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (eu i))).ne')
            (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (ev i))).ne')]
      congr 1
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (eu i)).ne')]
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (ev i)).ne')]
    have hu_nn : ∀ i, 0 ≤ u_exp i := fun i =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (eu i) 2 (by norm_num))) hlogp_pos.le
    have hv_nn : ∀ i, 0 ≤ v_exp i := fun i =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (ev i) 2 (by norm_num))) hlogp_pos.le
    have hu_le : ∀ i, u_exp i ≤ R - L := by
      intro i
      have h1 : ((2 ^ (eu i) : ℕ) : ℝ) ≤ 2 * (X' : ℝ) ^ ((1 : ℝ) / 3) :=
        le_trans (by exact_mod_cast heu_le_Z i) hZ_le_2
      have h2 : Real.log ((2 ^ (eu i) : ℕ) : ℝ) ≤ Real.log 2 + ((1 : ℝ) / 3) * Real.log (X' : ℝ) := by
        have hl := Real.log_le_log (by exact_mod_cast Nat.one_le_pow (eu i) 2 (by norm_num)) h1
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX'_pos] at hl
        exact hl
      have h3 : u_exp i ≤ θ / 3 + γ := by
        have hdiv := div_le_div_of_nonneg_right h2 hlogp_pos.le
        rw [add_div, mul_div_assoc, ← hθ_def] at hdiv
        linarith
      have h4 : θ / 3 + γ ≤ R - L := by linarith
      exact le_trans h3 h4
    have hLR : L ≤ R - L := by linarith
    have hΦ_ge : L ≤ (∑ i, u_exp i) + (∑ i, v_exp i) := by rw [hsum_exp]; linarith
    have h3R : (∑ i, u_exp i) + (∑ i, v_exp i) < 3 * R := by rw [hsum_exp]; linarith
    have hcomb := hb_combinatorics hj3 u_exp v_exp L R (by linarith) hLR
      hu_nn hv_nn hu_le hΦ_ge h3R
    rcases hcomb with ⟨Su, Sv, hII_lo, hII_hi⟩ | ⟨r₀, hI_lt⟩ | ⟨r₁, r₂, hr12, hvr1, hvr2, hI2_lt⟩
    · exact dyadic_box_type_II_step hc hj3 r eu ev Z X' hZX' hX'_lt_p ε C_d Φ T_tgt hε hCd1 hDiv
        Su Sv hpΦ hII_lo hII_hi
    · exact dyadic_box_type_I_step hc r r₀ eu ev Z X' hZX' hX'_lt_p ε C_d Φ T_tgt hε hCd1
        hpΦ (by rw [hsum_exp] at hI_lt; linarith)
    · obtain ⟨s₁, s₂, hs12, hsr2, hvs1, hvs2, hI2'⟩ :
          ∃ s₁ s₂ : Fin j, s₁ ≠ s₂ ∧ r ≠ s₂ ∧ R < v_exp s₁ ∧ R < v_exp s₂ ∧ Φ - v_exp s₁ - v_exp s₂ < L := by
        rw [hsum_exp] at hI2_lt
        by_cases hrr2 : r = r₂
        · exact ⟨r₂, r₁, hr12.symm, by rw [hrr2]; exact hr12.symm, hvr2, hvr1, by linarith⟩
        · exact ⟨r₁, r₂, hr12, hrr2, hvr1, hvr2, hI2_lt⟩
      have hR_gt : (1 : ℝ) / 5 < R := by linarith
      exact dyadic_box_type_I2_step hc r s₁ s₂ hs12 hsr2 eu ev Z X' Tsub hZX' hX'_lt_p hTsub_pos
        hTsub_le hTsub_ge ε C_d θ Φ T_tgt hε hCd1 hDiv hpθ hpΦ
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

private lemma polylog_absorb
    (p X X' : ℕ) (hp : Nat.Prime p) (hX1 : 1 ≤ X) (hX'X : X' ≤ X) (hX'_pos : (0 : ℝ) < (X' : ℝ))
    (η δ₀ γ ε α_log C_d θ T_tgt : ℝ)
    (hη0 : 0 < η) (hηhi : η < (1 : ℝ) / 24)
    (hδ₀ : δ₀ = (1 : ℝ) / 24 - η) (hγ : γ = δ₀ / 20) (hε : ε = γ / 100)
    (hα_log : α_log = (γ - 12 * ε) / 20)
    (hCd1 : 1 ≤ C_d) (hθ_lo : 1 - 6 * η ≤ θ)
    (hT_tgt : T_tgt = (11 / 12 : ℝ) * θ + (1 / 12 : ℝ) - η / 2 - γ)
    (hpθ : (p : ℝ) ^ θ = (X' : ℝ))
    (hK_le : 27 * 8192 * C_d ^ 12 * (5 / α_log) ^ 10 ≤ (p : ℝ) ^ ((γ - 12 * ε) / 2)) :
    (27 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε) ≤ (p : ℝ) ^ γ) ∧
    (2 * Real.log (p : ℝ) ≤ (p : ℝ) ^ γ * (p : ℝ) ^ T_tgt) ∧
    ((p : ℝ) ^ γ * (p : ℝ) ^ T_tgt ≤
      (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2)))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hα_pos : 0 < α_log := by linarith
  have hα_le1 : α_log ≤ 1 := by linarith
  have habsorb1 : 27 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε) ≤
      (p : ℝ) ^ γ := by
    have hlog_pow : 3 + 2 * Real.log (p : ℝ) ≤ (5 / α_log) * (p : ℝ) ^ α_log := by
      have h1 := log_le_inv_mul_rpow hα_pos hp_ge1
      have hpα : 1 ≤ (p : ℝ) ^ α_log := Real.one_le_rpow hp_ge1 hα_pos.le
      have h3 : (3 : ℝ) ≤ (3 / α_log) * (p : ℝ) ^ α_log := by
        have h3a : (3 : ℝ) ≤ 3 / α_log := by rw [le_div_iff₀ hα_pos]; linarith
        calc (3 : ℝ) = 3 * 1 := (mul_one 3).symm
          _ ≤ (3 / α_log) * (p : ℝ) ^ α_log := mul_le_mul h3a hpα zero_le_one (by positivity)
      have h2 : 2 * Real.log (p : ℝ) ≤ (2 / α_log) * (p : ℝ) ^ α_log := by
        calc 2 * Real.log (p : ℝ) ≤ 2 * ((1 / α_log) * (p : ℝ) ^ α_log) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (2 / α_log) * (p : ℝ) ^ α_log := by ring
      calc 3 + 2 * Real.log (p : ℝ) ≤ (3 / α_log) * (p : ℝ) ^ α_log + (2 / α_log) * (p : ℝ) ^ α_log :=
            (add_le_add h3 h2)
        _ = (5 / α_log) * (p : ℝ) ^ α_log := by ring
    have hpow10 : (3 + 2 * Real.log (p : ℝ)) ^ 10 ≤ (5 / α_log) ^ 10 * (p : ℝ) ^ ((γ - 12 * ε) / 2) := by
      calc (3 + 2 * Real.log (p : ℝ)) ^ 10
          ≤ ((5 / α_log) * (p : ℝ) ^ α_log) ^ 10 := pow_le_pow_left₀ (by positivity) hlog_pow 10
        _ = (5 / α_log) ^ 10 * ((p : ℝ) ^ α_log) ^ 10 := mul_pow _ _ 10
        _ = (5 / α_log) ^ 10 * (p : ℝ) ^ ((γ - 12 * ε) / 2) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ α_log), ← Real.rpow_mul hp_pos.le]
            congr 2; linarith
    have hexp_eq : (p : ℝ) ^ ((γ - 12 * ε) / 2) * (p : ℝ) ^ ((γ - 12 * ε) / 2) * (p : ℝ) ^ (12 * ε) =
        (p : ℝ) ^ γ := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
    have hstep1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow10 (show 0 ≤ 27 * 8192 * C_d ^ 12 by positivity))
      (show 0 ≤ (p : ℝ) ^ (12 * ε) by positivity)
    have hstep2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_le (show 0 ≤ (p : ℝ) ^ ((γ - 12 * ε) / 2) by positivity))
      (show 0 ≤ (p : ℝ) ^ (12 * ε) by positivity)
    calc 27 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε)
        ≤ 27 * 8192 * C_d ^ 12 * ((5 / α_log) ^ 10 * (p : ℝ) ^ ((γ - 12 * ε) / 2)) * (p : ℝ) ^ (12 * ε) := hstep1
      _ = (27 * 8192 * C_d ^ 12 * (5 / α_log) ^ 10) * (p : ℝ) ^ ((γ - 12 * ε) / 2) * (p : ℝ) ^ (12 * ε) := by ring
      _ ≤ (p : ℝ) ^ ((γ - 12 * ε) / 2) * (p : ℝ) ^ ((γ - 12 * ε) / 2) * (p : ℝ) ^ (12 * ε) := hstep2
      _ = (p : ℝ) ^ γ := hexp_eq
  have habsorb2 : 2 * Real.log (p : ℝ) ≤ (p : ℝ) ^ γ * (p : ℝ) ^ T_tgt := by
    have h1 : 2 * Real.log (p : ℝ) ≤ (3 + 2 * Real.log (p : ℝ)) ^ 10 := by
      have hge1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
      exact le_trans (by linarith) (le_self_pow₀ hge1 (by norm_num))
    have hCd12 : 1 ≤ C_d ^ 12 := one_le_pow₀ hCd1
    have hp12 : 1 ≤ (p : ℝ) ^ (12 * ε) := Real.one_le_rpow hp_ge1 (by linarith)
    have hpT : 1 ≤ (p : ℝ) ^ T_tgt := Real.one_le_rpow hp_ge1 (by linarith)
    have hle_pγ : 2 * Real.log (p : ℝ) ≤ (p : ℝ) ^ γ := by
      refine le_trans ?_ habsorb1
      have ha : (1 : ℝ) ≤ 27 * 8192 * C_d ^ 12 := by linarith
      have hb := mul_le_mul ha h1 (by positivity) (by positivity)
      have hc := mul_le_mul hb hp12 zero_le_one (by positivity)
      linarith
    calc 2 * Real.log (p : ℝ) = 2 * Real.log (p : ℝ) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ γ * (p : ℝ) ^ T_tgt := mul_le_mul hle_pγ hpT zero_le_one (by positivity)
  have hpγT : (p : ℝ) ^ γ * (p : ℝ) ^ T_tgt ≤
      (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) := by
    have h1 : (p : ℝ) ^ γ * (p : ℝ) ^ T_tgt =
        ((X' : ℝ) ^ ((11 : ℝ) / 12) * (p : ℝ) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) := by
      rw [← hpθ, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos,
          ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      congr 1; linarith
    have h2 : (X' : ℝ) ^ ((11 : ℝ) / 12) ≤ (X : ℝ) ^ ((11 : ℝ) / 12) :=
      Real.rpow_le_rpow hX'_pos.le (by exact_mod_cast hX'X) (by norm_num)
    have h3 : (X : ℝ) ^ ((11 : ℝ) / 12) * (p : ℝ) ^ ((1 : ℝ) / 12) =
        (X : ℝ) * ((p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) := by
      have hXeq : (X : ℝ) = (X : ℝ) ^ ((11 : ℝ) / 12) * (X : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hne : (X : ℝ) ^ ((1 : ℝ) / 12) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      calc (X : ℝ) ^ ((11 : ℝ) / 12) * (p : ℝ) ^ ((1 : ℝ) / 12)
          = ((X : ℝ) ^ ((11 : ℝ) / 12) * (X : ℝ) ^ ((1 : ℝ) / 12)) *
              ((p : ℝ) ^ ((1 : ℝ) / 12) / (X : ℝ) ^ ((1 : ℝ) / 12)) := by field_simp [hne]
        _ = (X : ℝ) * ((p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) := by
              rw [← hXeq, Real.div_rpow hp_pos.le hX_pos.le]
    have h4 : ((p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) ≤ (1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [h1]
    have hs1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (show 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 12) by positivity))
      (show 0 ≤ (p : ℝ) ^ (-(η / 2)) by positivity)
    have hs2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 hX_pos.le)
      (show 0 ≤ (p : ℝ) ^ (-(η / 2)) by positivity)
    calc ((X' : ℝ) ^ ((11 : ℝ) / 12) * (p : ℝ) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2)))
        ≤ ((X : ℝ) ^ ((11 : ℝ) / 12) * (p : ℝ) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) := hs1
      _ = (X : ℝ) * ((p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) * ((p : ℝ) ^ (-(η / 2))) := by rw [h3]
      _ ≤ (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) := hs2
  exact ⟨habsorb1, habsorb2, hpγT⟩

private lemma main_theorem_core (η : ℝ) (hη0 : 0 < η) (hηhi : η < (1 : ℝ) / 24) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p X : ℕ) (a : ℤ),
        Nat.Prime p → 3 ≤ p → Nat.Coprime a.natAbs p →
        1 ≤ X → X ≤ p →
        ‖∑ n ∈ Finset.Icc 1 X,
            ((ArithmeticFunction.vonMangoldt n / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
              (∑ x ∈ Finset.Icc 1 (p - 1),
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) /
                  (p : ℂ)))‖ ≤
          C * (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) *
            ((p : ℝ) ^ (-(η / 2))) := by
  let δ₀ : ℝ := (1 : ℝ) / 24 - η
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
  let γ : ℝ := δ₀ / 20
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hγ_hi : γ < (1 : ℝ) / 480 := by dsimp only [γ, δ₀]; linarith
  let ε : ℝ := γ / 100
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C_d0, hCd0, hDiv0⟩ := Conjectures.Goldbach.DivisorCountSubpower ε hε
  let C_d : ℝ := max 1 C_d0
  have hCd1 : 1 ≤ C_d := le_max_left 1 C_d0
  have hCd_pos : 0 < C_d := by linarith
  have hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε := fun m hm =>
    le_trans (hDiv0 m hm) (mul_le_mul_of_nonneg_right (le_max_right 1 C_d0) (by positivity))
  -- Choose P₀ large enough to absorb all log factors and small constants
  have hα_rem : 0 < γ - 12 * ε := by dsimp only [ε]; linarith
  let α_log : ℝ := (γ - 12 * ε) / 20
  have hα_log : 0 < α_log := by dsimp only [α_log]; linarith
  let K_big : ℝ := 27 * 8192 * C_d ^ 12 * (5 / α_log) ^ 10 + 10
  obtain ⟨P₁, hP₁⟩ := exists_nat_rpow_ge K_big ((γ - 12 * ε) / 2) (by linarith)
  obtain ⟨P₂, hP₂⟩ := exists_nat_rpow_ge (2 : ℝ) (6 * η) (by linarith)
  obtain ⟨P₃, hP₃⟩ := exists_nat_rpow_ge (2 : ℝ) γ hγ
  obtain ⟨P₄, hP₄⟩ := exists_nat_rpow_ge (2 : ℝ) ((1 : ℝ) / 10) (by norm_num)
  obtain ⟨P₅, hP₅⟩ := exists_nat_rpow_ge (8 : ℝ) ((3 : ℝ) / 4) (by norm_num)
  let P₀ : ℕ := max 100 (max P₁ (max P₂ (max P₃ (max P₄ P₅))))
  let C_final : ℝ := max 20 (20 * (P₀ : ℝ) ^ (η / 2))
  refine ⟨C_final, by positivity, ?_⟩
  intro p X a hp hp3 ha_cop hX1 hXp
  letI : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have htriv : ‖∑ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        (∑ x ∈ Finset.Icc 1 (p - 1),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) /
            (p : ℂ)))‖ ≤ 20 * (X : ℝ) := by
    have hrew : ∑ n ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          (∑ x ∈ Finset.Icc 1 (p - 1),
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) /
              (p : ℂ))) =
        ∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          normKl p ((a : ZMod p) * (n : ZMod p)) :=
      Finset.sum_congr rfl (fun n _ => target_term_eq_normKl p a n)
    rw [hrew]
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : ∑ n ∈ Finset.Icc 1 X,
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * normKl p ((a : ZMod p) * (n : ZMod p))‖ ≤
        ∑ n ∈ Finset.Icc 1 X, 2 * ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_normKl_le p _) ArithmeticFunction.vonMangoldt_nonneg
    refine le_trans hstep ?_
    rw [← Finset.mul_sum]
    have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hpsi
    have hsub : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ≤
        ∑ n ∈ Finset.Icc 0 X, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hn).2⟩)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hlog4 : Real.log 4 + 4 ≤ 10 := by
      have h4 : Real.log 4 ≤ 4 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      linarith
    have hpsi10 : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ≤ 10 * (X : ℝ) := by
      have := le_trans hsub hpsi
      have hmul := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg X)
      linarith
    linarith
  have hone_le_fac : (1 : ℝ) ≤ (1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    have : 0 ≤ (p : ℝ) / (X : ℝ) := by positivity
    linarith
  -- Case 1: X ≤ p^{1 - 6η} (trivial Weil bound wins!)
  by_cases hXsmall : (X : ℝ) ≤ (p : ℝ) ^ (1 - 6 * η)
  · have hfac : 1 ≤ ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) := by
      have hdiv : (p : ℝ) ^ (6 * η) ≤ (p : ℝ) / (X : ℝ) := by
        rw [le_div_iff₀ hX_pos]
        calc (p : ℝ) ^ (6 * η) * (X : ℝ) ≤ (p : ℝ) ^ (6 * η) * (p : ℝ) ^ (1 - 6 * η) :=
              mul_le_mul_of_nonneg_left hXsmall (by positivity)
          _ = (p : ℝ) ^ (6 * η + (1 - 6 * η)) := (Real.rpow_add hp_pos _ _).symm
          _ = (p : ℝ) := by norm_num
      have h12 : (p : ℝ) ^ (η / 2) ≤ (1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) := by
        calc (p : ℝ) ^ (η / 2) = ((p : ℝ) ^ (6 * η)) ^ ((1 : ℝ) / 12) := by
              rw [← Real.rpow_mul hp_pos.le]; congr 1; ring
          _ ≤ (1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      calc (1 : ℝ) = (p : ℝ) ^ (η / 2) * (p : ℝ) ^ (-(η / 2)) := by
            rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) :=
            mul_le_mul_of_nonneg_right h12 (by positivity)
    have hC20 : 20 ≤ C_final := le_max_left _ _
    calc _ ≤ 20 * (X : ℝ) := htriv
      _ ≤ C_final * (X : ℝ) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hC20 hX_pos.le
      _ ≤ C_final * (X : ℝ) * (((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2)))) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = _ := by ring
  -- Case 2: p < P₀ (trivial Weil bound absorbed by C_final!)
  by_cases hp_small : p < P₀
  · have hC_P : 20 * (p : ℝ) ^ (η / 2) ≤ C_final := by
      have h1 : (p : ℝ) ^ (η / 2) ≤ (P₀ : ℝ) ^ (η / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp_small.le) (by linarith)
      have h2 : 20 * (P₀ : ℝ) ^ (η / 2) ≤ C_final := le_max_right _ _
      linarith
    calc _ ≤ 20 * (X : ℝ) := htriv
      _ = (20 * (p : ℝ) ^ (η / 2)) * (X : ℝ) * 1 * ((p : ℝ) ^ (-(η / 2))) := by
          have h1 : (p : ℝ) ^ (η / 2) * (p : ℝ) ^ (-(η / 2)) = 1 := by
            rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
          calc 20 * (X : ℝ) = 20 * (X : ℝ) * ((p : ℝ) ^ (η / 2) * (p : ℝ) ^ (-(η / 2))) := by rw [h1, mul_one]
            _ = _ := by ring
      _ ≤ C_final * (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) := by
          gcongr
  -- Case 3: p ≥ P₀ and X > p^{1 - 6η}
  push Not at hXsmall hp_small
  have hp100 : 100 ≤ p := le_trans (le_max_left _ _) hp_small
  have hpP1 : P₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_small
  have hpP2 : P₂ ≤ p := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hp_small
  have hpP3 : P₃ ≤ p := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hp_small
  have hpP4 : P₄ ≤ p := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hp_small
  have hpP5 : P₅ ≤ p := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hp_small
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
    have hdvd_nat : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
    have hgcd := Nat.dvd_gcd hdvd_nat (dvd_refl p)
    rw [ha_cop.gcd_eq_one] at hgcd
    have := Nat.le_of_dvd (by norm_num) hgcd
    omega
  -- Rewrite target sum in terms of normKl and peel off n = p if X = p
  have hrew : ∑ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        (∑ x ∈ Finset.Icc 1 (p - 1),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) /
            (p : ℂ))) =
      ∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        normKl p ((a : ZMod p) * (n : ZMod p)) :=
    Finset.sum_congr rfl (fun n _ => target_term_eq_normKl p a n)
  rw [hrew]
  let X' := min X (p - 1)
  have hX'_lt_p : X' < p := by dsimp only [X']; omega
  have hX'_ge_pow : (p : ℝ) ^ (1 - 6 * η) ≤ (X' : ℝ) := by
    by_cases hXp_eq : X = p
    · have hX'eq : X' = p - 1 := by dsimp only [X']; omega
      rw [hX'eq, Nat.cast_sub hp.one_le, Nat.cast_one]
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ (6 * η) := hP₂ p hpP2
      have hhalf : (p : ℝ) ^ (1 - 6 * η) ≤ (p : ℝ) / 2 := by
        have h1 : (p : ℝ) ^ (1 - 6 * η) * (p : ℝ) ^ (6 * η) = (p : ℝ) := by
          rw [← Real.rpow_add hp_pos]; norm_num
        have h2 : (p : ℝ) ^ (1 - 6 * η) * 2 ≤ (p : ℝ) := by
          calc (p : ℝ) ^ (1 - 6 * η) * 2 ≤ (p : ℝ) ^ (1 - 6 * η) * (p : ℝ) ^ (6 * η) :=
                mul_le_mul_of_nonneg_left h2le (by positivity)
            _ = (p : ℝ) := h1
        linarith
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    · have hX'eq : X' = X := by dsimp only [X']; omega
      rw [hX'eq]; exact hXsmall.le
  have hX'_ge8 : 8 ≤ X' := by
    have h1 : (8 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := hP₅ p hpP5
    have h2 : (p : ℝ) ^ ((3 : ℝ) / 4) ≤ (p : ℝ) ^ (1 - 6 * η) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    exact_mod_cast le_trans (le_trans h1 h2) hX'_ge_pow
  have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (show 0 < X' by omega)
  have hpeel : ‖∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        normKl p ((a : ZMod p) * (n : ZMod p))‖ ≤
      ‖∑ n ∈ Finset.Icc 1 X', ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        normKl p ((a : ZMod p) * (n : ZMod p))‖ + 2 * Real.log (p : ℝ) := by
    by_cases hXp_eq : X = p
    · have hset : Finset.Icc 1 X = insert p (Finset.Icc 1 X') := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, X']; omega
      have hnot : p ∉ Finset.Icc 1 X' := by simp [X']; omega
      rw [hset, Finset.sum_insert hnot]
      refine le_trans (norm_add_le _ _) ?_
      have hp_term : ‖((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) *
            normKl p ((a : ZMod p) * (p : ZMod p))‖ ≤ 2 * Real.log (p : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
        exact mul_le_mul (norm_normKl_le p _) ArithmeticFunction.vonMangoldt_le_log
          ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
      linarith
    · have hX'eq : X' = X := by dsimp only [X']; omega
      rw [hX'eq]; linarith [hlogp_pos]
  -- Now bound the Heath-Brown k = 3 dyadic sum on Icc 1 X'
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
    have h1 : (2 : ℝ) ^ (Nat.log 2 X') ≤ (p : ℝ) := by
      exact_mod_cast le_trans (Nat.pow_log_le_self 2 (by omega)) hX'_lt_p.le
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 X')) h1
    rw [Real.log_pow] at h2
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h3 : (Nat.log 2 X' : ℝ) ≤ 2 * Real.log (p : ℝ) := by nlinarith
    dsimp only [E]; push_cast; linarith
  -- Key exponents
  let θ : ℝ := Real.log (X' : ℝ) / Real.log (p : ℝ)
  have hθ_lo : 1 - 6 * η ≤ θ := by
    dsimp only [θ]
    rw [le_div_iff₀ hlogp_pos]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ (1 - 6 * η)) hX'_ge_pow
    rwa [Real.log_rpow hp_pos] at h1
  have hθ_hi : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one hlogp_pos]
    exact Real.log_le_log hX'_pos (by exact_mod_cast hX'_lt_p.le)
  have hpθ : (p : ℝ) ^ θ = (X' : ℝ) := by
    rw [Real.rpow_def_of_pos hp_pos]
    have h1 : Real.log (p : ℝ) * θ = Real.log (X' : ℝ) := by dsimp only [θ]; field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log hX'_pos]
  let T_tgt : ℝ := (11 / 12 : ℝ) * θ + (1 / 12 : ℝ) - η / 2 - γ
  let Tsub : ℕ := ⌊(p : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hTsub_ge2 : 2 ≤ Tsub := (Nat.le_floor_iff (by positivity)).mpr (hP₄ p hpP4)
  have hTsub_pos : 1 ≤ Tsub := by omega
  have hTsub_le : (Tsub : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hTsub_ge : (p : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (Tsub : ℝ) := by
    have h1 : (p : ℝ) ^ ((1 : ℝ) / 10) < (Tsub : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (Tsub : ℝ) := by exact_mod_cast hTsub_ge2
    linarith
  have hlog2_div : Real.log 2 / Real.log (p : ℝ) ≤ γ := by
    rw [div_le_iff₀ hlogp_pos]
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (hP₃ p hpP3)
    rwa [Real.log_rpow hp_pos] at h1
  -- Uniform bound for every dyadic box (j, r, eu, ev)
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
    exact dyadic_box_bound ha_ne (Finset.mem_Icc.mp hj).2 r eu ev Z X' Tsub hZX' hX'_lt_p hX'_pos
      hZ_le_2 hTsub_pos hTsub_le hTsub_ge η δ₀ γ ε C_d θ T_tgt hη0 hηhi rfl rfl hε hCd1 hDiv
      rfl hθ_lo hθ_hi rfl hlog2_div
  -- Assemble the Heath-Brown sum over j ∈ Icc 1 3, r : Fin j, eu, ev
  have hhb_bd : ‖∑ n ∈ Finset.Icc 1 X', ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        normKl p ((a : ZMod p) * (n : ZMod p))‖ ≤
      27 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
    rw [hb_sum_eq_dyadic a X' Z E hZ1 hZX' hX'Z3 hX'E]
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
  -- Absorb all polylog and p^{12ε} factors into p^γ!
  have ⟨habsorb1, habsorb2, hpγT⟩ := polylog_absorb p X X' hp hX1 (Nat.min_le_left X (p - 1))
    hX'_pos η δ₀ γ ε α_log C_d θ T_tgt hη0 hηhi rfl rfl rfl rfl hCd1 hθ_lo rfl hpθ
    (le_trans (by dsimp only [K_big]; linarith) (hP₁ p hpP1))
  have hC2 : (2 : ℝ) ≤ C_final := le_trans (by norm_num) (le_max_left 20 _)
  calc ‖∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          normKl p ((a : ZMod p) * (n : ZMod p))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 X', ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          normKl p ((a : ZMod p) * (n : ZMod p))‖ + 2 * Real.log (p : ℝ) := hpeel
    _ ≤ (27 * 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 10 * (p : ℝ) ^ (12 * ε)) * (p : ℝ) ^ T_tgt +
          2 * Real.log (p : ℝ) := by linarith [hhb_bd]
    _ ≤ (p : ℝ) ^ γ * (p : ℝ) ^ T_tgt + (p : ℝ) ^ γ * (p : ℝ) ^ T_tgt := by
        have := mul_le_mul_of_nonneg_right habsorb1 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ T_tgt)
        linarith [habsorb2]
    _ = 2 * ((p : ℝ) ^ γ * (p : ℝ) ^ T_tgt) := by ring
    _ ≤ C_final * ((X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2)))) :=
        mul_le_mul hC2 hpγT (by positivity) (by positivity)
    _ = C_final * (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-(η / 2))) := by ring

end Fkm2014Kl

theorem Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation : (letI := Classical.propDecidable;
∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 24 →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (p X : ℕ) (a : ℤ),
      Nat.Prime p → 3 ≤ p → Nat.Coprime a.natAbs p →
      1 ≤ X → X ≤ p →
      ‖∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
            (∑ x ∈ Finset.Icc 1 (p - 1),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) /
                (p : ℂ)))‖ ≤
        C * (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) *
          ((p : ℝ) ^ (-(η / 2)))) := by
  intro η hη0 hηhi
  exact Fkm2014Kl.main_theorem_core η hη0 hηhi
