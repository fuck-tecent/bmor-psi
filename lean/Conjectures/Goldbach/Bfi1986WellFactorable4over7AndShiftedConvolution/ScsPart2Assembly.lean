import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSmoothHyperbola
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMainTerm
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DFreq
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DLow
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DNonstat
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DHigh

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
2D Poisson Shell Bound & Final Part 2 Assembly (`ScsPart2Assembly`).

Combines:
1. `scs_box_to_shells` (`ScsPoisson2DFreq`),
2. `scsShellSum_low_osc_le` (`ScsPoisson2DLow`), `scsShellSum_nonstat_le` (`ScsPoisson2DNonstat`),
   and `scsShellSum_high_osc_le` (`ScsPoisson2DHigh`) to prove `scs_smooth_box_bound`,
3. `scs_smooth_hyperbola_reduction` (`ScsSmoothHyperbola`) and `scs_hyperbola_main_term_approx`
   (`ScsMainTerm`), plus a finite-`x` bound on `2 ≤ x < 2^18`,
to establish **`Bfi47Scs.scs_part2_theorem`** unconditionally!
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology

private lemma pow_clog_two_lt_two_mul {K : ℕ} (hK : 1 ≤ K) :
    (2 : ℝ) ^ (Nat.clog 2 K) < 2 * (K : ℝ) := by
  by_cases hK1 : K = 1
  · subst hK1; norm_num
  · have hc_pos : 1 ≤ Nat.clog 2 K := by
      by_contra h0
      have hK_le : K ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 K - 1) < K := by
      by_contra hnot
      exact absurd ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hnot)) (by omega)
    have hltR : ((2 ^ (Nat.clog 2 K - 1) : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hlt
    have hpow : (2 : ℝ) ^ (Nat.clog 2 K) = 2 * ((2 ^ (Nat.clog 2 K - 1) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_succ']
      congr 1; omega
    linarith

private lemma clog_two_add_one_le_rpow {K : ℕ} {x δ : ℝ} (hK : 1 ≤ K) (hx1 : 1 ≤ x)
    (hK_le : (K : ℝ) ≤ x) (hδ : 0 < δ) :
    ((Nat.clog 2 K + 1 : ℕ) : ℝ) ≤ 4 * (1 + 1 / δ) * x ^ δ := by
  have hx_pos : 0 < x := by linarith
  have h1 : ((Nat.clog 2 K : ℝ) + 1) ≤ 4 * (1 + Real.log x) := by
    by_cases hK1 : K = 1
    · subst hK1; simp only [Nat.clog_one_right, CharP.cast_eq_zero, zero_add]
      have := Real.log_nonneg hx1
      linarith
    · have hc1 : 1 ≤ Nat.clog 2 K := by
        by_contra h0
        have hK0 : K ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega)
        omega
      have hlt : 2 ^ (Nat.clog 2 K - 1) < K := by
        by_contra hnot
        exact absurd ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hnot)) (by omega)
      have hltR : (2 : ℝ) ^ (Nat.clog 2 K - 1) < x :=
        lt_of_lt_of_le (by exact_mod_cast hlt) hK_le
      have hlog_pow : ((Nat.clog 2 K - 1 : ℕ) : ℝ) * Real.log 2 < Real.log x := by
        calc ((Nat.clog 2 K - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.clog 2 K - 1)) := by
              rw [Real.log_pow]
          _ < Real.log x := Real.log_lt_log (by positivity) hltR
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hc_eq : (Nat.clog 2 K : ℝ) = ((Nat.clog 2 K - 1 : ℕ) : ℝ) + 1 := by
        have : Nat.clog 2 K = (Nat.clog 2 K - 1) + 1 := by omega
        exact_mod_cast this
      have hm : ((Nat.clog 2 K - 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by nlinarith
      linarith [Real.log_nonneg hx1]
  have h2 := one_add_log_le_rpow hx1 hδ
  push_cast
  calc (Nat.clog 2 K + 1 : ℝ) ≤ 4 * (1 + Real.log x) := h1
    _ ≤ 4 * ((1 + 1 / δ) * x ^ δ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 4 * (1 + 1 / δ) * x ^ δ := by ring

private lemma scsSmoothBoxErr_finite_triv {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    {X₀ : ℝ} (hx_ge : 2 ^ 18 ≤ x) (hx_le : x ≤ X₀) :
    |scsSmoothBoxErr h p| ≤ 2048 * X₀ ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le hx_pos hx_le
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_pos : 0 < p.B := hA_pos.trans_le p.hAB
  have hC_pos : 0 < p.C := hB_pos.trans_le p.hBC
  have hgj_ge1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.hg_pos p.hj_pos
  have hWq_bd : ∀ t : ℝ, 0 ≤ p.Wq t ∧ p.Wq t ≤ 1 := fun t => by
    dsimp only [ScsSmoothBoxParams.Wq]
    exact ⟨mul_nonneg (scsDyadW0_nonneg _) (scsHypW_nonneg _),
      (mul_le_mul (scsDyadW0_le_one _) (scsHypW_le_one _) (scsHypW_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  unfold scsSmoothBoxErr scsSmoothBoxErrRaw
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_le :
      (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
        |p.Wq ((q' : ℝ) / p.Q₀) *
          ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
            scsDyadW0 ((a : ℝ) / p.A) * ∑ b ∈ Finset.Icc 1 ⌊2 * p.B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * p.C⌋₊,
              scsDyadW0 ((b : ℝ) / p.B) * scsDyadW0 ((c : ℝ) / p.C) *
                scsCutP p.P (((a * b * c : ℕ) : ℝ) / p.Z₀) *
                (if p.isSum2 then scsDyadStep (2 * ((p.j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
                ((if q' ∣ p.j * (a * b * c) + p.h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))|) ≤
      ∑ _q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, ∑ _a ∈ Finset.Icc 1 ⌊2 * p.A⌋₊,
        ∑ _b ∈ Finset.Icc 1 ⌊2 * p.B⌋₊, ∑ _c ∈ Finset.Icc 1 ⌊2 * p.C⌋₊, (1 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine Finset.sum_le_sum fun q' hq' => ?_
    have hq1 : 1 ≤ q' := (Finset.mem_Icc.mp hq').1
    rw [abs_mul, abs_of_nonneg (hWq_bd _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hWq_bd _).2).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, abs_of_nonneg (scsDyadW0_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (scsDyadW0_le_one _)).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    have hw_nn : 0 ≤ scsDyadW0 ((b : ℝ) / p.B) * scsDyadW0 ((c : ℝ) / p.C) *
        scsCutP p.P (((a * b * c : ℕ) : ℝ) / p.Z₀) *
        (if p.isSum2 then scsDyadStep (2 * ((p.j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) := by
      have h1 := scsDyadW0_nonneg ((b : ℝ) / p.B)
      have h2 := scsDyadW0_nonneg ((c : ℝ) / p.C)
      have h3 := scsCutP_nonneg p.P (((a * b * c : ℕ) : ℝ) / p.Z₀)
      have h4 : 0 ≤ if p.isSum2 then scsDyadStep (2 * ((p.j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1 := by
        split_ifs; exact scsDyadStep_nonneg _; exact zero_le_one
      positivity
    have hw_le : scsDyadW0 ((b : ℝ) / p.B) * scsDyadW0 ((c : ℝ) / p.C) *
        scsCutP p.P (((a * b * c : ℕ) : ℝ) / p.Z₀) *
        (if p.isSum2 then scsDyadStep (2 * ((p.j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
      have h1 : scsDyadW0 ((b : ℝ) / p.B) * scsDyadW0 ((c : ℝ) / p.C) ≤ 1 :=
        (mul_le_mul (scsDyadW0_le_one _) (scsDyadW0_le_one _) (scsDyadW0_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h2 : scsDyadW0 ((b : ℝ) / p.B) * scsDyadW0 ((c : ℝ) / p.C) * scsCutP p.P (((a * b * c : ℕ) : ℝ) / p.Z₀) ≤ 1 :=
        (mul_le_mul h1 (scsCutP_le_one _ _) (scsCutP_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
      have h3 : (if p.isSum2 then scsDyadStep (2 * ((p.j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
        split_ifs; exact scsDyadStep_le_one _; exact le_rfl
      have h3_nn : 0 ≤ if p.isSum2 then scsDyadStep (2 * ((p.j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1 := by
        split_ifs; exact scsDyadStep_nonneg _; exact zero_le_one
      exact (mul_le_mul h2 h3 h3_nn zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul, abs_of_nonneg hw_nn]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw_le).trans ?_
    have hd1 : 0 ≤ if q' ∣ p.j * (a * b * c) + p.h₁ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hd1_le : (if q' ∣ p.j * (a * b * c) + p.h₁ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hd2 : 0 ≤ if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0 := by split_ifs <;> positivity
    have hd2_le : (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0) ≤ 1 := by
      split_ifs
      · have htot : (1 : ℝ) ≤ (Nat.totient q' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        exact div_le_one_of_le₀ htot (by positivity)
      · norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine hsum_le.trans ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hQ_fl : (⌊2 * p.Q₀⌋₊ : ℝ) ≤ 16 * X₀ := by
    have hQ₀_x : p.Q₀ ≤ 8 * Real.sqrt x :=
      (le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast p.hg_pos)).trans p.hQ₀_le
    have hx1 : 1 ≤ x := by linarith
    have hsq_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hABC_fl : (⌊2 * p.A⌋₊ : ℝ) * ((⌊2 * p.B⌋₊ : ℝ) * (⌊2 * p.C⌋₊ : ℝ)) ≤ 128 * X₀ := by
    have hA_fl : (⌊2 * p.A⌋₊ : ℝ) ≤ 2 * p.A := Nat.floor_le (by positivity)
    have hB_fl : (⌊2 * p.B⌋₊ : ℝ) ≤ 2 * p.B := Nat.floor_le (by positivity)
    have hC_fl : (⌊2 * p.C⌋₊ : ℝ) ≤ 2 * p.C := Nat.floor_le (by positivity)
    have hABC_x : p.A * p.B * p.C ≤ 16 * x :=
      p.hABC_hi.trans (mul_le_mul_of_nonneg_left (div_le_self hx_pos.le hgj_ge1) (by norm_num))
    calc (⌊2 * p.A⌋₊ : ℝ) * ((⌊2 * p.B⌋₊ : ℝ) * (⌊2 * p.C⌋₊ : ℝ))
        ≤ (2 * p.A) * ((2 * p.B) * (2 * p.C)) :=
          mul_le_mul hA_fl (mul_le_mul hB_fl hC_fl (Nat.cast_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = 8 * (p.A * p.B * p.C) := by ring
      _ ≤ 8 * (16 * X₀) := by nlinarith
      _ = 128 * X₀ := by ring
  calc (⌊2 * p.Q₀⌋₊ : ℝ) * ((⌊2 * p.A⌋₊ : ℝ) * ((⌊2 * p.B⌋₊ : ℝ) * (⌊2 * p.C⌋₊ : ℝ)))
      ≤ (16 * X₀) * (128 * X₀) :=
        mul_le_mul hQ_fl hABC_fl (by positivity) (by positivity)
    _ = 2048 * X₀ ^ 2 := by ring

set_option maxHeartbeats 3200000 in
/-- **Master Smooth Dyadic Box Bound**: combines `scs_box_to_shells` with
low-oscillation, non-stationary, and high-oscillation 2D Poisson shell bounds! -/
theorem scs_smooth_box_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (x : ℝ) (h : ℕ) (p : ScsSmoothBoxParams x h),
        2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
        |scsSmoothBoxErr h p| ≤ C_box * x ^ ((8 : ℝ) / 9 + ε / 2) := by
  set δ : ℝ := min (1 / 10 : ℝ) (ε / 1000)
  set δ₀ : ℝ := min (1 / 400 : ℝ) (ε / 2000)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ10 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 400 := min_le_left _ _
  have hδ₀_100 : δ₀ ≤ 1 / 100 := by linarith
  obtain ⟨C_sh, hCsh_pos, hsh⟩ := scs_box_to_shells hδ hδ₀ hδ₀_100
  obtain ⟨x₀_lo, C_low, hx₀_lo_ge, hClow_pos, hlow⟩ := scsShellSum_low_osc_le hδ hδ10 hδ₀ hδ₀_100
  obtain ⟨C_ns, hCns_pos, hns⟩ := scsShellSum_nonstat_le hδ₀ hδ₀_100
  obtain ⟨x₀_hi, C_high, hx₀_hi_ge, hChigh_pos, hhigh⟩ := scsShellSum_high_osc_le hδ hδ10 hδ₀ hδ₀_le
  set X₀ : ℝ := max x₀_lo x₀_hi
  have hX₀_ge18 : 2 ^ 18 ≤ X₀ := hx₀_lo_ge.trans (le_max_left _ _)
  set C_sh_max : ℝ := max C_low (max C_ns C_high)
  have hCsm_pos : 0 < C_sh_max := lt_of_lt_of_le hClow_pos (le_max_left _ _)
  set C_big : ℝ := C_sh + 5184 * (1 + 1 / δ) ^ 2 * C_sh_max
  set C_box : ℝ := max C_big (2048 * X₀ ^ 2) + 1
  refine ⟨C_box, by positivity, fun x h p hx18 hh hh_hi => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hexp_pos : (0 : ℝ) ≤ (8 : ℝ) / 9 + ε / 2 := by positivity
  by_cases hx_big : X₀ ≤ x
  · have hx_lo : x₀_lo ≤ x := (le_max_left _ _).trans hx_big
    have hx_hi : x₀_hi ≤ x := (le_max_right _ _).trans hx_big
    have hbox_raw := hsh p hx18
    dsimp only at hbox_raw
    set P_eff : ℝ := if p.A * p.B * p.C ≤ p.Z₀ / 16 then 1 else p.P
    set K_max : ℕ := ⌊p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16⌋₊
    set L_max : ℕ := ⌊p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16⌋₊
    have hshell_tot :
        (if 1 ≤ K_max ∧ 1 ≤ L_max then
          ∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1),
            ∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1),
              ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                    ‖scsShellSum x p ((2 : ℝ) ^ jk) ((2 : ℝ) ^ jl) sk sl ry rz rk rl‖
        else 0) ≤
          5184 * (1 + 1 / δ) ^ 2 * C_sh_max * x ^ ((8 : ℝ) / 9 + 102 * δ + 150 * δ₀) := by
      split_ifs with hKL
      · obtain ⟨hKmax, hLmax⟩ := hKL
        have hP_pos : 0 < p.P := by dsimp only [ScsSmoothBoxParams.P]; positivity
        have hP_ge1 : 1 ≤ p.P := Real.one_le_rpow hx1 (by norm_num)
        have hPeff_pos : 0 < P_eff := by
          dsimp only [P_eff]
          split_ifs
          · exact zero_lt_one
          · exact hP_pos
        have hPeff_le_P : P_eff ≤ p.P := by dsimp only [P_eff]; split_ifs <;> linarith
        have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
        have hB_ge1 : 1 ≤ p.B := p.hA_ge.trans p.hAB
        have hC_ge1 : 1 ≤ p.C := hB_ge1.trans p.hBC
        have hB_pos : 0 < p.B := by linarith
        have hC_pos : 0 < p.C := by linarith
        have hQ₀_x : p.Q₀ ≤ 8 * Real.sqrt x :=
          (le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast p.hg_pos)).trans p.hQ₀_le
        have hPeff_B_le : (K_max : ℝ) ≤ x := by
          have h1 : (K_max : ℝ) ≤ p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16 := Nat.floor_le (by positivity)
          have hpow : Real.sqrt x * x ^ ((1 : ℝ) / 9) * x ^ (4 * δ₀) ≤ x := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ₀_le])).trans_eq (Real.rpow_one x)
          have hPeff_rpow : P_eff ≤ x ^ ((1 : ℝ) / 9) := hPeff_le_P
          calc (K_max : ℝ) ≤ p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16 := h1
            _ ≤ (8 * Real.sqrt x) * (x ^ ((1 : ℝ) / 9) / 1) * x ^ (4 * δ₀) / 16 := by gcongr
            _ = (1 / 2 : ℝ) * (Real.sqrt x * x ^ ((1 : ℝ) / 9) * x ^ (4 * δ₀)) := by ring
            _ ≤ (1 / 2 : ℝ) * x := by gcongr
            _ ≤ x := by linarith
        have hPeff_C_le : (L_max : ℝ) ≤ x := by
          have h1 : (L_max : ℝ) ≤ p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16 := Nat.floor_le (by positivity)
          have hpow : Real.sqrt x * x ^ ((1 : ℝ) / 9) * x ^ (4 * δ₀) ≤ x := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ₀_le])).trans_eq (Real.rpow_one x)
          have hPeff_rpow : P_eff ≤ x ^ ((1 : ℝ) / 9) := hPeff_le_P
          calc (L_max : ℝ) ≤ p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16 := h1
            _ ≤ (8 * Real.sqrt x) * (x ^ ((1 : ℝ) / 9) / 1) * x ^ (4 * δ₀) / 16 := by gcongr
            _ = (1 / 2 : ℝ) * (Real.sqrt x * x ^ ((1 : ℝ) / 9) * x ^ (4 * δ₀)) := by ring
            _ ≤ (1 / 2 : ℝ) * x := by gcongr
            _ ≤ x := by linarith
        have hshell_single : ∀ jk ∈ Finset.range (Nat.clog 2 K_max + 1),
            ∀ jl ∈ Finset.range (Nat.clog 2 L_max + 1),
            ∀ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
            ∀ ry rz rk rl : Fin 3,
              ‖scsShellSum x p ((2 : ℝ) ^ jk) ((2 : ℝ) ^ jl) sk sl ry rz rk rl‖ ≤
                C_sh_max * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
          intro jk hjk jl hjl sk hsk sl hsl ry rz rk rl
          have hjk_le : jk ≤ Nat.clog 2 K_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjk)
          have hjl_le : jl ≤ Nat.clog 2 L_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjl)
          set K_d : ℝ := (2 : ℝ) ^ jk
          set L_d : ℝ := (2 : ℝ) ^ jl
          have hKd1 : 1 ≤ K_d := one_le_pow₀ (by norm_num)
          have hLd1 : 1 ≤ L_d := one_le_pow₀ (by norm_num)
          have hKd_lt : K_d < 2 * (K_max : ℝ) :=
            (pow_le_pow_right₀ (by norm_num) hjk_le).trans_lt (pow_clog_two_lt_two_mul hKmax)
          have hLd_lt : L_d < 2 * (L_max : ℝ) :=
            (pow_le_pow_right₀ (by norm_num) hjl_le).trans_lt (pow_clog_two_lt_two_mul hLmax)
          have hKd_B : K_d * p.B ≤ p.Q₀ * P_eff * x ^ (4 * δ₀) / 8 := by
            have hfl : (K_max : ℝ) ≤ p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16 := Nat.floor_le (by positivity)
            calc K_d * p.B ≤ (2 * (K_max : ℝ)) * p.B := mul_le_mul_of_nonneg_right hKd_lt.le hB_pos.le
              _ ≤ 2 * (p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16) * p.B := by gcongr
              _ = p.Q₀ * P_eff * x ^ (4 * δ₀) / 8 := by field_simp [hB_pos.ne']; ring
          have hLd_C : L_d * p.C ≤ p.Q₀ * P_eff * x ^ (4 * δ₀) / 8 := by
            have hfl : (L_max : ℝ) ≤ p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16 := Nat.floor_le (by positivity)
            calc L_d * p.C ≤ (2 * (L_max : ℝ)) * p.C := mul_le_mul_of_nonneg_right hLd_lt.le hC_pos.le
              _ ≤ 2 * (p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16) * p.C := by gcongr
              _ = p.Q₀ * P_eff * x ^ (4 * δ₀) / 8 := by field_simp [hC_pos.ne']; ring
          have hsk_abs : |sk| = 1 := by
            rcases Finset.mem_insert.mp hsk with rfl | h1
            · norm_num
            · rw [Finset.mem_singleton.mp h1]; norm_num
          have hsl_abs : |sl| = 1 := by
            rcases Finset.mem_insert.mp hsl with rfl | h1
            · norm_num
            · rw [Finset.mem_singleton.mp h1]; norm_num
          set B_r := scsSubCenter ry * p.B
          set C_r := scsSubCenter rz * p.C
          set K_r := scsSubCenter rk * K_d
          set L_r := scsSubCenter rl * L_d
          set F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
          have hKB_upper : K_r * B_r / p.Q₀ ≤ (8 / 25 : ℝ) * P_eff * x ^ (4 * δ₀) := by
            calc K_r * B_r / p.Q₀ = (scsSubCenter rk * scsSubCenter ry) * (K_d * p.B) / p.Q₀ := by dsimp only [K_r, B_r]; ring
              _ ≤ ((8 / 5 : ℝ) * (8 / 5 : ℝ)) * (p.Q₀ * P_eff * x ^ (4 * δ₀) / 8) / p.Q₀ := by
                  gcongr
                  · exact scsSubCenter_pos _ |>.le
                  · exact scsSubCenter_le _
                  · exact scsSubCenter_le _
              _ = (8 / 25 : ℝ) * P_eff * x ^ (4 * δ₀) := by field_simp [hQ₀_pos.ne']; ring
          have hLC_upper : L_r * C_r / p.Q₀ ≤ (8 / 25 : ℝ) * P_eff * x ^ (4 * δ₀) := by
            calc L_r * C_r / p.Q₀ = (scsSubCenter rl * scsSubCenter rz) * (L_d * p.C) / p.Q₀ := by dsimp only [L_r, C_r]; ring
              _ ≤ ((8 / 5 : ℝ) * (8 / 5 : ℝ)) * (p.Q₀ * P_eff * x ^ (4 * δ₀) / 8) / p.Q₀ := by
                  gcongr
                  · exact scsSubCenter_pos _ |>.le
                  · exact scsSubCenter_le _
                  · exact scsSubCenter_le _
              _ = (8 / 25 : ℝ) * P_eff * x ^ (4 * δ₀) := by field_simp [hQ₀_pos.ne']; ring
          have hF₀_upper : F₀ ≤ (8 / 25 : ℝ) * P_eff * x ^ (4 * δ₀) := max_le hKB_upper hLC_upper
          by_cases hF₀_low : F₀ ≤ 2 * x ^ (5 * δ₀)
          · have h1 := hlow p hx_lo hh hh_hi hKd1 hLd1 hsk_abs hsl_abs hF₀_low
            have hxp : x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) ≤ x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            exact h1.trans (mul_le_mul (le_max_left _ _) hxp (by positivity) hCsm_pos.le)
          · push_neg at hF₀_low
            have hABC_Z0 : p.Z₀ / 16 < p.A * p.B * p.C := by
              by_contra hnot
              have hP1 : P_eff = 1 := if_pos (not_lt.mp hnot)
              have hF₀_le_2 : F₀ ≤ 2 * x ^ (5 * δ₀) := by
                have hx_d0 : x ^ (4 * δ₀) ≤ x ^ (5 * δ₀) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
                calc F₀ ≤ (8 / 25 : ℝ) * 1 * x ^ (4 * δ₀) := by rw [← hP1]; exact hF₀_upper
                  _ ≤ 2 * x ^ (5 * δ₀) := by linarith [Real.rpow_pos_of_pos hx_pos (4 * δ₀)]
              exact (not_le_of_gt hF₀_low) hF₀_le_2
            have hPeff_eq : P_eff = p.P := if_neg (not_le_of_gt hABC_Z0)
            set T₀' : ℝ := (L_r * C_r) / (K_r * B_r)
            by_cases hnonstat : sk * sl = -1 ∨ T₀' < 1 / 6 ∨ 6 < T₀'
            · have hKd_P : K_d * p.B ≤ p.Q₀ * p.P * x ^ (4 * δ₀) := by
                calc K_d * p.B ≤ p.Q₀ * P_eff * x ^ (4 * δ₀) / 8 := hKd_B
                  _ ≤ p.Q₀ * p.P * x ^ (4 * δ₀) := by
                      rw [hPeff_eq]; linarith [show 0 ≤ p.Q₀ * p.P * x ^ (4 * δ₀) by positivity]
              have hLd_P : L_d * p.C ≤ p.Q₀ * p.P * x ^ (4 * δ₀) := by
                calc L_d * p.C ≤ p.Q₀ * P_eff * x ^ (4 * δ₀) / 8 := hLd_C
                  _ ≤ p.Q₀ * p.P * x ^ (4 * δ₀) := by
                      rw [hPeff_eq]; linarith [show 0 ≤ p.Q₀ * p.P * x ^ (4 * δ₀) by positivity]
              have h1 := hns p hx18 hKd1 hLd1 hKd_P hLd_P hsk_abs hsl_abs hF₀_low hnonstat
              have hxp : x ^ ((8 : ℝ) / 9) ≤ x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ.le, hδ₀.le])
              exact h1.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hxp (by positivity) hCsm_pos.le)
            · push_neg at hnonstat
              obtain ⟨hskl_ne, hT0'_lo, hT0'_hi⟩ := hnonstat
              have hskl : sk * sl = 1 := by
                rcases Finset.mem_insert.mp hsk with rfl | h1
                · rcases Finset.mem_insert.mp hsl with rfl | h2
                  · norm_num
                  · exfalso; rw [Finset.mem_singleton.mp h2] at hskl_ne; exact hskl_ne (by norm_num)
                · rw [Finset.mem_singleton.mp h1] at hskl_ne ⊢
                  rcases Finset.mem_insert.mp hsl with rfl | h2
                  · exfalso; exact hskl_ne (by norm_num)
                  · rw [Finset.mem_singleton.mp h2]; norm_num
              have hKB_pos : 0 < K_r * B_r := mul_pos (mul_pos (scsSubCenter_pos _) (by positivity))
                (mul_pos (scsSubCenter_pos _) hB_pos)
              have hLC_pos : 0 < L_r * C_r := mul_pos (mul_pos (scsSubCenter_pos _) (by positivity))
                (mul_pos (scsSubCenter_pos _) hC_pos)
              have hT0_lo : (1 / 6 : ℝ) ≤ K_r * B_r / (L_r * C_r) := by
                rw [le_div_iff₀ hLC_pos]
                have h6 := (div_le_iff₀ hKB_pos).mp hT0'_hi
                linarith
              have hT0_hi : K_r * B_r / (L_r * C_r) ≤ 6 := by
                rw [div_le_iff₀ hLC_pos]
                have h6 := (le_div_iff₀ hKB_pos).mp hT0'_lo
                linarith
              have hF₀_hi : 2 * F₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
                have hxd0 : (1 : ℝ) ≤ x ^ δ₀ := Real.one_le_rpow hx1 hδ₀.le
                have hpow : x ^ ((1 : ℝ) / 9) * x ^ (4 * δ₀) ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
                  rw [← Real.rpow_add hx_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
                calc 2 * F₀ ≤ 2 * ((8 / 25 : ℝ) * P_eff * x ^ (4 * δ₀)) := by linarith [hF₀_upper]
                  _ = (16 / 25 : ℝ) * (x ^ ((1 : ℝ) / 9) * x ^ (4 * δ₀)) := by
                      rw [hPeff_eq]; dsimp only [ScsSmoothBoxParams.P]; ring
                  _ ≤ 1 * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by gcongr; norm_num
                  _ = x ^ ((1 : ℝ) / 9 + 5 * δ₀) := one_mul _
              have h1 := hhigh p hx_hi hh hh_hi hKd1 hLd1 hsk_abs hsl_abs hskl hT0_lo hT0_hi hF₀_low hF₀_hi hABC_Z0
              exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
        have hcnt_K : ((Nat.clog 2 K_max + 1 : ℕ) : ℝ) ≤ 4 * (1 + 1 / δ) * x ^ δ :=
          clog_two_add_one_le_rpow hKmax hx1 hPeff_B_le hδ
        have hcnt_L : ((Nat.clog 2 L_max + 1 : ℕ) : ℝ) ≤ 4 * (1 + 1 / δ) * x ^ δ :=
          clog_two_add_one_le_rpow hLmax hx1 hPeff_C_le hδ
        set B_sh : ℝ := C_sh_max * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)
        have hBsh_nn : 0 ≤ B_sh := by positivity
        calc ∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1),
              ∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1),
                ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                    ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                      ‖scsShellSum x p ((2 : ℝ) ^ jk) ((2 : ℝ) ^ jl) sk sl ry rz rk rl‖
            ≤ ∑ _jk ∈ Finset.range (Nat.clog 2 K_max + 1),
                ∑ _jl ∈ Finset.range (Nat.clog 2 L_max + 1),
                  ∑ _sk ∈ ({(1 : ℤ), -1} : Finset ℤ),
                    ∑ _sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                      ∑ _ry : Fin 3, ∑ _rz : Fin 3, ∑ _rk : Fin 3, ∑ _rl : Fin 3, B_sh := by
              refine Finset.sum_le_sum fun jk hjk => Finset.sum_le_sum fun jl hjl =>
                Finset.sum_le_sum fun sk hsk => Finset.sum_le_sum fun sl hsl =>
                  Finset.sum_le_sum fun ry _ => Finset.sum_le_sum fun rz _ =>
                    Finset.sum_le_sum fun rk _ => Finset.sum_le_sum fun rl _ =>
                      hshell_single jk hjk jl hjl sk hsk sl hsl ry rz rk rl
          _ = ((Nat.clog 2 K_max + 1 : ℕ) : ℝ) * ((Nat.clog 2 L_max + 1 : ℕ) : ℝ) * (324 * B_sh) := by
              have hcard2 : (({(1 : ℤ), -1} : Finset ℤ).card : ℝ) = 2 := by norm_num
              have hcard3 : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcard2, hcard3]
              ring
          _ ≤ (4 * (1 + 1 / δ) * x ^ δ) * (4 * (1 + 1 / δ) * x ^ δ) * (324 * B_sh) := by gcongr
          _ = 5184 * (1 + 1 / δ) ^ 2 * C_sh_max * ((x ^ δ * x ^ δ) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)) := by
              dsimp only [B_sh]; ring
          _ = 5184 * (1 + 1 / δ) ^ 2 * C_sh_max * x ^ ((8 : ℝ) / 9 + 102 * δ + 150 * δ₀) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; ring
      · positivity
    have hpow1 : x ^ ((8 : ℝ) / 9 + 4 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by have : δ ≤ ε / 1000 := min_le_right _ _; linarith)
    have hpow2 : x ^ ((8 : ℝ) / 9 + 102 * δ + 150 * δ₀) ≤ x ^ ((8 : ℝ) / 9 + ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1
        (by have h1 : δ ≤ ε / 1000 := min_le_right _ _
            have h2 : δ₀ ≤ ε / 2000 := min_le_right _ _
            linarith only [h1, h2, hε.le])
    calc |scsSmoothBoxErr h p|
        ≤ C_sh * x ^ ((8 : ℝ) / 9 + 4 * δ) +
            5184 * (1 + 1 / δ) ^ 2 * C_sh_max * x ^ ((8 : ℝ) / 9 + 102 * δ + 150 * δ₀) :=
          hbox_raw.trans (add_le_add le_rfl hshell_tot)
      _ ≤ C_sh * x ^ ((8 : ℝ) / 9 + ε / 2) +
            5184 * (1 + 1 / δ) ^ 2 * C_sh_max * x ^ ((8 : ℝ) / 9 + ε / 2) :=
          by exact add_le_add (mul_le_mul_of_nonneg_left hpow1 hCsh_pos.le) (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = C_big * x ^ ((8 : ℝ) / 9 + ε / 2) := by dsimp only [C_big]; ring
      _ ≤ C_box * x ^ ((8 : ℝ) / 9 + ε / 2) := by
          gcongr; dsimp only [C_box]; linarith [le_max_left C_big (2048 * X₀ ^ 2)]
  · have hx_lt : x ≤ X₀ := le_of_not_ge hx_big
    have hfin := scsSmoothBoxErr_finite_triv p hx18 hx_lt
    have h1_pow : (1 : ℝ) ≤ x ^ ((8 : ℝ) / 9 + ε / 2) := Real.one_le_rpow hx1 hexp_pos
    calc |scsSmoothBoxErr h p| ≤ 2048 * X₀ ^ 2 := hfin
      _ ≤ C_box := by dsimp only [C_box]; linarith [le_max_right C_big (2048 * X₀ ^ 2)]
      _ ≤ C_box * x ^ ((8 : ℝ) / 9 + ε / 2) := le_mul_of_one_le_right (by positivity) h1_pow

/-- **Part 2 of the frozen theorem (`Bfi47Scs.scs_part2_theorem`)**:
Uniform asymptotic for `∑_{n ≤ x} τ₃(n) d(n + h)` over `1 ≤ h ≤ x^(2/3)` with error `O_ε(x^(8/9 + ε))`! -/
theorem scs_part2_theorem :
    ∃ (c₀ c₁ c₂ c₃ : ℕ → ℝ),
      (∀ h : ℕ, 1 ≤ h → 0 < c₃ h) ∧
      ∀ (ε : ℝ), 0 < ε →
        ∃ C_scs : ℝ, 0 < C_scs ∧
          ∀ (x : ℝ) (h : ℕ),
            2 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
            (let τ₃ : ℕ → ℝ := fun n =>
               ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ);
             |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
               τ₃ n * (((n + h).divisors.card : ℕ) : ℝ) -
              x * (c₃ h * ((Real.log x) ^ 3) + c₂ h * ((Real.log x) ^ 2) +
                   c₁ h * (Real.log x) + c₀ h)| ≤
             C_scs * (x ^ ((8 : ℝ) / 9 + ε))) := by
  refine ⟨scsC0, scsC1, scsC2, scsC3, fun h hh => scsC3_pos hh, fun ε hε => ?_⟩
  set δ : ℝ := min (1 / 100 : ℝ) (ε / 20)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ min (1 / 100) (ε / 20) := le_rfl
  obtain ⟨C_box, hCbox_pos, hbox⟩ := scs_smooth_box_bound (ε := ε) hε
  obtain ⟨C_red, hCred_pos, hred⟩ := scs_smooth_hyperbola_reduction hε hδ hδ_le hCbox_pos hbox
  obtain ⟨C_mt, hCmt_pos, hmt⟩ := scs_hyperbola_main_term_approx (ε := ε) hε
  set M_c : ℝ := ∑ h ∈ Finset.Icc 1 4096, (|scsC3 h| + |scsC2 h| + |scsC1 h| + |scsC0 h|)
  have hMc_nn : 0 ≤ M_c := Finset.sum_nonneg fun _ _ => by positivity
  set C_fin : ℝ := (2 ^ 18) ^ 3 * (2 ^ 18 + 4096) + (2 ^ 18) * (M_c * 18 ^ 3) + 1
  refine ⟨max (C_red + C_mt) C_fin, by positivity, fun x h hx2 hh hh_hi => ?_⟩
  dsimp only
  have htau_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ)) * (((n + h).divisors.card : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ) := rfl
  rw [htau_eq]
  have hx1 : 1 ≤ x := by linarith
  by_cases hx18 : 2 ^ 18 ≤ x
  · have hr := hred x h hx18 hh hh_hi
    have hm := hmt x h hx2 hh hh_hi
    dsimp only at hr hm
    have htri := abs_sub_le
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ))
      (∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (2 * scsMainAP x q h - scsMainAP ((q * ⌊Real.sqrt x⌋₊ : ℕ) : ℝ) q h))
      (x * (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h))
    calc _ ≤ (C_red + C_mt) * x ^ ((8 : ℝ) / 9 + ε) := by linarith
      _ ≤ max (C_red + C_mt) C_fin * x ^ ((8 : ℝ) / 9 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hx_lt : x < 2 ^ 18 := lt_of_not_ge hx18
    have hx_pos : 0 < x := by linarith
    have hh_le_4096 : h ≤ 4096 := by
      have h1 : (h : ℝ) ≤ (2 : ℝ) ^ 12 := by
        calc (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) := hh_hi
          _ ≤ ((2 : ℝ) ^ 18) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow hx_pos.le hx_lt.le (by norm_num)
          _ = (2 : ℝ) ^ ((12 : ℕ) : ℝ) := by
              rw [show (2 : ℝ) ^ (18 : ℕ) = (2 : ℝ) ^ (18 : ℝ) from (Real.rpow_natCast 2 18).symm,
                ← Real.rpow_mul (by norm_num)]
              congr 1; norm_num
          _ = (2 : ℝ) ^ 12 := Real.rpow_natCast 2 12
      exact_mod_cast (h1.trans_eq (by norm_num) : (h : ℝ) ≤ ((4096 : ℕ) : ℝ))
    have hMc_h : |scsC3 h| + |scsC2 h| + |scsC1 h| + |scsC0 h| ≤ M_c :=
      Finset.single_le_sum (f := fun k => |scsC3 k| + |scsC2 k| + |scsC1 k| + |scsC0 k|)
        (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨hh, hh_le_4096⟩)
    have hlog_bd : 0 ≤ Real.log x ∧ Real.log x ≤ 18 := by
      refine ⟨Real.log_nonneg hx1, ?_⟩
      have hx218 : Real.log x ≤ Real.log ((2 : ℝ) ^ 18) := Real.log_le_log hx_pos hx_lt.le
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      calc Real.log x ≤ Real.log ((2 : ℝ) ^ 18) := hx218
        _ = 18 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 18 := by linarith
    have hpoly_bd : |x * (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h)| ≤
        (2 ^ 18) * (M_c * 18 ^ 3) := by
      rw [abs_mul, abs_of_pos hx_pos]
      have h1 : |scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h| ≤
          (|scsC3 h| + |scsC2 h| + |scsC1 h| + |scsC0 h|) * 18 ^ 3 := by
        have hp3 : (Real.log x) ^ 3 ≤ 18 ^ 3 := pow_le_pow_left₀ hlog_bd.1 hlog_bd.2 3
        have hp2 : (Real.log x) ^ 2 ≤ 18 ^ 3 :=
          (pow_le_pow_left₀ hlog_bd.1 hlog_bd.2 2).trans (by norm_num)
        have hp1 : Real.log x ≤ 18 ^ 3 := hlog_bd.2.trans (by norm_num)
        have htri1 := abs_add_le (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x) (scsC0 h)
        have htri2 := abs_add_le (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2) (scsC1 h * Real.log x)
        have htri3 := abs_add_le (scsC3 h * (Real.log x) ^ 3) (scsC2 h * (Real.log x) ^ 2)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlog_bd.1 3)] at htri3
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlog_bd.1 2)] at htri3
        rw [abs_mul, abs_of_nonneg hlog_bd.1] at htri2
        calc |scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h|
            ≤ |scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x| + |scsC0 h| := htri1
          _ ≤ |scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2| + |scsC1 h| * Real.log x + |scsC0 h| := by linarith only [htri2]
          _ ≤ |scsC3 h| * (Real.log x) ^ 3 + |scsC2 h| * (Real.log x) ^ 2 + |scsC1 h| * Real.log x + |scsC0 h| := by linarith only [htri3]
          _ ≤ |scsC3 h| * 18 ^ 3 + |scsC2 h| * 18 ^ 3 + |scsC1 h| * 18 ^ 3 + |scsC0 h| * 18 ^ 3 := by
              have h18_1 : (1 : ℝ) ≤ 18 ^ 3 := by norm_num
              gcongr
              exact le_mul_of_one_le_right (abs_nonneg _) h18_1
          _ = (|scsC3 h| + |scsC2 h| + |scsC1 h| + |scsC0 h|) * 18 ^ 3 := by ring
      exact mul_le_mul hx_lt.le (h1.trans (mul_le_mul_of_nonneg_right hMc_h (by norm_num)))
        (abs_nonneg _) (by positivity)
    have hsum_bd : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)| ≤
        (2 ^ 18) ^ 3 * (2 ^ 18 + 4096) := by
      have hcard_le : ∀ m : ℕ, 1 ≤ m → ((m.divisors.card : ℕ) : ℝ) ≤ (m : ℝ) := fun m hm => by
        exact_mod_cast (Finset.card_le_card (Finset.subset_iff.mpr fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩)).trans
          (by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_rfl])
      have hfl_le : (⌊x⌋₊ : ℝ) ≤ 2 ^ 18 := (Nat.floor_le hx_pos.le).trans hx_lt.le
      have hfl_nat : ⌊x⌋₊ ≤ 2 ^ 18 :=
        (@Nat.cast_le ℝ _ _ _).mp (hfl_le.trans_eq (by norm_num : (2 : ℝ) ^ 18 = ((2 ^ 18 : ℕ) : ℝ)))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
          |scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)| ≤ (2 ^ 18) ^ 2 * (2 ^ 18 + 4096) := fun n hn => by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_le : n ≤ 2 ^ 18 := (Finset.mem_Icc.mp hn).2.trans hfl_nat
        have hnR : (n : ℝ) ≤ 2 ^ 18 := by exact_mod_cast hn_le
        have htau_nn : 0 ≤ scsTau3 n := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have htau_le : scsTau3 n ≤ (2 ^ 18) ^ 2 := by
          unfold scsTau3
          calc ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ)
              ≤ ∑ _d ∈ n.divisors, (n : ℝ) := Finset.sum_le_sum fun d hd => by
                have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
                have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hd)) hd_pos
                exact (hcard_le (n / d) hnd_pos).trans (by exact_mod_cast Nat.div_le_self n d)
            _ = (n.divisors.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (hcard_le n hn1) (Nat.cast_nonneg _)
            _ ≤ (2 ^ 18) ^ 2 := (mul_le_mul hnR hnR (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
        have hdh_le : (((n + h).divisors.card : ℕ) : ℝ) ≤ 2 ^ 18 + 4096 :=
          (hcard_le (n + h) (by omega)).trans (by exact_mod_cast Nat.add_le_add hn_le hh_le_4096)
        rw [abs_of_nonneg (mul_nonneg htau_nn (Nat.cast_nonneg _))]
        exact mul_le_mul htau_le hdh_le (Nat.cast_nonneg _) (by positivity)
      calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)|
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, ((2 ^ 18) ^ 2 * (2 ^ 18 + 4096) : ℝ) := Finset.sum_le_sum hterm
        _ = (⌊x⌋₊ : ℝ) * ((2 ^ 18) ^ 2 * (2 ^ 18 + 4096)) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (2 ^ 18) * ((2 ^ 18) ^ 2 * (2 ^ 18 + 4096)) := mul_le_mul_of_nonneg_right hfl_le (by norm_num)
        _ = (2 ^ 18) ^ 3 * (2 ^ 18 + 4096) := by ring
    have h1_pow : (1 : ℝ) ≤ x ^ ((8 : ℝ) / 9 + ε) := Real.one_le_rpow hx1 (by positivity)
    have htri := abs_sub_le
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) 0
      (x * (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    calc _ ≤ (2 ^ 18) ^ 3 * (2 ^ 18 + 4096) + (2 ^ 18) * (M_c * 18 ^ 3) := htri.trans (add_le_add hsum_bd hpoly_bd)
      _ ≤ C_fin := by dsimp only [C_fin]; linarith only [hMc_nn]
      _ ≤ max (C_red + C_mt) C_fin := le_max_right _ _
      _ ≤ max (C_red + C_mt) C_fin * x ^ ((8 : ℝ) / 9 + ε) := le_mul_of_one_le_right (by positivity) h1_pow

end Bfi47Scs
