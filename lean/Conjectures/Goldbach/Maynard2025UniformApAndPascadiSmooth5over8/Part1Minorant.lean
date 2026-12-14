import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1MinorantL1

/-!
`Part1Minorant`: `L¹` AP-discrepancy estimates for `Leaves_T2_lo`, `Leaves_T2_hi`, combined
`harmanMinorant_L1_apDisc_bound`, Markov exceptional set, and **Part 1 (`part1_theorem`)**!
-/

namespace MaynardPascadi.Part1Minorant

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part1Fund
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Harman
open MaynardPascadi.Part1ModClean
open MaynardPascadi.Part1MinorantChar
open MaynardPascadi.Part1MinorantAp
open MaynardPascadi.Part1MinorantDef
open MaynardPascadi.Part1MinorantMain
open MaynardPascadi.Part1MinorantLoss
open MaynardPascadi.Part1MinorantLower

noncomputable section

/-! ### 5. Components 5 & 6: `L¹` AP-discrepancy for `wT2LoEven` and `wT2LoOdd` -/

set_option maxHeartbeats 600000 in
/-- Generic `L¹` AP-discrepancy bound for `Leaves_T2_lo` Type II sums (handles both Even & Odd!):
`≤ (1 / 16) * x / (Real.log x) ^ (A + 4)`. -/
theorem L1_apDisc_wT2Lo (δ A : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A)
    (parPred : Finset ℕ → Prop)
    (M_of : ℝ → ℝ → ℕ → ℕ → Finset ℕ)
    (hM_of : ∀ x i j, HarmanParamsOk x δ → ∀ m ∈ M_of x δ i j,
      ⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊ ≤ m ∧
      m ≤ ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ (D R : ℕ) (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ),
        CleanModuli x δ A D R D_set R_set a →
        (∑ d ∈ D_set, ∑ r ∈ R_set d,
          |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
              ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
                if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
          (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
  obtain ⟨X_ok, hX_ok, hOK⟩ := eventually_harmanParamsOk δ hδ0 hδ
  obtain ⟨C_g, hC_g, hChar⟩ := grh_char_bound_leaves_lo
  obtain ⟨X_t2, hX_t2, hT2⟩ := part1_type2_box_L1_bound δ A C_g hδ0 hδ hA hC_g
  have hdom1 := eventually_const_log_rpow_le_rpow 32 2 (δ / 10) (by positivity)
  have hdom2 := eventually_const_log_rpow_le_rpow 4 0 (δ / 10) (by positivity)
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      X_ok ≤ x ∧ X_t2 ≤ x ∧
      32 * (Real.log x) ^ (2 : ℝ) ≤ x ^ (δ / 10) ∧
      4 * (Real.log x) ^ (0 : ℝ) ≤ x ^ (δ / 10) :=
    (Filter.eventually_ge_atTop X_ok).and ((Filter.eventually_ge_atTop X_t2).and (hdom1.and hdom2))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₁ 10000, le_max_right _ _, ?_⟩
  intro x hx D R D_set R_set a hc
  obtain ⟨hx_ok, hx_t2, hx_d1, hx_d2⟩ := hX₁ x (le_trans (le_max_left _ _) hx)
  have hp := hOK x hx_ok
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hlog_pos : (0 : ℝ) < Real.log x := by linarith only [hlogx]
  have hx_d1' : 32 * (Real.log x) ^ 2 ≤ x ^ (δ / 10) := by
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx_d1
  have hx_d2' : (4 : ℝ) ≤ x ^ (δ / 10) := by simpa [Real.rpow_zero] using hx_d2
  have hη_pos : 0 < hEta x := by unfold hEta; positivity
  have hη_le1 : hEta x ≤ 1 := by
    unfold hEta; rw [div_le_one (by positivity)]
    have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx]
    nlinarith only [hsq, hlogx]
  have hsplit_ij : (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
            ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
              if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
      ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
            if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
    calc _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
                if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
          rw [apDisc_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [apDisc_sum]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ D_set, ∑ i ∈ Finset.range (hJgrid x), ∑ r ∈ R_set d, ∑ j ∈ Finset.range (hJgrid x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
                if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.range (hJgrid x), ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ j ∈ Finset.range (hJgrid x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
                if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (hJgrid x), ∑ d ∈ D_set, ∑ j ∈ Finset.range (hJgrid x), ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
                if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  refine hsplit_ij.trans ?_
  have hper_ij : ∀ i ∈ Finset.range (hJgrid x), ∀ j ∈ Finset.range (hJgrid x),
      (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_of x δ i j, ∑ s ∈ t2LoNset x δ parPred i j,
            if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
        3 * Real.log x * (x / (Real.log x) ^ (A + 15)) := by
    intro i _ j _
    set M_box := M_of x δ i j
    set N_box := t2LoNset x δ parPred i j
    by_cases hne : M_box.Nonempty ∧ N_box.Nonempty
    · obtain ⟨⟨m₀, hm₀⟩, ⟨s₀, hs₀⟩⟩ := hne
      obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp hs₀
      have hS₀_prop := (Finset.mem_filter.mp hS₀).2
      set N : ℝ := gPt (hYa x δ : ℝ) (hEta x) j
      have hYa_pos : (0 : ℝ) < (hYa x δ : ℝ) := by
        have : 1 ≤ hYa x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
        exact_mod_cast this
      have hN_pos : 0 < N := gPt_pos hYa_pos hη_pos.le j
      have hN_ge_Ya : (hYa x δ : ℝ) ≤ N := by
        calc (hYa x δ : ℝ) = gPt (hYa x δ : ℝ) (hEta x) 0 := by simp [gPt]
          _ ≤ N := gPt_mono hYa_pos.le hη_pos.le (Nat.zero_le j)
      have hN_lt_s0 : N < (subsetProd S₀ : ℝ) := by
        have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S₀ : ℝ) := by
          exact_mod_cast (show gLo (hYa x δ : ℝ) (hEta x) j + 1 ≤ subsetProd S₀ by omega)
        change (⌊N⌋₊ : ℝ) + 1 ≤ (subsetProd S₀ : ℝ) at h1
        linarith only [h1, Nat.lt_floor_add_one N]
      have hN_le_Ylo : N ≤ (hYlo x δ : ℝ) :=
        hN_lt_s0.le.trans (by exact_mod_cast hS₀_prop.2.2.2.1)
      have hN_lo : x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N := by
        have h1 : x ^ ((3 : ℝ) / 7 + 6 * δ) - 1 < (hYa x δ : ℝ) := Nat.sub_one_lt_floor _
        have h2 : (2 : ℝ) * x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) := by
          calc (2 : ℝ) * x ^ ((3 : ℝ) / 7 + 59 / 10 * δ)
              ≤ x ^ (δ / 10) * x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hx_d2']) (by positivity)
            _ = x ^ ((3 : ℝ) / 7 + 6 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        have h3 : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) :=
          Real.one_le_rpow (by linarith only [hx_ok, hX_ok]) (by positivity)
        linarith only [h1, h2, h3, hN_ge_Ya]
      have hN_hi : N ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) := by
        have h1 : (hYlo x δ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := Nat.floor_le (by positivity)
        have h2 : x ^ ((1 : ℝ) / 2 - 5 * δ) ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ0])
        exact hN_le_Ylo.trans (h1.trans h2)
      have hN_bounds : ∀ s ∈ N_box, N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N := fun s hs => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
        have hSp := (Finset.mem_filter.mp hS).2
        refine ⟨?_, ?_⟩
        · have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by
            exact_mod_cast (show gLo (hYa x δ : ℝ) (hEta x) j + 1 ≤ subsetProd S by omega)
          change (⌊N⌋₊ : ℝ) + 1 ≤ (subsetProd S : ℝ) at h1
          linarith only [h1, Nat.lt_floor_add_one N]
        · have h1 : (subsetProd S : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
            (by exact_mod_cast (le_trans hSp.2.2.2.2.2 (min_le_right _ _)) :
              (subsetProd S : ℝ) ≤ (gHi (hYa x δ : ℝ) (hEta x) j : ℝ)).trans
                (Nat.floor_le (gPt_pos hYa_pos hη_pos.le (j + 1)).le)
          have h2 : gPt (hYa x δ : ℝ) (hEta x) (j + 1) = (1 + hEta x) * N := by
            unfold N gPt; rw [pow_succ]; ring
          nlinarith only [h1, h2, hη_le1, hN_pos]
      have hN_rough : ∀ s ∈ N_box, ∀ q ∈ s.primeFactors, harmanZ0 x ≤ q := fun s hs q hq => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
        have hS_sub : S ⊆ hPa x δ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        obtain ⟨hq_pr, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        have hq_mem : q ∈ S := by
          unfold subsetProd at hqd
          have hex : ∀ T : Finset ℕ, q ∣ ∏ p ∈ T, p → ∃ p ∈ T, q ∣ p := fun T => by
            induction T using Finset.induction_on with
            | empty =>
              intro hd; rw [Finset.prod_empty] at hd
              exact absurd (Nat.le_of_dvd Nat.zero_lt_one hd) (by have := hq_pr.two_le; omega)
            | @insert a t ha ih =>
              intro hd; rw [Finset.prod_insert ha] at hd
              rcases hq_pr.dvd_mul.mp hd with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a t, h1⟩
              · obtain ⟨p, hp, hqp⟩ := ih h2
                exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
          obtain ⟨p, hpS, hqp⟩ := hex S hqd
          have hp_pr := (Finset.mem_filter.mp (hS_sub hpS)).2
          have heq := (hp_pr.eq_one_or_self_of_dvd q hqp).resolve_left hq_pr.ne_one
          rwa [heq]
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_sub hq_mem)).1).1
        unfold hZ0 at this; omega
      have hN_char : ∀ f ∈ Finset.Icc 2 ⌊(Real.log x) ^ (8 * A + 60)⌋₊,
          ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
            ‖∑ s ∈ N_box, ψ (s : ZMod f)‖ ≤
              (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (2 * N))) ^ 2 + 1) *
                (2 * N / Real.sqrt (harmanZ0 x : ℝ)) := by
        intro f hf ψ hψ
        have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
        let : NeZero f := ⟨by omega⟩
        set N₂ := min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j)
        have hZ2 : 2 ≤ harmanZ0 x := by have := hp.hZ0_ge; unfold hZ0 at this; omega
        have hZ_le_N2 : harmanZ0 x ≤ N₂ := by
          have h1 : hYa x δ < subsetProd S₀ := hS₀_prop.2.2.1
          have h2 : subsetProd S₀ ≤ N₂ := hS₀_prop.2.2.2.2.2
          have := hp.hZ0_lt_Ya; unfold hZ0 at this; omega
        have hN2_le_2N : (N₂ : ℝ) ≤ 2 * N := by
          have h1 : (N₂ : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
            (by exact_mod_cast min_le_right (hYlo x δ) _ : (N₂ : ℝ) ≤ (gHi (hYa x δ : ℝ) (hEta x) j : ℝ)).trans
              (Nat.floor_le (gPt_pos hYa_pos hη_pos.le (j + 1)).le)
          have h2 : gPt (hYa x δ : ℝ) (hEta x) (j + 1) = (1 + hEta x) * N := by
            unfold N gPt; rw [pow_succ]; ring
          nlinarith only [h1, h2, hη_le1, hN_pos]
        have hbd := hChar f ψ hψ hf2 (hZ0 x) (hYa x δ) (hYb x δ) (hYlo x δ)
          (gLo (hZ0 x : ℝ) (hEta x) i) (min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i))
          (gLo (hYa x δ : ℝ) (hEta x) j) N₂ parPred
          hZ2 hp.hZ0_lt_Ya.le hp.hYa_lt_Ylo.le hZ_le_N2
        refine hbd.trans ?_
        have hN2_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (show 0 < N₂ by omega)
        have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (show 0 < f by omega)
        have hlog_le : Real.log (2 * (f : ℝ) * (N₂ : ℝ)) ≤ Real.log (2 * (f : ℝ) * (2 * N)) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hN2_le_2N (by positivity))
        have hlog_nn : 0 ≤ Real.log (2 * (f : ℝ) * (N₂ : ℝ)) := by
          apply Real.log_nonneg
          have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (show 1 ≤ f by omega)
          have hN2_1 : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast (show 1 ≤ N₂ by omega)
          nlinarith only [hf1, hN2_1]
        have hfac1 : C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (N₂ : ℝ))) ^ 2 + 1 ≤
            C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (2 * N))) ^ 2 + 1 := by
          have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
          have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C_g * (f : ℝ))
          linarith only [this]
        have hfac2 : (N₂ : ℝ) / Real.sqrt (harmanZ0 x : ℝ) ≤ 2 * N / Real.sqrt (harmanZ0 x : ℝ) :=
          div_le_div_of_nonneg_right hN2_le_2N (Real.sqrt_nonneg _)
        exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      -- Lower bound on any `m ∈ M_box` (`≥ x^{1/2 + 5δ} / (8 (log x)^2)`):
      have hm_lower_all : ∀ m ∈ M_box, x ^ ((1 : ℝ) / 2 + 5 * δ) / (8 * (Real.log x) ^ 2) ≤ (m : ℝ) := by
        intro m hm
        have hmB := hM_of x i j hp m hm
        have hNlo_ge : x / (2 * (Real.log x) ^ 2) ≤ (hNlo x : ℝ) := by
          have h1 : x / (Real.log x) ^ 2 - 1 < (hNlo x : ℝ) := Nat.sub_one_lt_floor _
          have h2 : (2 : ℝ) ≤ x / (Real.log x) ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : 2 * (Real.log x) ^ 2 ≤ x ^ (δ / 10) := by linarith only [hx_d1', sq_nonneg (Real.log x)]
            have h4 : x ^ (δ / 10) ≤ x :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ])).trans_eq (Real.rpow_one x)
            linarith only [h3, h4]
          have hhalf : x / (2 * (Real.log x) ^ 2) = (x / (Real.log x) ^ 2) / 2 := by ring
          linarith only [h1, h2, hhalf]
        have hgpt_le : gPt (hYa x δ : ℝ) (hEta x) (j + 1) ≤ 2 * x ^ ((1 : ℝ) / 2 - 5 * δ) := by
          have h1 : gPt (hYa x δ : ℝ) (hEta x) (j + 1) = (1 + hEta x) * N := by
            unfold N gPt; rw [pow_succ]; ring
          have h2 : N ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := hN_le_Ylo.trans (Nat.floor_le (by positivity))
          nlinarith only [h1, h2, hη_le1, hN_pos]
        have h1 : (hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1) - 1 < (m : ℝ) :=
          (Nat.sub_one_lt_floor _).trans_le (by exact_mod_cast hmB.1)
        have hfrac : x ^ ((1 : ℝ) / 2 + 5 * δ) / (4 * (Real.log x) ^ 2) ≤
            (hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1) := by
          calc x ^ ((1 : ℝ) / 2 + 5 * δ) / (4 * (Real.log x) ^ 2)
              = (x ^ ((1 : ℝ) / 2 + 5 * δ) * x ^ ((1 : ℝ) / 2 - 5 * δ) / (2 * (Real.log x) ^ 2)) /
                  (2 * x ^ ((1 : ℝ) / 2 - 5 * δ)) := by
                field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hxpos _).ne']; ring
            _ = (x / (2 * (Real.log x) ^ 2)) / (2 * x ^ ((1 : ℝ) / 2 - 5 * δ)) := by
                rw [← Real.rpow_add hxpos, show ((1 : ℝ) / 2 + 5 * δ) + ((1 : ℝ) / 2 - 5 * δ) = 1 by ring, Real.rpow_one]
            _ ≤ (hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
                div_le_div₀ (by positivity) hNlo_ge (gPt_pos hYa_pos hη_pos.le _) hgpt_le
        have hbig : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) / (8 * (Real.log x) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 : 16 * (Real.log x) ^ 2 ≤ x ^ (δ / 10) := by linarith only [hx_d1', sq_nonneg (Real.log x)]
          have h4 : x ^ (δ / 10) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ0, hδ])
          linarith only [h3, h4]
        have hhalf : x ^ ((1 : ℝ) / 2 + 5 * δ) / (8 * (Real.log x) ^ 2) =
            (x ^ ((1 : ℝ) / 2 + 5 * δ) / (4 * (Real.log x) ^ 2)) / 2 := by ring
        linarith only [h1, hfrac, hbig, hhalf]
      have hM_in : ∀ m ∈ M_box, 1 ≤ m ∧ m ≤ hNhi x := fun m hm => by
        have hmB := hM_of x i j hp m hm
        have hYa1 : (1 : ℝ) ≤ (hYa x δ : ℝ) := by
          exact_mod_cast (show 1 ≤ hYa x δ by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega)
        have hN_ge1 : (1 : ℝ) ≤ N := hYa1.trans hN_ge_Ya
        have hm1 : 1 ≤ m := by
          have hge := hm_lower_all m hm
          have hbig : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) / (8 * (Real.log x) ^ 2) := by
            rw [le_div_iff₀ (by positivity), one_mul]
            have h3 : 8 * (Real.log x) ^ 2 ≤ x ^ (δ / 10) := by linarith only [hx_d1', sq_nonneg (Real.log x)]
            exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ0, hδ]))
          exact_mod_cast (hbig.trans hge)
        exact ⟨hm1, hmB.2.trans (Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) hN_ge1))⟩
      have hM_part := dyadic_biUnion_eq hM_in
      have hM_disj := dyadic_pairwiseDisjoint M_box (Nat.log 2 (hNhi x) + 1)
      have hsum_k : ∀ n : ℕ, (∑ m ∈ M_box, ∑ s ∈ N_box, if m * s = n then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
            ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
              ∑ s ∈ N_box, if m * s = n then (1 : ℝ) else 0 := fun n => by
        conv_lhs => rw [← hM_part]
        rw [Finset.sum_biUnion hM_disj]
      simp_rw [hsum_k]
      have hswap_k : (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
              ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                ∑ s ∈ N_box, if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
          ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), ∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                ∑ s ∈ N_box, if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
        calc _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
                |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                    ∑ s ∈ N_box, if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
              refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
              rw [apDisc_sum]; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ d ∈ D_set, ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), ∑ r ∈ R_set d,
                |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                    ∑ s ∈ N_box, if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      refine hswap_k.trans ?_
      have hper_k : ∀ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
          (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                ∑ s ∈ N_box, if m * s = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
            x / (Real.log x) ^ (A + 15) := by
        intro k _
        set M_sub := M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1))
        by_cases hMne : M_sub.Nonempty
        · obtain ⟨m₁, hm₁⟩ := hMne
          set M : ℝ := (2 : ℝ) ^ k
          have hm₁_M := (Finset.mem_filter.mp hm₁).1
          have hm₁_dy := (Finset.mem_filter.mp hm₁).2
          have hM_lo : x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) ≤ M := by
            have hm1_ge := hm_lower_all m₁ hm₁_M
            have hm1_lt : (m₁ : ℝ) < 2 * M := by
              have h1 : (m₁ : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hm₁_dy.2
              dsimp only [M]; rwa [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h1
            have hM_ge : x ^ ((1 : ℝ) / 2 + 5 * δ) / (16 * (Real.log x) ^ 2) ≤ M := by
              have hhalf : x ^ ((1 : ℝ) / 2 + 5 * δ) / (16 * (Real.log x) ^ 2) =
                  (x ^ ((1 : ℝ) / 2 + 5 * δ) / (8 * (Real.log x) ^ 2)) / 2 := by ring
              linarith only [hm1_ge, hm1_lt, hhalf]
            refine le_trans ?_ hM_ge
            rw [le_div_iff₀ (by positivity)]
            calc x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) * (16 * (Real.log x) ^ 2)
                ≤ x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) * x ^ (δ / 10) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hx_d1', sq_nonneg (Real.log x)]) (by positivity)
              _ = x ^ ((1 : ℝ) / 2 + 5 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          have hMN_le : M * N ≤ 4 * x := by
            have hM_le_m1 : M ≤ (m₁ : ℝ) := by dsimp only [M]; exact_mod_cast hm₁_dy.1
            have hm1_le : (m₁ : ℝ) ≤ (hNhi x : ℝ) / N :=
              (by exact_mod_cast (hM_of x i j hp m₁ hm₁_M).2 : (m₁ : ℝ) ≤ (⌊(hNhi x : ℝ) / N⌋₊ : ℝ)).trans
                (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hN_pos.le))
            calc M * N ≤ (m₁ : ℝ) * N := mul_le_mul_of_nonneg_right hM_le_m1 hN_pos.le
              _ ≤ ((hNhi x : ℝ) / N) * N := mul_le_mul_of_nonneg_right hm1_le hN_pos.le
              _ = (hNhi x : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
              _ ≤ x := Nat.floor_le hxpos.le
              _ ≤ 4 * x := by linarith only [hxpos]
          have hM_bounds : ∀ m ∈ M_sub, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := fun m hm => by
            have hdy := (Finset.mem_filter.mp hm).2
            refine ⟨by dsimp only [M]; exact_mod_cast hdy.1, ?_⟩
            have h1 : (m : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hdy.2
            dsimp only [M]; rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h1
            exact h1.le
          have hMN_max : ∀ m ∈ M_sub, ∀ s ∈ N_box, 1 ≤ m * s ∧ m * s ≤ hNmax x := fun m hm s hs => by
            have hm1' := (hM_in m (Finset.mem_filter.mp hm).1).1
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
            have hs1' : 1 ≤ subsetProd S :=
              subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
            have hmsR : ((m * subsetProd S : ℕ) : ℝ) ≤ (hNmax x : ℝ) := by
              have hm_le : (m : ℝ) ≤ (hNhi x : ℝ) / N :=
                (by exact_mod_cast (hM_of x i j hp m (Finset.mem_filter.mp hm).1).2 :
                  (m : ℝ) ≤ (⌊(hNhi x : ℝ) / N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
              push_cast
              calc (m : ℝ) * (subsetProd S : ℝ) ≤ ((hNhi x : ℝ) / N) * (2 * N) :=
                    mul_le_mul hm_le (hN_bounds (subsetProd S) (Finset.mem_image_of_mem _ hS)).2
                      (Nat.cast_nonneg _) (by positivity)
                _ = 2 * (hNhi x : ℝ) := by field_simp [hN_pos.ne']
                _ ≤ (hNmax x : ℝ) := by unfold hNmax; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (hNhi x)]
            exact ⟨Nat.mul_pos hm1' hs1', by exact_mod_cast hmsR⟩
          rw [abs_sum_eq_norm_signed]
          have hrew_bil : ∀ d r, ((Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_sub, ∑ s ∈ N_box,
              if m * s = n then (1 : ℝ) else 0) (d * r) (a d r) : ℝ) : ℂ) =
              bilApDiscType2 M_sub N_box (fun _ => 1) (fun _ => 1) (d * r) (a d r) :=
            fun d r => apDisc_bil_eq hMN_max (d * r) (a d r)
          simp_rw [hrew_bil]
          exact hT2 x hx_t2 D R M N D_set M_sub N_box R_set a
            (fun d r => if 0 ≤ Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_sub, ∑ s ∈ N_box,
                if m * s = n then (1 : ℝ) else 0) (d * r) (a d r) then 1 else -1)
            hc.hD1 hc.hR1 hc.hD_lo hc.hD_hi hc.hDR_lo hc.hDR_hi
            hM_lo hN_lo hN_hi hMN_le hc.hD_sub hc.hR_sub hc.hD_div hc.hR_div
            (fun d hd r hr => ⟨hc.ha_cop d hd r hr, norm_sign_coeff_le_one _⟩)
            hM_bounds hN_bounds hN_rough hN_char
        · have hemp : M_sub = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMne
          have hzero : ∀ d r, Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_sub, ∑ s ∈ N_box,
              if m * s = n then (1 : ℝ) else 0) d r = 0 := by
            intro d r; rw [hemp]; simp [Part1MinorantDef.apDisc]
          simp_rw [hzero, abs_zero, Finset.sum_const_zero]; positivity
      calc _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), (x / (Real.log x) ^ (A + 15)) :=
            Finset.sum_le_sum hper_k
        _ = ((Nat.log 2 (hNhi x) + 1 : ℕ) : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * Real.log x) * (x / (Real.log x) ^ (A + 15)) :=
            mul_le_mul_of_nonneg_right (natLog2_add_one_le_three_log hp.hx_exp (by omega)) (by positivity)
    · have hzero : ∀ d r, Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box, ∑ s ∈ N_box,
          if m * s = n then (1 : ℝ) else 0) d r = 0 := by
        intro d r
        rcases not_and_or.mp hne with h1 | h2
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; simp [Part1MinorantDef.apDisc]
        · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; simp [Part1MinorantDef.apDisc]
      simp_rw [hzero, abs_zero, Finset.sum_const_zero]; positivity
  calc _ ≤ ∑ _i ∈ Finset.range (hJgrid x), ∑ _j ∈ Finset.range (hJgrid x),
          (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hper_ij i hi j hj
    _ = ((hJgrid x : ℝ) ^ 2) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) := by
        simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((8 * (Real.log x) ^ 4) ^ 2) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hJgrid_le_eight_log4 hp.hx_exp) 2) (by positivity)
    _ ≤ (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
        have hsplit : (Real.log x) ^ (A + 15) = (Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring
        have h11 : (4000 : ℝ) * (Real.log x) ^ 9 ≤ (Real.log x) ^ (11 : ℝ) := by
          rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h2 : (4000 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx]
          calc (4000 : ℝ) * (Real.log x) ^ 9 ≤ (Real.log x) ^ 2 * (Real.log x) ^ 9 :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (Real.log x) ^ 11 := by ring
        rw [hsplit]
        have hL : ((8 * (Real.log x) ^ 4) ^ 2) * (3 * Real.log x * (x / ((Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ)))) =
            (x / (Real.log x) ^ (A + 4)) * (192 * (Real.log x) ^ 9 / (Real.log x) ^ (11 : ℝ)) := by ring
        have hR : (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) = (x / (Real.log x) ^ (A + 4)) * (1 / 16 : ℝ) := by ring
        rw [hL, hR]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith only [h11, pow_nonneg hlog_pos.le 9]

/-! ### 6. Components 7 & 8: `L¹` AP-discrepancy for `wT2HiEven` and `wT2HiOdd` -/

set_option maxHeartbeats 600000 in
/-- Generic `L¹` AP-discrepancy bound for `Leaves_T2_hi` Type II sums (handles both Even & Odd!):
`≤ (1 / 16) * x / (Real.log x) ^ (A + 4)`. -/
theorem L1_apDisc_wT2Hi (δ A : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A)
    (parPred : Finset ℕ → Prop)
    (L_of U_of z_of : ℝ → ℝ → ℕ → ℕ → ℕ)
    (hz_of : ∀ x i j, HarmanParamsOk x δ → hZ0 x ≤ z_of x δ i j)
    (hL_of : ∀ x i j, HarmanParamsOk x δ →
      ⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1)⌋₊ ≤ L_of x δ i j)
    (hU_of : ∀ x i j, HarmanParamsOk x δ →
      U_of x δ i j ≤ ⌊(hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ (D R : ℕ) (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ),
        CleanModuli x δ A D R D_set R_set a →
        (∑ d ∈ D_set, ∑ r ∈ R_set d,
          |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
              ∑ s ∈ t2HiMset x δ parPred i j,
                ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                    (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
                  if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
          (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
  obtain ⟨X_ok, hX_ok, hOK⟩ := eventually_harmanParamsOk δ hδ0 hδ
  obtain ⟨C_g, hC_g, hChar⟩ := grh_char_bound_rough_Icc
  obtain ⟨X_t2, hX_t2, hT2⟩ := part1_type2_box_L1_bound δ A C_g hδ0 hδ hA hC_g
  have hdom1 := eventually_const_log_rpow_le_rpow 32 2 (δ / 10) (by positivity)
  have hdom2 := eventually_const_log_rpow_le_rpow 4 0 (δ / 10) (by positivity)
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      X_ok ≤ x ∧ X_t2 ≤ x ∧
      32 * (Real.log x) ^ (2 : ℝ) ≤ x ^ (δ / 10) ∧
      4 * (Real.log x) ^ (0 : ℝ) ≤ x ^ (δ / 10) :=
    (Filter.eventually_ge_atTop X_ok).and ((Filter.eventually_ge_atTop X_t2).and (hdom1.and hdom2))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₁ 10000, le_max_right _ _, ?_⟩
  intro x hx D R D_set R_set a hc
  obtain ⟨hx_ok, hx_t2, hx_d1, hx_d2⟩ := hX₁ x (le_trans (le_max_left _ _) hx)
  have hp := hOK x hx_ok
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hlog_pos : (0 : ℝ) < Real.log x := by linarith only [hlogx]
  have hx_d1' : 32 * (Real.log x) ^ 2 ≤ x ^ (δ / 10) := by
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx_d1
  have hx_d2' : (4 : ℝ) ≤ x ^ (δ / 10) := by simpa [Real.rpow_zero] using hx_d2
  have hη_pos : 0 < hEta x := by unfold hEta; positivity
  have hη_le1 : hEta x ≤ 1 := by
    unfold hEta; rw [div_le_one (by positivity)]
    have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx]
    nlinarith only [hsq, hlogx]
  have hsplit_ij : (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
            ∑ s ∈ t2HiMset x δ parPred i j,
              ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                  (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
                if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
      ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ t2HiMset x δ parPred i j,
            ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
              if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
    calc _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ t2HiMset x δ parPred i j,
                ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                    (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
                  if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
          rw [apDisc_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [apDisc_sum]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ D_set, ∑ i ∈ Finset.range (hJgrid x), ∑ r ∈ R_set d, ∑ j ∈ Finset.range (hJgrid x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ t2HiMset x δ parPred i j,
                ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                    (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
                  if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.range (hJgrid x), ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ j ∈ Finset.range (hJgrid x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ t2HiMset x δ parPred i j,
                ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                    (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
                  if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (hJgrid x), ∑ d ∈ D_set, ∑ j ∈ Finset.range (hJgrid x), ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ t2HiMset x δ parPred i j,
                ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                    (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
                  if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  refine hsplit_ij.trans ?_
  have hper_ij : ∀ i ∈ Finset.range (hJgrid x), ∀ j ∈ Finset.range (hJgrid x),
      (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ t2HiMset x δ parPred i j,
            ∑ m ∈ (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
                (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p),
              if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
        3 * Real.log x * (x / (Real.log x) ^ (A + 15)) := by
    intro i _ j _
    set M_box := t2HiMset x δ parPred i j
    set N_box := (Finset.Icc (L_of x δ i j) (U_of x δ i j)).filter
      (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p)
    by_cases hne : M_box.Nonempty ∧ N_box.Nonempty
    · obtain ⟨⟨s₀, hs₀⟩, ⟨m₀, hm₀⟩⟩ := hne
      obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp hs₀
      have hS₀_prop := (Finset.mem_filter.mp hS₀).2
      set M : ℝ := gPt (hYhi x δ : ℝ) (hEta x) j
      have hYhi_pos : (0 : ℝ) < (hYhi x δ : ℝ) := by
        have : 1 ≤ hYhi x δ := by
          have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega
        exact_mod_cast this
      have hM_pos : 0 < M := gPt_pos hYhi_pos hη_pos.le j
      have hM_ge_Yhi : (hYhi x δ : ℝ) ≤ M := by
        calc (hYhi x δ : ℝ) = gPt (hYhi x δ : ℝ) (hEta x) 0 := by simp [gPt]
          _ ≤ M := gPt_mono hYhi_pos.le hη_pos.le (Nat.zero_le j)
      have hM_lt_s0 : M < (subsetProd S₀ : ℝ) := by
        have h1 : (gLo (hYhi x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S₀ : ℝ) := by
          exact_mod_cast (show gLo (hYhi x δ : ℝ) (hEta x) j + 1 ≤ subsetProd S₀ by omega)
        change (⌊M⌋₊ : ℝ) + 1 ≤ (subsetProd S₀ : ℝ) at h1
        linarith only [h1, Nat.lt_floor_add_one M]
      have hM_le_Yb : M ≤ (hYb x δ : ℝ) :=
        hM_lt_s0.le.trans (by exact_mod_cast hS₀_prop.2.2.2.1)
      have hM_lo : x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) ≤ M := by
        have h1 : x ^ ((1 : ℝ) / 2 + 5 * δ) - 1 < (hYhi x δ : ℝ) := Nat.sub_one_lt_floor _
        have h2 : (2 : ℝ) * x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) := by
          calc (2 : ℝ) * x ^ ((1 : ℝ) / 2 + 49 / 10 * δ)
              ≤ x ^ (δ / 10) * x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hx_d2']) (by positivity)
            _ = x ^ ((1 : ℝ) / 2 + 5 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        have h3 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) :=
          Real.one_le_rpow (by linarith only [hx_ok, hX_ok]) (by positivity)
        linarith only [h1, h2, h3, hM_ge_Yhi]
      have hM_bounds : ∀ s ∈ M_box, M ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * M := fun s hs => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
        have hSp := (Finset.mem_filter.mp hS).2
        refine ⟨?_, ?_⟩
        · have h1 : (gLo (hYhi x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by
            exact_mod_cast (show gLo (hYhi x δ : ℝ) (hEta x) j + 1 ≤ subsetProd S by omega)
          change (⌊M⌋₊ : ℝ) + 1 ≤ (subsetProd S : ℝ) at h1
          linarith only [h1, Nat.lt_floor_add_one M]
        · have h1 : (subsetProd S : ℝ) ≤ gPt (hYhi x δ : ℝ) (hEta x) (j + 1) :=
            (by exact_mod_cast (le_trans hSp.2.2.2.2.2 (min_le_right _ _)) :
              (subsetProd S : ℝ) ≤ (gHi (hYhi x δ : ℝ) (hEta x) j : ℝ)).trans
                (Nat.floor_le (gPt_pos hYhi_pos hη_pos.le (j + 1)).le)
          have h2 : gPt (hYhi x δ : ℝ) (hEta x) (j + 1) = (1 + hEta x) * M := by
            unfold M gPt; rw [pow_succ]; ring
          nlinarith only [h1, h2, hη_le1, hM_pos]
      -- Dyadic split of `N_box`:
      have hN_in : ∀ m ∈ N_box, 1 ≤ m ∧ m ≤ hNhi x := fun m hm => by
        obtain ⟨hmI, hm2, _⟩ := Finset.mem_filter.mp hm
        have hYhi1 : (1 : ℝ) ≤ (hYhi x δ : ℝ) := by
          exact_mod_cast (show 1 ≤ hYhi x δ by
            have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega)
        have hM_ge1 : (1 : ℝ) ≤ M := hYhi1.trans hM_ge_Yhi
        have hm_le : m ≤ hNhi x := ((Finset.mem_Icc.mp hmI).2.trans (hU_of x i j hp)).trans
          (Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) hM_ge1))
        exact ⟨by omega, hm_le⟩
      have hN_part := dyadic_biUnion_eq hN_in
      have hN_disj := dyadic_pairwiseDisjoint N_box (Nat.log 2 (hNhi x) + 1)
      have hsum_k : ∀ n : ℕ, (∑ s ∈ M_box, ∑ m ∈ N_box, if s * m = n then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
            ∑ s ∈ M_box, ∑ m ∈ N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
              if s * m = n then (1 : ℝ) else 0 := fun n => by
        trans (∑ s ∈ M_box, ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
          ∑ m ∈ N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)), if s * m = n then (1 : ℝ) else 0)
        · refine Finset.sum_congr rfl fun s _ => ?_
          conv_lhs => rw [← hN_part]
          rw [Finset.sum_biUnion hN_disj]
        · exact Finset.sum_comm
      simp_rw [hsum_k]
      have hswap_k : (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
              ∑ s ∈ M_box, ∑ m ∈ N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
          ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), ∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box,
                ∑ m ∈ N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                  if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
        calc _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
                |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box,
                    ∑ m ∈ N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                      if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
              refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
              rw [apDisc_sum]; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ d ∈ D_set, ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), ∑ r ∈ R_set d,
                |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box,
                    ∑ m ∈ N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                      if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)| :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      refine hswap_k.trans ?_
      have hper_k : ∀ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
          (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box,
                ∑ m ∈ N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                  if s * m = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
            x / (Real.log x) ^ (A + 15) := by
        intro k _
        set N_sub := N_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1))
        by_cases hNne : N_sub.Nonempty
        · obtain ⟨m₁, hm₁⟩ := hNne
          set N : ℝ := (2 : ℝ) ^ k
          have hm₁_N := (Finset.mem_filter.mp hm₁).1
          have hm₁_dy := (Finset.mem_filter.mp hm₁).2
          obtain ⟨hm₁I, hm₁_2, hm₁_pf⟩ := Finset.mem_filter.mp hm₁_N
          have hm₁_B := Finset.mem_Icc.mp hm₁I
          -- Lower bound `x^{3/7 + 59/10 * δ} ≤ N`:
          have hN_lo : x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N := by
            have hNlo_ge : x / (2 * (Real.log x) ^ 2) ≤ (hNlo x : ℝ) := by
              have h1 : x / (Real.log x) ^ 2 - 1 < (hNlo x : ℝ) := Nat.sub_one_lt_floor _
              have h2 : (2 : ℝ) ≤ x / (Real.log x) ^ 2 := by
                rw [le_div_iff₀ (by positivity)]
                have h3 : 2 * (Real.log x) ^ 2 ≤ x ^ (δ / 10) := by linarith only [hx_d1', sq_nonneg (Real.log x)]
                have h4 : x ^ (δ / 10) ≤ x :=
                  (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ])).trans_eq (Real.rpow_one x)
                linarith only [h3, h4]
              have hhalf : x / (2 * (Real.log x) ^ 2) = (x / (Real.log x) ^ 2) / 2 := by ring
              linarith only [h1, h2, hhalf]
            have hgpt_le : gPt (hYhi x δ : ℝ) (hEta x) (j + 1) ≤ 2 * x ^ ((4 : ℝ) / 7 - 6 * δ) := by
              have h1 : gPt (hYhi x δ : ℝ) (hEta x) (j + 1) = (1 + hEta x) * M := by
                unfold M gPt; rw [pow_succ]; ring
              have h2 : M ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := hM_le_Yb.trans (Nat.floor_le (by positivity))
              nlinarith only [h1, h2, hη_le1, hM_pos]
            have hm1_ge : x ^ ((3 : ℝ) / 7 + 6 * δ) / (8 * (Real.log x) ^ 2) ≤ (m₁ : ℝ) := by
              have h1 : (hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1) - 1 < (m₁ : ℝ) :=
                (Nat.sub_one_lt_floor _).trans_le (by exact_mod_cast ((hL_of x i j hp).trans hm₁_B.1))
              have hfrac : x ^ ((3 : ℝ) / 7 + 6 * δ) / (4 * (Real.log x) ^ 2) ≤
                  (hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1) := by
                calc x ^ ((3 : ℝ) / 7 + 6 * δ) / (4 * (Real.log x) ^ 2)
                    = (x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((4 : ℝ) / 7 - 6 * δ) / (2 * (Real.log x) ^ 2)) /
                        (2 * x ^ ((4 : ℝ) / 7 - 6 * δ)) := by
                      field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hxpos _).ne']; ring
                  _ = (x / (2 * (Real.log x) ^ 2)) / (2 * x ^ ((4 : ℝ) / 7 - 6 * δ)) := by
                      rw [← Real.rpow_add hxpos, show ((3 : ℝ) / 7 + 6 * δ) + ((4 : ℝ) / 7 - 6 * δ) = 1 by ring, Real.rpow_one]
                  _ ≤ (hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1) :=
                      div_le_div₀ (by positivity) hNlo_ge (gPt_pos hYhi_pos hη_pos.le _) hgpt_le
              have hbig : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) / (8 * (Real.log x) ^ 2) := by
                rw [le_div_iff₀ (by positivity)]
                have h3 : 16 * (Real.log x) ^ 2 ≤ x ^ (δ / 10) := by linarith only [hx_d1', sq_nonneg (Real.log x)]
                have h4 : x ^ (δ / 10) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ0, hδ])
                linarith only [h3, h4]
              have hhalf : x ^ ((3 : ℝ) / 7 + 6 * δ) / (8 * (Real.log x) ^ 2) =
                  (x ^ ((3 : ℝ) / 7 + 6 * δ) / (4 * (Real.log x) ^ 2)) / 2 := by ring
              linarith only [h1, hfrac, hbig, hhalf]
            have hm1_lt : (m₁ : ℝ) < 2 * N := by
              have h1 : (m₁ : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hm₁_dy.2
              dsimp only [N]; rwa [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h1
            have hN_ge : x ^ ((3 : ℝ) / 7 + 6 * δ) / (16 * (Real.log x) ^ 2) ≤ N := by
              have hhalf : x ^ ((3 : ℝ) / 7 + 6 * δ) / (16 * (Real.log x) ^ 2) =
                  (x ^ ((3 : ℝ) / 7 + 6 * δ) / (8 * (Real.log x) ^ 2)) / 2 := by ring
              linarith only [hm1_ge, hm1_lt, hhalf]
            refine le_trans ?_ hN_ge
            rw [le_div_iff₀ (by positivity)]
            calc x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) * (16 * (Real.log x) ^ 2)
                ≤ x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) * x ^ (δ / 10) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hx_d1', sq_nonneg (Real.log x)]) (by positivity)
              _ = x ^ ((3 : ℝ) / 7 + 6 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          -- Upper bound `N ≤ x^{1/2 - 49/10 * δ}`:
          have hN_hi : N ≤ x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) := by
            have hN_le_m1 : N ≤ (m₁ : ℝ) := by dsimp only [N]; exact_mod_cast hm₁_dy.1
            have hm1_le : (m₁ : ℝ) ≤ (hNhi x : ℝ) / M :=
              (by exact_mod_cast (hm₁_B.2.trans (hU_of x i j hp)) :
                (m₁ : ℝ) ≤ (⌊(hNhi x : ℝ) / M⌋₊ : ℝ)).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hM_pos.le))
            have hM_ge_half : x ^ ((1 : ℝ) / 2 + 5 * δ) / 2 ≤ M := by
              have h1 : x ^ ((1 : ℝ) / 2 + 5 * δ) - 1 < (hYhi x δ : ℝ) := Nat.sub_one_lt_floor _
              have h2 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) :=
                hx_d2'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ0, hδ]))
              linarith only [h1, h2, hM_ge_Yhi]
            calc N ≤ (hNhi x : ℝ) / M := hN_le_m1.trans hm1_le
              _ ≤ x / (x ^ ((1 : ℝ) / 2 + 5 * δ) / 2) :=
                  div_le_div₀ hxpos.le (Nat.floor_le hxpos.le) (by positivity) hM_ge_half
              _ = (x ^ ((1 : ℝ) / 2 - 5 * δ) * x ^ ((1 : ℝ) / 2 + 5 * δ)) / (x ^ ((1 : ℝ) / 2 + 5 * δ) / 2) := by
                  rw [← Real.rpow_add hxpos, show ((1 : ℝ) / 2 - 5 * δ) + ((1 : ℝ) / 2 + 5 * δ) = 1 by ring, Real.rpow_one]
              _ = 2 * x ^ ((1 : ℝ) / 2 - 5 * δ) := by
                  field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
              _ ≤ x ^ (δ / 10) * x ^ ((1 : ℝ) / 2 - 5 * δ) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hx_d2']) (by positivity)
              _ = x ^ ((1 : ℝ) / 2 - 49 / 10 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          have hMN_le : M * N ≤ 4 * x := by
            have hN_le_m1 : N ≤ (m₁ : ℝ) := by dsimp only [N]; exact_mod_cast hm₁_dy.1
            have hm1_le : (m₁ : ℝ) ≤ (hNhi x : ℝ) / M :=
              (by exact_mod_cast (hm₁_B.2.trans (hU_of x i j hp)) :
                (m₁ : ℝ) ≤ (⌊(hNhi x : ℝ) / M⌋₊ : ℝ)).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hM_pos.le))
            calc M * N ≤ M * ((hNhi x : ℝ) / M) := mul_le_mul_of_nonneg_left (hN_le_m1.trans hm1_le) hM_pos.le
              _ = (hNhi x : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
              _ ≤ x := Nat.floor_le hxpos.le
              _ ≤ 4 * x := by linarith only [hxpos]
          have hN_bounds : ∀ m ∈ N_sub, N ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N := fun m hm => by
            have hdy := (Finset.mem_filter.mp hm).2
            refine ⟨by dsimp only [N]; exact_mod_cast hdy.1, ?_⟩
            have h1 : (m : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hdy.2
            dsimp only [N]; rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h1
            exact h1.le
          have hN_rough : ∀ m ∈ N_sub, ∀ p ∈ m.primeFactors, harmanZ0 x ≤ p := fun m hm p hp' => by
            have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2 p hp'
            have hge := hz_of x i j hp
            unfold hZ0 at hge; omega
          have hN_char : ∀ f ∈ Finset.Icc 2 ⌊(Real.log x) ^ (8 * A + 60)⌋₊,
              ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
                ‖∑ m ∈ N_sub, ψ (m : ZMod f)‖ ≤
                  (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (2 * N))) ^ 2 + 1) *
                    (2 * N / Real.sqrt (harmanZ0 x : ℝ)) := by
            intro f hf ψ hψ
            have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
            let : NeZero f := ⟨by omega⟩
            set N₁ := max (L_of x δ i j) (2 ^ k) - 1
            set N₂ := min (U_of x δ i j) (2 ^ (k + 1) - 1)
            have hNsub_eq : N_sub = (Finset.Icc (N₁ + 1) N₂).filter
                (fun m => 2 ≤ m ∧ ∀ p ∈ m.primeFactors, z_of x δ i j < p) := by
              ext m; simp only [N_sub, N_box, Finset.mem_filter, Finset.mem_Icc]
              have h2k1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
              have hN1_eq : N₁ + 1 = max (L_of x δ i j) (2 ^ k) := by dsimp only [N₁]; omega
              rw [hN1_eq]
              constructor
              · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩; exact ⟨⟨by omega, by omega⟩, h3, h4⟩
              · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨by omega, by omega⟩, h3, h4⟩, by omega, by omega⟩
            rw [hNsub_eq]
            have hZ2 : 2 ≤ harmanZ0 x := by have := hp.hZ0_ge; unfold hZ0 at this; omega
            have hZ_le_z : harmanZ0 x ≤ z_of x δ i j := hz_of x i j hp
            have hz_le_N2 : z_of x δ i j ≤ N₂ := by
              have hpf_ne : m₁.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
              obtain ⟨p, hp_mem⟩ := hpf_ne
              have hp_gt : z_of x δ i j < p := hm₁_pf p hp_mem
              have hp_le_m1 : p ≤ m₁ := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp_mem).2.1
              have hm1_le_N2 : m₁ ≤ N₂ := by dsimp only [N₂]; omega
              omega
            have hN2_le_2N : (N₂ : ℝ) ≤ 2 * N := by
              have h1 : N₂ ≤ 2 ^ (k + 1) := (min_le_right _ _).trans (Nat.sub_le _ _)
              have h2 : (N₂ : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
              dsimp only [N]; rwa [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h2
            refine (hChar f ψ hψ hf2 (harmanZ0 x) (z_of x δ i j) N₁ N₂ hZ2 hZ_le_z hz_le_N2).trans ?_
            have hN2_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (show 0 < N₂ by omega)
            have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (show 0 < f by omega)
            have hlog_le : Real.log (2 * (f : ℝ) * (N₂ : ℝ)) ≤ Real.log (2 * (f : ℝ) * (2 * N)) :=
              Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hN2_le_2N (by positivity))
            have hlog_nn : 0 ≤ Real.log (2 * (f : ℝ) * (N₂ : ℝ)) := by
              apply Real.log_nonneg
              have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (show 1 ≤ f by omega)
              have hN2_1 : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast (show 1 ≤ N₂ by omega)
              nlinarith only [hf1, hN2_1]
            have hfac1 : C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (N₂ : ℝ))) ^ 2 + 1 ≤
                C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (2 * N))) ^ 2 + 1 := by
              have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
              have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C_g * (f : ℝ))
              linarith only [this]
            have hfac2 : (N₂ : ℝ) / Real.sqrt (harmanZ0 x : ℝ) ≤ 2 * N / Real.sqrt (harmanZ0 x : ℝ) :=
              div_le_div_of_nonneg_right hN2_le_2N (Real.sqrt_nonneg _)
            exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
          have hMN_max : ∀ s ∈ M_box, ∀ m ∈ N_sub, 1 ≤ s * m ∧ s * m ≤ hNmax x := fun s hs m hm => by
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
            have hs1' : 1 ≤ subsetProd S :=
              subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
            have hm1' := (hN_in m (Finset.mem_filter.mp hm).1).1
            have hsmR : ((subsetProd S * m : ℕ) : ℝ) ≤ (hNmax x : ℝ) := by
              have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
              have hm_le : (m : ℝ) ≤ (hNhi x : ℝ) / M :=
                (by exact_mod_cast (hmI.2.trans (hU_of x i j hp)) :
                  (m : ℝ) ≤ (⌊(hNhi x : ℝ) / M⌋₊ : ℝ)).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hM_pos.le))
              push_cast
              calc (subsetProd S : ℝ) * (m : ℝ) ≤ (2 * M) * ((hNhi x : ℝ) / M) :=
                    mul_le_mul (hM_bounds (subsetProd S) (Finset.mem_image_of_mem _ hS)).2 hm_le
                      (Nat.cast_nonneg _) (by positivity)
                _ = 2 * (hNhi x : ℝ) := by field_simp [hM_pos.ne']
                _ ≤ (hNmax x : ℝ) := by unfold hNmax; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (hNhi x)]
            exact ⟨Nat.mul_pos hs1' hm1', by exact_mod_cast hsmR⟩
          rw [abs_sum_eq_norm_signed]
          have hrew_bil : ∀ d r, ((Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box, ∑ m ∈ N_sub,
              if s * m = n then (1 : ℝ) else 0) (d * r) (a d r) : ℝ) : ℂ) =
              bilApDiscType2 M_box N_sub (fun _ => 1) (fun _ => 1) (d * r) (a d r) :=
            fun d r => apDisc_bil_eq hMN_max (d * r) (a d r)
          simp_rw [hrew_bil]
          exact hT2 x hx_t2 D R M N D_set M_box N_sub R_set a
            (fun d r => if 0 ≤ Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box, ∑ m ∈ N_sub,
                if s * m = n then (1 : ℝ) else 0) (d * r) (a d r) then 1 else -1)
            hc.hD1 hc.hR1 hc.hD_lo hc.hD_hi hc.hDR_lo hc.hDR_hi
            hM_lo hN_lo hN_hi hMN_le hc.hD_sub hc.hR_sub hc.hD_div hc.hR_div
            (fun d hd r hr => ⟨hc.ha_cop d hd r hr, norm_sign_coeff_le_one _⟩)
            hM_bounds hN_bounds hN_rough hN_char
        · have hemp : N_sub = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNne
          have hzero : ∀ d r, Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box, ∑ m ∈ N_sub,
              if s * m = n then (1 : ℝ) else 0) d r = 0 := by
            intro d r; rw [hemp]; simp [Part1MinorantDef.apDisc]
          simp_rw [hzero, abs_zero, Finset.sum_const_zero]; positivity
      calc _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), (x / (Real.log x) ^ (A + 15)) :=
            Finset.sum_le_sum hper_k
        _ = ((Nat.log 2 (hNhi x) + 1 : ℕ) : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * Real.log x) * (x / (Real.log x) ^ (A + 15)) :=
            mul_le_mul_of_nonneg_right (natLog2_add_one_le_three_log hp.hx_exp (by omega)) (by positivity)
    · have hzero : ∀ d r, Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ s ∈ M_box, ∑ m ∈ N_box,
          if s * m = n then (1 : ℝ) else 0) d r = 0 := by
        intro d r
        rcases not_and_or.mp hne with h1 | h2
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; simp [Part1MinorantDef.apDisc]
        · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; simp [Part1MinorantDef.apDisc]
      simp_rw [hzero, abs_zero, Finset.sum_const_zero]; positivity
  calc _ ≤ ∑ _i ∈ Finset.range (hJgrid x), ∑ _j ∈ Finset.range (hJgrid x),
          (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hper_ij i hi j hj
    _ = ((hJgrid x : ℝ) ^ 2) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) := by
        simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((8 * (Real.log x) ^ 4) ^ 2) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hJgrid_le_eight_log4 hp.hx_exp) 2) (by positivity)
    _ ≤ (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
        have hsplit : (Real.log x) ^ (A + 15) = (Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring
        have h11 : (4000 : ℝ) * (Real.log x) ^ 9 ≤ (Real.log x) ^ (11 : ℝ) := by
          rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h2 : (4000 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx]
          calc (4000 : ℝ) * (Real.log x) ^ 9 ≤ (Real.log x) ^ 2 * (Real.log x) ^ 9 :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (Real.log x) ^ 11 := by ring
        rw [hsplit]
        have hL : ((8 * (Real.log x) ^ 4) ^ 2) * (3 * Real.log x * (x / ((Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ)))) =
            (x / (Real.log x) ^ (A + 4)) * (192 * (Real.log x) ^ 9 / (Real.log x) ^ (11 : ℝ)) := by ring
        have hR : (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) = (x / (Real.log x) ^ (A + 4)) * (1 / 16 : ℝ) := by ring
        rw [hL, hR]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith only [h11, pow_nonneg hlog_pos.le 9]

/-! ### 7. Combined `L¹` AP-discrepancy bound for `harmanMinorant` -/

/-- Complete `L¹` AP-discrepancy estimate for `harmanMinorant x δ` over clean dyadic `(D, R)`:
`∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) (d * r) (a d r)| ≤ x / (log x)^{A + 4}`! -/
theorem harmanMinorant_L1_apDisc_bound (δ A : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ (D R : ℕ) (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ),
        CleanModuli x δ A D R D_set R_set a →
        (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) (d * r) (a d r)|) ≤
          x / (Real.log x) ^ (A + 4) := by
  obtain ⟨X1, hX1, hB1⟩ := L1_apDisc_wUnf δ A hδ0 hδ hA
  obtain ⟨X2, hX2, hB2⟩ := L1_apDisc_wStep1T2 δ A hδ0 hδ hA
  obtain ⟨X3, hX3, hB3⟩ := L1_apDisc_wGapSmooth δ A hδ0 hδ hA pStep1Gap fun x hp => by
    intro p hp'; obtain ⟨hpI, _⟩ := Finset.mem_filter.mp hp'
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, (Finset.mem_Icc.mp hpI).2.trans hp.hsqrt_lt_Yhi.le⟩
  obtain ⟨X4, hX4, hB4⟩ := L1_apDisc_wGapSmooth δ A hδ0 hδ hA pGapOdd fun x hp => by
    intro p hp'; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp'
    have hSp := (Finset.mem_filter.mp hS).2
    exact Finset.mem_Icc.mpr ⟨by omega, hSp.2.2⟩
  obtain ⟨X5, hX5, hB5⟩ := L1_apDisc_wT2Lo δ A hδ0 hδ hA (fun T => Odd T.card) t2LoMsetEven fun x i j hp m hm => by
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hYa_pos : (0 : ℝ) < (hYa x δ : ℝ) := by
      have : 1 ≤ hYa x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
      exact_mod_cast this
    have hη_nn : 0 ≤ hEta x := by
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
      have hlog_pos : 0 < Real.log x :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100000) ((Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp)
      unfold hEta; positivity
    have hmono := gPt_mono hYa_pos.le hη_nn (Nat.le_succ j)
    have h1 : ⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊ ≤
        ⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (gPt_pos hYa_pos hη_nn j) hmono)
    have h2 : ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊ ≤
        ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (gPt_pos hYa_pos hη_nn j) hmono)
    exact ⟨by omega, hmI.2.trans h2⟩
  obtain ⟨X6, hX6, hB6⟩ := L1_apDisc_wT2Lo δ A hδ0 hδ hA (fun T => Even T.card) t2LoMsetOdd fun x i j hp m hm =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  obtain ⟨X7, hX7, hB7⟩ := L1_apDisc_wT2Hi δ A hδ0 hδ hA (fun T => Odd T.card)
    (fun x δ _ j => ⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊ + 1)
    (fun x δ _ j => ⌊(hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1)⌋₊)
    (fun x δ i _ => min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i))
    (fun x i _ hp => by
      refine le_min hp.hZ0_lt_Ya.le ?_
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
      have hlog_pos : 0 < Real.log x :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100000) ((Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp)
      have hη_nn : 0 ≤ hEta x := by unfold hEta; positivity
      have h1 : (hZ0 x : ℝ) ≤ gPt (hZ0 x : ℝ) (hEta x) (i + 1) := by
        calc (hZ0 x : ℝ) = gPt (hZ0 x : ℝ) (hEta x) 0 := by simp [gPt]
          _ ≤ _ := gPt_mono (Nat.cast_nonneg _) hη_nn (Nat.zero_le _)
      exact Nat.le_floor h1)
    (fun x _ j hp => by
      have hYhi_pos : (0 : ℝ) < (hYhi x δ : ℝ) := by
        have : 1 ≤ hYhi x δ := by
          have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega
        exact_mod_cast this
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
      have hlog_pos : 0 < Real.log x :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100000) ((Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp)
      have hη_nn : 0 ≤ hEta x := by unfold hEta; positivity
      have h1 := Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg (hNlo x))
        (gPt_pos hYhi_pos hη_nn j) (gPt_mono hYhi_pos.le hη_nn (Nat.le_succ j)))
      exact h1.trans (Nat.le_succ _))
    (fun x _ j hp => by
      have hYhi_pos : (0 : ℝ) < (hYhi x δ : ℝ) := by
        have : 1 ≤ hYhi x δ := by
          have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega
        exact_mod_cast this
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
      have hlog_pos : 0 < Real.log x :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100000) ((Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp)
      have hη_nn : 0 ≤ hEta x := by unfold hEta; positivity
      exact Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg (hNhi x))
        (gPt_pos hYhi_pos hη_nn j) (gPt_mono hYhi_pos.le hη_nn (Nat.le_succ j))))
  obtain ⟨X8, hX8, hB8⟩ := L1_apDisc_wT2Hi δ A hδ0 hδ hA (fun T => Even T.card)
    (fun x δ _ j => max 2 ⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) (j + 1)⌋₊)
    (fun x δ _ j => ⌊(hNhi x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊)
    (fun x δ i _ => gLo (hZ0 x : ℝ) (hEta x) i)
    (fun x i _ hp => by
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
      have hlog_pos : 0 < Real.log x :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100000) ((Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp)
      have hη_nn : 0 ≤ hEta x := by unfold hEta; positivity
      have h1 : (hZ0 x : ℝ) ≤ gPt (hZ0 x : ℝ) (hEta x) i := by
        calc (hZ0 x : ℝ) = gPt (hZ0 x : ℝ) (hEta x) 0 := by simp [gPt]
          _ ≤ _ := gPt_mono (Nat.cast_nonneg _) hη_nn (Nat.zero_le _)
      exact Nat.le_floor h1)
    (fun _ _ _ _ => le_max_right 2 _)
    (fun _ _ _ _ => le_refl _)
  set X_all := max (max (max X1 X2) (max X3 X4)) (max (max X5 X6) (max X7 X8))
  refine ⟨X_all, le_trans hX1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx D R D_set R_set a hc
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx4 : X4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx5 : X5 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx6 : X6 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx7 : X7 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx8 : X8 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have h1 := hB1 x hx1 D R D_set R_set a hc
  have h2 := hB2 x hx2 D R D_set R_set a hc
  have h3 := hB3 x hx3 D R D_set R_set a hc
  have h4 := hB4 x hx4 D R D_set R_set a hc
  have h5 := hB5 x hx5 D R D_set R_set a hc
  have h6 := hB6 x hx6 D R D_set R_set a hc
  have h7 := hB7 x hx7 D R D_set R_set a hc
  have h8 := hB8 x hx8 D R D_set R_set a hc
  -- Pointwise triangle inequality on `Part1MinorantDef.apDisc (harmanMinorant)`:
  have htri : ∀ d r,
      |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) (d * r) (a d r)| ≤
        |Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) (d * r) (a d r)| +
        |Part1MinorantDef.apDisc (hNmax x) (wStep1T2 x δ) (d * r) (a d r)| +
        |Part1MinorantDef.apDisc (hNmax x) (wGapSmooth x δ (pStep1Gap x δ)) (d * r) (a d r)| +
        |Part1MinorantDef.apDisc (hNmax x) (wGapSmooth x δ (pGapOdd x δ)) (d * r) (a d r)| +
        |Part1MinorantDef.apDisc (hNmax x) (wT2LoEven x δ) (d * r) (a d r)| +
        |Part1MinorantDef.apDisc (hNmax x) (wT2LoOdd x δ) (d * r) (a d r)| +
        |Part1MinorantDef.apDisc (hNmax x) (wT2HiEven x δ) (d * r) (a d r)| +
        |Part1MinorantDef.apDisc (hNmax x) (wT2HiOdd x δ) (d * r) (a d r)| := by
    intro d r
    have heq : Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) (d * r) (a d r) =
        Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) (d * r) (a d r) -
        Part1MinorantDef.apDisc (hNmax x) (wStep1T2 x δ) (d * r) (a d r) -
        Part1MinorantDef.apDisc (hNmax x) (wGapSmooth x δ (pStep1Gap x δ)) (d * r) (a d r) -
        Part1MinorantDef.apDisc (hNmax x) (wGapSmooth x δ (pGapOdd x δ)) (d * r) (a d r) +
        Part1MinorantDef.apDisc (hNmax x) (wT2LoEven x δ) (d * r) (a d r) -
        Part1MinorantDef.apDisc (hNmax x) (wT2LoOdd x δ) (d * r) (a d r) +
        Part1MinorantDef.apDisc (hNmax x) (wT2HiEven x δ) (d * r) (a d r) -
        Part1MinorantDef.apDisc (hNmax x) (wT2HiOdd x δ) (d * r) (a d r) := by
      unfold harmanMinorant
      simp only [apDisc_sub, apDisc_add]
    rw [heq]
    have hle : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ,
        |a₁ - a₂ - a₃ - a₄ + a₅ - a₆ + a₇ - a₈| ≤
          |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| := fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => by
      have ha : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v => abs_sub u v
      have hb : ∀ u v : ℝ, |u + v| ≤ |u| + |v| := fun u v => abs_add_le u v
      linarith only [ha (a₁ - a₂ - a₃ - a₄ + a₅ - a₆ + a₇) a₈,
        hb (a₁ - a₂ - a₃ - a₄ + a₅ - a₆) a₇,
        ha (a₁ - a₂ - a₃ - a₄ + a₅) a₆,
        hb (a₁ - a₂ - a₃ - a₄) a₅,
        ha (a₁ - a₂ - a₃) a₄,
        ha (a₁ - a₂) a₃,
        ha a₁ a₂]
    exact hle _ _ _ _ _ _ _ _
  have hsum_le : (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) (d * r) (a d r)|) ≤
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) (d * r) (a d r)|) +
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wStep1T2 x δ) (d * r) (a d r)|) +
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wGapSmooth x δ (pStep1Gap x δ)) (d * r) (a d r)|) +
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wGapSmooth x δ (pGapOdd x δ)) (d * r) (a d r)|) +
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2LoEven x δ) (d * r) (a d r)|) +
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2LoOdd x δ) (d * r) (a d r)|) +
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2HiEven x δ) (d * r) (a d r)|) +
      (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2HiOdd x δ) (d * r) (a d r)|) := by
    refine (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => htri d r).trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
  have h5' : (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2LoEven x δ) (d * r) (a d r)|) ≤
      (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := h5
  have h6' : (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2LoOdd x δ) (d * r) (a d r)|) ≤
      (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := h6
  have h7' : (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2HiEven x δ) (d * r) (a d r)|) ≤
      (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := h7
  have h8' : (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wT2HiOdd x δ) (d * r) (a d r)|) ≤
      (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := h8
  have hnn : 0 ≤ x / (Real.log x) ^ (A + 4) := by
    have hx10 : (10000 : ℝ) ≤ x := le_trans hX1 hx1
    have hlogp : 0 < Real.log x := Real.log_pos (by linarith only [hx10])
    positivity
  have h8eq : 8 * ((1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4)) = (1 / 2 : ℝ) * (x / (Real.log x) ^ (A + 4)) := by ring
  have h16eq : (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) = (1 / 16 : ℝ) * (x / (Real.log x) ^ (A + 4)) := by ring
  linarith only [hsum_le, h1, h2, h3, h4, h5', h6', h7', h8', hnn, h8eq, h16eq]

/-! ### 8. Final Pillar 1 Theorem (`part1_theorem`, Maynard 2025 III Corollary 1.4) -/

/-- **Part 1 (Maynard 2025 III Corollary 1.4)**: uniform-in-`a` positive-proportion lower bound
for primes in arithmetic progressions to moduli `q ≤ x^{1/2 + δ}` having a divisor in
`[x^{2/5 + 5δ}, x^{3/7}]`, outside an exceptional set `B` of size `≤ x^{1/2 + δ} / (log x)^A`. -/
theorem part1_theorem :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        ∃ c₀ : ℝ, 0 < c₀ ∧
          ∀ (A : ℝ), 0 < A →
            ∃ x₀ : ℝ, 3 ≤ x₀ ∧
              ∀ (x : ℝ), x₀ ≤ x →
                ∃ B : Finset ℕ,
                  B ⊆ Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊ ∧
                  (B.card : ℝ) ≤ (x ^ (((1 : ℝ) / 2) + δ)) / ((Real.log x) ^ A) ∧
                  ∀ q ∈ Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊,
                    q ∉ B →
                    (∃ d ∈ q.divisors,
                      x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d : ℝ) ∧
                      (d : ℝ) ≤ x ^ ((3 : ℝ) / 7)) →
                    ∀ (a : ℤ), Nat.Coprime (Int.natAbs a) q →
                      c₀ * x / ((Nat.totient q : ℝ) * Real.log x) ≤
                        (((Finset.Icc 1 ⌊x⌋₊).filter
                          (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a)))).card : ℝ) := by
  refine ⟨1e-8, by norm_num, ?_⟩
  intro δ hδ0 hδ
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro A hA
  obtain ⟨X_ok, hX_ok, hOK⟩ := eventually_harmanParamsOk δ hδ0 hδ
  obtain ⟨X_main, hX_main, hMain⟩ := harmanMinorant_main_lower δ hδ0 hδ
  obtain ⟨X_small, hX_small, hSmall⟩ := grh_small_q_prime_lower_of_eps (ε := 2 * δ) (by linarith) (by linarith)
  obtain ⟨X_bad, hX_bad, hBad⟩ := card_bad_moduli_le A hA
  obtain ⟨X_L1, hX_L1, hL1⟩ := harmanMinorant_L1_apDisc_bound δ A hδ0 hδ hA
  set X₀ := max (max (max X_ok X_main) (max X_small X_bad)) (max X_L1 (Real.exp 2000))
  refine ⟨X₀, by
    have h1 : (10000 : ℝ) ≤ X_ok := hX_ok
    have h2 : X_ok ≤ X₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith only [h1, h2], ?_⟩
  intro x hx
  have hx_ok : X_ok ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx_main : X_main ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx_small : X_small ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx_bad : X_bad ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx_L1 : X_L1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hp := hOK x hx_ok
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hlog_pos : (0 : ℝ) < Real.log x := by linarith only [hlogx]
  set Q : ℕ := ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊
  have hQ_le_xpow : (Q : ℝ) ≤ x ^ (((1 : ℝ) / 2) + δ) := Nat.floor_le (by positivity)
  have hQ_le_x : (Q : ℝ) ≤ x := hQ_le_xpow.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ])).trans_eq (Real.rpow_one x))
  have hQ1 : 1 ≤ Q := Nat.le_floor (Real.one_le_rpow (by linarith only [hx_ok, hX_ok]) (by positivity))
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  -- Define `B_bad` (large squareful part or large divisor count) and `B_err` (large minorant discrepancy):
  set GoodMod : ℕ → Prop := fun q =>
    ⌊x ^ (((1 : ℝ) / 2) - 2 * δ)⌋₊ < q ∧ q ≤ Q ∧
    ∃ d₀ ∈ q.divisors, x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d₀ : ℝ) ∧ (d₀ : ℝ) ≤ x ^ ((3 : ℝ) / 7)
  set B_bad : Finset ℕ := (Finset.Icc 1 Q).filter (fun q =>
    (Real.log x) ^ (6 * A + 24) < (powPart q : ℝ) ∨ (Real.log x) ^ (A + 4) < (q.divisors.card : ℝ))
  set B_err : Finset ℕ := (Finset.Icc 1 Q).filter (fun q =>
    q ∉ B_bad ∧ GoodMod q ∧
    ∃ a : ℤ, Nat.Coprime (Int.natAbs a) q ∧
      (1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x) < |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q a|)
  refine ⟨B_bad ∪ B_err, Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_, ?_⟩
  · -- Cardinality bound `(B_bad ∪ B_err).card ≤ x^{1/2 + δ} / (log x)^A`!
    have hBbad_le : (B_bad.card : ℝ) ≤ (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A :=
      hBad x hx_bad Q hQ1 hQ_le_x
    -- Bound `B_err.card ≤ (1 / 4) * Q / (log x)^A` via dyadic `(kD, kR)` decomposition + Markov!
    have hBerr_le : (B_err.card : ℝ) ≤ (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A := by
      -- For each `q ∈ B_err`, select witness `d₀(q)` and worst residue `a_bad(q)`:
      let d0_of : ℕ → ℕ := fun q =>
        if h : ∃ d₀ ∈ q.divisors, x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d₀ : ℝ) ∧ (d₀ : ℝ) ≤ x ^ ((3 : ℝ) / 7)
        then Classical.choose h else 1
      let a_of : ℕ → ℤ := fun q =>
        if h : ∃ a : ℤ, Nat.Coprime (Int.natAbs a) q ∧
            (1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x) < |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q a|
        then Classical.choose h else 1
      let d'_of : ℕ → ℕ := fun q => cleanD q (d0_of q)
      let r'_of : ℕ → ℕ := fun q => cleanR q (d0_of q)
      set K_dy : ℕ := Nat.log 2 Q + 1
      have hmaps : ∀ q ∈ B_err, (Nat.log 2 (d'_of q), Nat.log 2 (r'_of q)) ∈
          Finset.range K_dy ×ˢ Finset.range K_dy := by
        intro q hq
        obtain ⟨hqI, _, hgood, _⟩ := Finset.mem_filter.mp hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqI).2
        have hd0_spec : d0_of q ∈ q.divisors ∧ x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d0_of q : ℝ) ∧
            (d0_of q : ℝ) ≤ x ^ ((3 : ℝ) / 7) := by
          dsimp only [d0_of]; rw [dite_eq_left hgood.2.2]; exact Classical.choose_spec hgood.2.2
        have hpr := cleanD_cleanR_props hq1 (Nat.dvd_of_mem_divisors hd0_spec.1)
        have hd'_le : d'_of q ≤ Q := (Nat.le_of_dvd hq1 ⟨r'_of q, hpr.2.2.1.symm⟩).trans hqQ
        have hr'_le : r'_of q ≤ Q := (Nat.le_of_dvd hq1 ⟨d'_of q, by rw [mul_comm]; exact hpr.2.2.1.symm⟩).trans hqQ
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hd'_le)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hr'_le))⟩
      have hfib : (B_err.card : ℝ) = ∑ p ∈ Finset.range K_dy ×ˢ Finset.range K_dy,
          ((B_err.filter (fun q => (Nat.log 2 (d'_of q), Nat.log 2 (r'_of q)) = p)).card : ℝ) := by
        have hN : B_err.card = ∑ p ∈ Finset.range K_dy ×ˢ Finset.range K_dy,
            (B_err.filter (fun q => (Nat.log 2 (d'_of q), Nat.log 2 (r'_of q)) = p)).card := by
          simpa [Finset.sum_const, smul_eq_mul] using
            (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
        exact_mod_cast hN
      rw [hfib]
      -- Bound each dyadic block `(kD, kR)` by `100 * Q / (log x)^{A + 3}` via `harmanMinorant_L1_apDisc_bound`!
      have hper_pair : ∀ p ∈ Finset.range K_dy ×ˢ Finset.range K_dy,
          ((B_err.filter (fun q => (Nat.log 2 (d'_of q), Nat.log 2 (r'_of q)) = p)).card : ℝ) ≤
            100 * (Q : ℝ) / (Real.log x) ^ (A + 3) := by
        intro ⟨kD, kR⟩ _
        set B_blk := B_err.filter (fun q => (Nat.log 2 (d'_of q), Nat.log 2 (r'_of q)) = (kD, kR))
        by_cases hne : B_blk.Nonempty
        · obtain ⟨q₀, hq₀⟩ := hne
          set D : ℕ := 2 ^ kD
          set R : ℕ := 2 ^ kR
          have hD1 : 1 ≤ D := Nat.one_le_pow kD 2 (by norm_num)
          have hR1 : 1 ≤ R := Nat.one_le_pow kR 2 (by norm_num)
          -- Extract properties of any `q ∈ B_blk`:
          have hblk_props : ∀ q ∈ B_blk,
              1 ≤ q ∧ q ≤ Q ∧ ⌊x ^ (((1 : ℝ) / 2) - 2 * δ)⌋₊ < q ∧
              (powPart q : ℝ) ≤ (Real.log x) ^ (6 * A + 24) ∧
              (q.divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4) ∧
              d'_of q * r'_of q = q ∧ (d'_of q).Coprime (r'_of q) ∧ Squarefree (r'_of q) ∧
              D ≤ d'_of q ∧ d'_of q ≤ 2 * D ∧ R ≤ r'_of q ∧ r'_of q ≤ 2 * R ∧
              x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d'_of q : ℝ) ∧
              (d'_of q : ℝ) ≤ x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24) ∧
              ((d'_of q).divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4) ∧
              ((r'_of q).divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4) ∧
              Nat.Coprime (Int.natAbs (a_of q)) q ∧
              (1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x) < |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q (a_of q)| := by
            intro q hq
            obtain ⟨hqB, hlog_eq⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqI, hnotbad, hgood, ha_ex⟩ := Finset.mem_filter.mp hqB
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
            have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqI).2
            have hnot_or : ¬ ((Real.log x) ^ (6 * A + 24) < (powPart q : ℝ) ∨
                (Real.log x) ^ (A + 4) < (q.divisors.card : ℝ)) :=
              fun hor => hnotbad (Finset.mem_filter.mpr ⟨hqI, hor⟩)
            have hpow_le : (powPart q : ℝ) ≤ (Real.log x) ^ (6 * A + 24) :=
              not_lt.mp (fun h => hnot_or (Or.inl h))
            have hdiv_le : (q.divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4) :=
              not_lt.mp (fun h => hnot_or (Or.inr h))
            have hd0_spec : d0_of q ∈ q.divisors ∧ x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d0_of q : ℝ) ∧
                (d0_of q : ℝ) ≤ x ^ ((3 : ℝ) / 7) := by
              dsimp only [d0_of]; rw [dite_eq_left hgood.2.2]; exact Classical.choose_spec hgood.2.2
            have ha_spec : Nat.Coprime (Int.natAbs (a_of q)) q ∧
                (1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x) < |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q (a_of q)| := by
              dsimp only [a_of]; rw [dite_eq_left ha_ex]; exact Classical.choose_spec ha_ex
            have hpr := cleanD_cleanR_props hq1 (Nat.dvd_of_mem_divisors hd0_spec.1)
            have hkD_eq : Nat.log 2 (d'_of q) = kD := congrArg Prod.fst hlog_eq
            have hkR_eq : Nat.log 2 (r'_of q) = kR := congrArg Prod.snd hlog_eq
            have hd'_lo : D ≤ d'_of q := by
              dsimp only [D]; rw [← hkD_eq]; exact Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hpr.1)
            have hd'_hi : d'_of q ≤ 2 * D := by
              have hlt : d'_of q < 2 ^ (kD + 1) := hkD_eq ▸ Nat.lt_pow_succ_log_self (by norm_num) (d'_of q)
              rw [pow_succ'] at hlt; omega
            have hr'_lo : R ≤ r'_of q := by
              dsimp only [R]; rw [← hkR_eq]; exact Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hpr.2.1)
            have hr'_hi : r'_of q ≤ 2 * R := by
              have hlt : r'_of q < 2 ^ (kR + 1) := hkR_eq ▸ Nat.lt_pow_succ_log_self (by norm_num) (r'_of q)
              rw [pow_succ'] at hlt; omega
            have hd'_ge_x : x ^ (((2 : ℝ) / 5) + 5 * δ) ≤ (d'_of q : ℝ) :=
              hd0_spec.2.1.trans (by exact_mod_cast Nat.le_of_dvd hpr.1 hpr.2.2.2.2.2.1)
            have hd'_le_x : (d'_of q : ℝ) ≤ x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24) := by
              have hdvd : d'_of q ≤ d0_of q * powPart q :=
                Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd0_spec.1) (powPart_pos q)) hpr.2.2.2.2.2.2.1
              calc (d'_of q : ℝ) ≤ (d0_of q : ℝ) * (powPart q : ℝ) := by exact_mod_cast hdvd
                _ ≤ x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24) :=
                    mul_le_mul hd0_spec.2.2 hpow_le (Nat.cast_nonneg _) (by positivity)
            exact ⟨hq1, hqQ, hgood.1, hpow_le, hdiv_le, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1,
              hd'_lo, hd'_hi, hr'_lo, hr'_hi, hd'_ge_x, hd'_le_x,
              (by exact_mod_cast hpr.2.2.2.2.2.2.2.1 : ((d'_of q).divisors.card : ℝ) ≤ (q.divisors.card : ℝ)).trans hdiv_le,
              (by exact_mod_cast hpr.2.2.2.2.2.2.2.2 : ((r'_of q).divisors.card : ℝ) ≤ (q.divisors.card : ℝ)).trans hdiv_le,
              ha_spec.1, ha_spec.2⟩
          have hp0 := hblk_props q₀ hq₀
          set D_set : Finset ℕ := B_blk.image d'_of
          let R_set : ℕ → Finset ℕ := fun d => (B_blk.filter (fun q => d'_of q = d)).image r'_of
          let a_map : ℕ → ℕ → ℤ := fun d r => a_of (d * r)
          -- Verify `CleanModuli x δ A D R D_set R_set a_map`:
          have hClean : CleanModuli x δ A D R D_set R_set a_map := by
            refine ⟨hD1, hR1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have h1 : (d'_of q₀ : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hp0.2.2.2.2.2.2.2.2.2.1
              linarith only [hp0.2.2.2.2.2.2.2.2.2.2.2.2.1, h1]
            · exact (by exact_mod_cast hp0.2.2.2.2.2.2.2.2.1 : (D : ℝ) ≤ (d'_of q₀ : ℝ)).trans
                hp0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · have hq0_gt : x ^ (((1 : ℝ) / 2) - 2 * δ) < (q₀ : ℝ) := by
                have h1 : (⌊x ^ (((1 : ℝ) / 2) - 2 * δ)⌋₊ : ℝ) + 1 ≤ (q₀ : ℝ) := by exact_mod_cast hp0.2.2.1
                linarith only [h1, Nat.lt_floor_add_one (x ^ (((1 : ℝ) / 2) - 2 * δ))]
              have hq0_le : (q₀ : ℝ) ≤ 4 * ((D : ℝ) * (R : ℝ)) := by
                have h1 : q₀ ≤ (2 * D) * (2 * R) := by
                  rw [← hp0.2.2.2.2.2.1]
                  exact Nat.mul_le_mul hp0.2.2.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2.2.2.2.1
                have h2 : (q₀ : ℝ) ≤ (((2 * D) * (2 * R) : ℕ) : ℝ) := by exact_mod_cast h1
                push_cast at h2; linarith only [h2]
              linarith only [hq0_gt, hq0_le]
            · have hDR_le : D * R ≤ q₀ := by
                rw [← hp0.2.2.2.2.2.1]
                exact Nat.mul_le_mul hp0.2.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2.2.2.1
              exact (by exact_mod_cast hDR_le.trans hp0.2.1 : (D : ℝ) * (R : ℝ) ≤ (Q : ℝ)).trans hQ_le_xpow
            · intro d hd; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
              have hqp := hblk_props q hq
              exact Finset.mem_Icc.mpr ⟨hqp.2.2.2.2.2.2.2.2.1, hqp.2.2.2.2.2.2.2.2.2.1⟩
            · intro d hd r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
              obtain ⟨hqB, hdq⟩ := Finset.mem_filter.mp hq
              have hqp := hblk_props q hqB
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                ⟨hqp.2.2.2.2.2.2.2.2.2.2.1, hqp.2.2.2.2.2.2.2.2.2.2.2.1⟩, hqp.2.2.2.2.2.2.2.1, ?_⟩
              rw [← hdq]; exact hqp.2.2.2.2.2.2.1
            · intro d hd; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
              exact (hblk_props q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · intro d hd r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
              exact (hblk_props q (Finset.mem_filter.mp hq).1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · intro d hd r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
              obtain ⟨hqB, hdq⟩ := Finset.mem_filter.mp hq
              have hqp := hblk_props q hqB
              have hmul : d * r'_of q = q := by rw [← hdq]; exact hqp.2.2.2.2.2.1
              dsimp only [a_map]; rw [hmul]; exact hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          -- Fiber cardinality `∑ d ∈ D_set, (R_set d).card = B_blk.card`:
          have hcard_eq : (B_blk.card : ℝ) = ∑ d ∈ D_set, ((R_set d).card : ℝ) := by
            have hN : B_blk.card = ∑ d ∈ D_set, (R_set d).card := by
              have h1 := (Finset.sum_fiberwise_of_maps_to (s := B_blk) (t := D_set) (g := d'_of)
                (fun q hq => Finset.mem_image_of_mem _ hq) (fun _ => (1 : ℕ))).symm
              simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
              rw [h1]
              refine Finset.sum_congr rfl fun d _ => ?_
              symm; refine Finset.card_image_of_injOn ?_
              intro q₁ hq₁ q₂ hq₂ heq
              obtain ⟨hq1B, hd1⟩ := Finset.mem_filter.mp hq₁
              obtain ⟨hq2B, hd2⟩ := Finset.mem_filter.mp hq₂
              have hm1 := (hblk_props q₁ hq1B).2.2.2.2.2.1
              have hm2 := (hblk_props q₂ hq2B).2.2.2.2.2.1
              rw [← hm1, ← hm2, hd1, hd2, heq]
            exact_mod_cast hN
          -- Markov inequality:
          have hL1_bd := hL1 x hx_L1 D R D_set R_set a_map hClean
          have hmarkov : (B_blk.card : ℝ) * ((1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x)) ≤
              x / (Real.log x) ^ (A + 4) := by
            calc (B_blk.card : ℝ) * ((1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x))
                = ∑ d ∈ D_set, ∑ _r ∈ R_set d, ((1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x)) := by
                  rw [hcard_eq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d,
                    |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) (d * r) (a_map d r)| := by
                  refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r hr => ?_
                  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
                  obtain ⟨hqB, hdq⟩ := Finset.mem_filter.mp hq
                  have hqp := hblk_props q hqB
                  have hmul : d * r'_of q = q := by rw [← hdq]; exact hqp.2.2.2.2.2.1
                  dsimp only [a_map]; rw [hmul]
                  exact hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le
              _ ≤ x / (Real.log x) ^ (A + 4) := hL1_bd
          have hstep_pos : 0 < (1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x) := by positivity
          have hdiv := (le_div_iff₀ hstep_pos).mpr hmarkov
          refine hdiv.trans_eq ?_
          have hsplit : (Real.log x) ^ (A + 4) = (Real.log x) ^ (A + 3) * Real.log x := by
            rw [← Real.rpow_add_one hlog_pos.ne']; congr 1; ring
          rw [hsplit]
          field_simp [hxpos.ne', hQpos.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hlog_pos (A + 3)).ne']
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
      have hKdy_le : (K_dy : ℝ) ≤ 3 * Real.log x := by
        have hQ_le_Nhi : Q ≤ 2 * hNhi x := by
          have : Q ≤ hNhi x := Nat.floor_mono
            ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ])).trans_eq (Real.rpow_one x))
          omega
        exact natLog2_add_one_le_three_log hp.hx_exp hQ_le_Nhi
      calc _ ≤ ∑ _p ∈ Finset.range K_dy ×ˢ Finset.range K_dy, (100 * (Q : ℝ) / (Real.log x) ^ (A + 3)) :=
            Finset.sum_le_sum hper_pair
        _ = ((K_dy : ℝ) ^ 2) * (100 * (Q : ℝ) / (Real.log x) ^ (A + 3)) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ((3 * Real.log x) ^ 2) * (100 * (Q : ℝ) / (Real.log x) ^ (A + 3)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKdy_le 2) (by positivity)
        _ ≤ (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A := by
            have hsplit : (Real.log x) ^ (A + 3) = (Real.log x) ^ A * (Real.log x) ^ (3 : ℝ) := by
              rw [← Real.rpow_add hlog_pos]
            have h3 : (3600 : ℝ) * (Real.log x) ^ 2 ≤ (Real.log x) ^ (3 : ℝ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              have : (3600 : ℝ) ≤ Real.log x := by linarith only [hlogx]
              calc (3600 : ℝ) * (Real.log x) ^ 2 ≤ Real.log x * (Real.log x) ^ 2 :=
                    mul_le_mul_of_nonneg_right this (sq_nonneg _)
                _ = (Real.log x) ^ 3 := by ring
            rw [hsplit]
            have hL : ((3 * Real.log x) ^ 2) * (100 * (Q : ℝ) / ((Real.log x) ^ A * (Real.log x) ^ (3 : ℝ))) =
                ((Q : ℝ) / (Real.log x) ^ A) * (900 * (Real.log x) ^ 2 / (Real.log x) ^ (3 : ℝ)) := by ring
            have hR : (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A = ((Q : ℝ) / (Real.log x) ^ A) * (1 / 4 : ℝ) := by ring
            rw [hL, hR]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            linarith only [h3]
    have hc_union : (((B_bad ∪ B_err).card : ℝ)) ≤ (B_bad.card : ℝ) + (B_err.card : ℝ) := by
      exact_mod_cast Finset.card_union_le B_bad B_err
    have hQ_div : (1 / 2 : ℝ) * (Q : ℝ) / (Real.log x) ^ A ≤ x ^ (((1 : ℝ) / 2) + δ) / (Real.log x) ^ A := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith only [hQ_le_xpow, hQpos]
    have hsum : (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A + (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A =
        (1 / 2 : ℝ) * (Q : ℝ) / (Real.log x) ^ A := by ring
    linarith only [hc_union, hBbad_le, hBerr_le, hQ_div, hsum]
  · -- Positive-proportion prime lower bound for EVERY `q ∈ [1, Q] \ (B_bad ∪ B_err)` and EVERY coprime `a`!
    intro q hq hq_notB hd_ex a ha
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    by_cases hq_sm : q ≤ ⌊x ^ (((1 : ℝ) / 2) - 2 * δ)⌋₊
    · -- Case 1: small `q ≤ x^{1/2 - 2δ}` → immediate from GRH (`grh_small_q_prime_lower_of_eps`)!
      have h1 := hSmall x hx_small q (Finset.mem_Icc.mpr ⟨hq1, hq_sm⟩) a ha
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hnn : 0 ≤ x / ((Nat.totient q : ℝ) * Real.log x) := by positivity
      have hle : (1 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) ≤
          (1 / 2 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) := by
        have hL : (1 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) =
            (1 / 10 : ℝ) * (x / ((Nat.totient q : ℝ) * Real.log x)) := by ring
        have hR : (1 / 2 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) =
            (1 / 2 : ℝ) * (x / ((Nat.totient q : ℝ) * Real.log x)) := by ring
        rw [hL, hR]; linarith only [hnn]
      exact hle.trans h1
    · -- Case 2: large `q ∈ (x^{1/2 - 2δ}, Q] \ (B_bad ∪ B_err)` → Harman minorant!
      have hgood : GoodMod q := ⟨by omega, hqQ, hd_ex⟩
      have hnot_bad : q ∉ B_bad := fun hm => hq_notB (Finset.mem_union_left _ hm)
      have hnot_err : q ∉ B_err := fun hm => hq_notB (Finset.mem_union_right _ hm)
      have hdisc_le : |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q a| ≤
          (1 / 100 : ℝ) * x / ((Q : ℝ) * Real.log x) := by
        by_contra hgt
        exact hnot_err (Finset.mem_filter.mpr ⟨hq, hnot_bad, hgood, a, ha, not_le.mp hgt⟩)
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hphi_le_Q : (Nat.totient q : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (Nat.totient_le q).trans hqQ
      have hdisc_phi : |Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q a| ≤
          (1 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) :=
        hdisc_le.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hphi_pos hlog_pos)
          (mul_le_mul_of_nonneg_right hphi_le_Q hlog_pos.le))
      have hmain_ge : (12 / 100 : ℝ) * x / Real.log x ≤
          ∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n := hMain x hx_main
      have hcop_ge : (∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n) ≤
          ∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => n.Coprime q), harmanMinorant x δ n :=
        harmanMinorant_coprime_sum_ge hp hq1 ((by exact_mod_cast hqQ : (q : ℝ) ≤ (Q : ℝ)).trans hQ_le_xpow)
      have hminor_le_pi : (∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
            harmanMinorant x δ n) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
        have hpt : ∀ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
            harmanMinorant x δ n ≤ if n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ n.Prime then (1 : ℝ) else 0 := by
          intro n _
          refine (harmanMinorant_le_prime hp n).trans ?_
          split_ifs with h1 h2
          · exact le_refl 1
          · exfalso; apply h2
            exact ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h1.1).1; omega, (Finset.mem_Icc.mp h1.1).2⟩, h1.2⟩
          · norm_num
          · exact le_refl 0
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : ((Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).filter
              (fun n : ℕ => n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ n.Prime) ⊆
            (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) := by
          intro p hp'
          obtain ⟨hp1, hpI, hpr⟩ := Finset.mem_filter.mp hp'
          exact Finset.mem_filter.mpr ⟨hpI, hpr, (Finset.mem_filter.mp hp1).2⟩
        exact_mod_cast Finset.card_le_card hsub
      have hap_id : (∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
            harmanMinorant x δ n) =
          (1 / (Nat.totient q : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => n.Coprime q), harmanMinorant x δ n) +
          Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q a := by
        unfold Part1MinorantDef.apDisc; ring
      have hterm1 : (12 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) ≤
          (1 / (Nat.totient q : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => n.Coprime q), harmanMinorant x δ n) := by
        calc (12 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x)
            = (1 / (Nat.totient q : ℝ)) * ((12 / 100 : ℝ) * x / Real.log x) := by ring
          _ ≤ (1 / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n) :=
              mul_le_mul_of_nonneg_left hmain_ge (by positivity)
          _ ≤ (1 / (Nat.totient q : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 (hNmax x)).filter (fun n : ℕ => n.Coprime q), harmanMinorant x δ n) :=
              mul_le_mul_of_nonneg_left hcop_ge (by positivity)
      have hdisc_neg : -((1 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x)) ≤
          Part1MinorantDef.apDisc (hNmax x) (harmanMinorant x δ) q a := (abs_le.mp hdisc_phi).1
      have hnn : 0 ≤ x / ((Nat.totient q : ℝ) * Real.log x) := by positivity
      have h10 : (1 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) =
          (10 / 100 : ℝ) * (x / ((Nat.totient q : ℝ) * Real.log x)) := by ring
      have h12 : (12 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) =
          (12 / 100 : ℝ) * (x / ((Nat.totient q : ℝ) * Real.log x)) := by ring
      have h01 : (1 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) =
          (1 / 100 : ℝ) * (x / ((Nat.totient q : ℝ) * Real.log x)) := by ring
      linarith only [hminor_le_pi, hap_id, hterm1, hdisc_neg, hnn, h10, h12, h01]

end

end MaynardPascadi.Part1Minorant
