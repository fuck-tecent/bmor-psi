import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1HarmanGrid

/-!
`Part1HarmanAux`: Complete `q`-free upper bounds on the remaining Harman sieve regions:
- `selbergWeight_rough_eq_one` and `roughInd_le_selbergWeight`: Selberg majorant dominates `roughInd`,
- `mertens_log_ratio_upper`: sharp GRH Mertens bound for any `L ≥ x^{1/20} / 2`,
- `drop4_sum_le`: Drop-4 leaves (`S.card = 4 ∧ Y_b < subsetProd S`), `≤ 0.005 * x / log x`,
- `gap_leaves_selberg_sum_le`: ALL Gap leaves (`Y_lo < subsetProd S ≤ Y_hi`) with `3×` Selberg
  covering (`R_sel = ⌊x^{1/200}⌋₊`), `≤ 0.010 * x / log x` (covers BOTH `GapEven` and `GapOdd`!),
- `step1_gap1B_selberg_sum_le`: Step-1 Gap 1B primes `(Y_lo, √x]` with `3×` Selberg covering,
  `≤ 0.005 * x / log x`.
-/

namespace MaynardPascadi.Part1Harman

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Part1Fund

noncomputable section

/-! ### 1. Selberg majorant dominates `roughInd` -/

/-- For any `R`-rough positive integer `m` (`∀ p ∈ m.primeFactors, R < p`), `selbergWeight R m = 1`. -/
theorem selbergWeight_rough_eq_one {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m)
    (hrough : ∀ p ∈ m.primeFactors, R < p) :
    selbergWeight R m = 1 := by
  unfold selbergWeight
  have hfilt : (Finset.Icc 1 R).filter (fun d : ℕ => d ∣ m) = {1} := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd1, hdR⟩, hdm⟩
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdm, by omega⟩
      have hgt := hrough p hpm
      have hle : p ≤ d := Nat.le_of_dvd (by omega) hpd
      omega
    · rintro rfl; exact ⟨⟨le_rfl, hR⟩, one_dvd m⟩
  rw [hfilt, Finset.sum_singleton, selbergLambda_one hR, one_pow]

/-- Whenever `1 ≤ R ≤ z` and `1 ≤ m`, `roughInd z m ≤ selbergWeight R m`. -/
theorem roughInd_le_selbergWeight {R z m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) (hRz : R ≤ z) :
    roughInd z m ≤ selbergWeight R m := by
  unfold roughInd
  split_ifs with h
  · rw [selbergWeight_rough_eq_one hR hm fun p hp => lt_of_le_of_lt hRz (h p hp)]
  · exact selbergWeight_nonneg R m

private lemma exp_10_ge_10000 : (10000 : ℝ) ≤ Real.exp 10 := by
  have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
    _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10

private lemma exp_5_gt_128 : (128 : ℝ) < Real.exp 5 := by
  have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  calc (128 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
    _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5

private lemma sum_le_sum_of_inj_maps {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {φ : α → β} {f : β → ℝ}
    (hinj : Set.InjOn φ (s : Set α)) (hmaps : ∀ a ∈ s, φ a ∈ t)
    (hf : ∀ b ∈ t, 0 ≤ f b) :
    (∑ a ∈ s, f (φ a)) ≤ ∑ b ∈ t, f b := by
  rw [← Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    fun b hb _ => hf b hb

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith only [hu, hnn, ih]

/-! ### 2. Sharp GRH Mertens bound down to `x^{1/20}` -/

/-- Sharp GRH Mertens upper bound on `(L, U]` for any `x^{1/20} / 2 ≤ L ≤ U ≤ x`:
`∑_{p ∈ (L, U] prime} 1/p ≤ log(log U / log L) + 10⁻⁸`. -/
theorem mertens_log_ratio_upper :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ L U : ℕ, x ^ ((1 : ℝ) / 20) / 2 ≤ (L : ℝ) → L ≤ U → (U : ℝ) ≤ x →
        ∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, (1 / (p : ℝ)) ≤
          Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) + 1 / 100000000 := by
  obtain ⟨C_M, hC_M, hMert⟩ := grh_mertens_Icc_upper
  have htend : Filter.Tendsto (fun x : ℝ => (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 40))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ ((1 : ℝ) / 40)) Filter.atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < (1 : ℝ) / 40)).tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x _
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 40) ∧
        (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 40) ≤
          4 * (C_M + 10) * ((Real.log x) ^ 2 / x ^ ((1 : ℝ) / 40)) := by
      filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
      have hlogx : (1 : ℝ) ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [hx, Real.exp_one_lt_d9])
      have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity)]; linarith only [Real.log_two_lt_d9, hlogx]
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2x 2
      refine ⟨by positivity, ?_⟩
      calc (C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 40)
          ≤ (C_M + 10) * (2 * Real.log x) ^ 2 / x ^ ((1 : ℝ) / 40) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ = 4 * (C_M + 10) * ((Real.log x) ^ 2 / x ^ ((1 : ℝ) / 40)) := by ring
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
      (by simpa using hsub.const_mul (4 * (C_M + 10)))
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / 200000000) (by norm_num)
  refine ⟨max X₁ (Real.exp 20000),
    (exp_10_ge_10000.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x hx L U hLlo hLU hUhi
  have hxe : Real.exp 20000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : (20000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hx20 : Real.exp 1000 ≤ x ^ ((1 : ℝ) / 20) := by
    rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hL3 : 3 ≤ L := by
    have : (3 : ℝ) ≤ (L : ℝ) := by linarith only [Real.add_one_le_exp (1000 : ℝ), hx20, hLlo]
    exact_mod_cast this
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsmall := hX₁ x (le_trans (le_max_left _ _) hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hsqrtL : x ^ ((1 : ℝ) / 40) / 2 ≤ Real.sqrt (L : ℝ) := by
    rw [Real.le_sqrt (by positivity) hLpos.le]
    have h1 : (x ^ ((1 : ℝ) / 40)) ^ 2 = x ^ ((1 : ℝ) / 20) := by rw [sq, ← Real.rpow_add hxpos]; norm_num
    have h2 : (x ^ ((1 : ℝ) / 40) / 2) ^ 2 = x ^ ((1 : ℝ) / 20) / 4 := by rw [div_pow, h1]; norm_num
    linarith only [h2, hLlo, Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 20)]
  have herr : C_M * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) ≤ 1 / 100000000 := by
    have hU3 : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (hL3.trans hLU)
    have hUpos : (0 : ℝ) < (U : ℝ) := by linarith only [hU3]
    have hlog2U : Real.log (2 * (U : ℝ)) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith only [hUhi])
    have hlog2U_nn : 0 ≤ Real.log (2 * (U : ℝ)) := Real.log_nonneg (by linarith only [hU3])
    have hsq := pow_le_pow_left₀ hlog2U_nn hlog2U 2
    calc C_M * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ)
        ≤ (C_M + 10) * (Real.log (2 * x)) ^ 2 / (x ^ ((1 : ℝ) / 40) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul (by linarith) hsq (by positivity) (by positivity)) (by positivity) hsqrtL
      _ = 2 * ((C_M + 10) * (Real.log (2 * x)) ^ 2 / x ^ ((1 : ℝ) / 40)) := by ring
      _ ≤ 1 / 100000000 := by linarith only [hsmall]
  linarith only [hMert L U hL3 hLU, herr]

/-! ### 3. Drop-4 leaves upper bound (`≤ 0.005 * x / log x`) -/

private lemma drop4_mem_spec {x δ : ℝ} {z₀ : ℕ}
    (hxpos : (0 : ℝ) < x) (hx1 : (1 : ℝ) ≤ x) (hlogx : (100000 : ℝ) ≤ Real.log x)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (h32_x : (32 : ℝ) < x ^ ((1 : ℝ) / 20000))
    {S : Finset ℕ}
    (hS : S ∈ (((Finset.Icc (z₀ + 1) ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊).filter Nat.Prime).powerset.filter
        (IsLeaf ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊ ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊)).filter
        (fun S => S.card = 4 ∧ ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊ < subsetProd S)) :
    S ⊆ (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime ∧
      ∀ h : S.Nonempty, ⌊x ^ ((1 : ℝ) / 20)⌋₊ ≤ S.min' h - 1 := by
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
  set P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
  set B_4 := (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime
  set R_4 := ⌊x ^ ((1 : ℝ) / 20)⌋₊
  obtain ⟨hLeaf_m, hcard4, hYb_lt⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSP_m, hLeaf⟩ := Finset.mem_filter.mp hLeaf_m
  have hSP : S ⊆ P_a := Finset.mem_powerset.mp hSP_m
  have hne : S.Nonempty := hLeaf.1
  have hpar_unf : IsUnfolded Y_a Y_b (subsetParent S) := hLeaf.2.1
  have hpar_le : subsetProd (subsetParent S) ≤ Y_a := by
    by_cases hneP : (subsetParent S).Nonempty
    · unfold IsUnfolded at hpar_unf; rw [dite_eq_left hneP] at hpar_unf; exact hpar_unf.2.1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneP]; unfold subsetProd; simp
      exact Nat.le_floor (by
        rw [Real.rpow_def_of_pos hxpos]
        exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (1 : ℝ) ≤ Real.exp 1000).trans
          (Real.exp_le_exp.mpr (by nlinarith)))
  have hprod_eq : subsetProd S = S.min' hne * subsetProd (subsetParent S) := by
    unfold subsetProd subsetParent
    rw [dite_eq_left hne, Finset.mul_prod_erase S (fun p => p) (Finset.min'_mem S hne)]
  have hYb_half : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < (Y_b : ℝ) := by
    have h2 : (2 : ℝ) ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
      rw [Real.rpow_def_of_pos hxpos]
      exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    linarith only [Nat.lt_floor_add_one (x ^ ((4 : ℝ) / 7 - 6 * δ)), h2]
  have hpar_R : (subsetProd (subsetParent S) : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
    (by exact_mod_cast hpar_le : (subsetProd (subsetParent S) : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
  have hmin_gt : x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 < (S.min' hne : ℝ) := by
    have h1 : x ^ ((4 : ℝ) / 7 - 6 * δ) / 2 < (S.min' hne : ℝ) * x ^ ((3 : ℝ) / 7 + 6 * δ) := by
      have hltR : (Y_b : ℝ) < (S.min' hne : ℝ) * (subsetProd (subsetParent S) : ℝ) := by
        have : (Y_b : ℝ) < (subsetProd S : ℝ) := by exact_mod_cast hYb_lt
        rw [hprod_eq, Nat.cast_mul] at this; exact this
      exact lt_of_lt_of_le (hYb_half.trans hltR) (mul_le_mul_of_nonneg_left hpar_R (Nat.cast_nonneg _))
    have hsplit : x ^ ((4 : ℝ) / 7 - 6 * δ) = x ^ ((1 : ℝ) / 7 - 12 * δ) * x ^ ((3 : ℝ) / 7 + 6 * δ) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    rw [hsplit] at h1
    have hpos := Real.rpow_pos_of_pos hxpos ((3 : ℝ) / 7 + 6 * δ)
    nlinarith only [h1, hpos]
  have hmin_lo : ⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ < S.min' hne := by
    have h1 : x ^ ((1 : ℝ) / 7 - 1 / 10000) ≤ x ^ ((1 : ℝ) / 7 - 12 * δ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      calc x ^ ((1 : ℝ) / 7 - 1 / 10000) * 2
          ≤ x ^ ((1 : ℝ) / 7 - 1 / 10000) * x ^ ((1 : ℝ) / 20000) :=
            mul_le_mul_of_nonneg_left (by linarith only [h32_x]) (by positivity)
        _ = x ^ ((1 : ℝ) / 7 - 1 / 10000 + 1 / 20000) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ ((1 : ℝ) / 7 - 12 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact_mod_cast lt_of_le_of_lt ((Nat.floor_le (by positivity)).trans h1) hmin_gt
  have hR4_le : R_4 ≤ S.min' hne - 1 := by
    have h1 : x ^ ((1 : ℝ) / 20) + 1 ≤ x ^ ((1 : ℝ) / 7 - 1 / 10000) := by
      have hgap : (2 : ℝ) * x ^ ((1 : ℝ) / 20) ≤ x ^ ((1 : ℝ) / 7 - 1 / 10000) := by
        calc (2 : ℝ) * x ^ ((1 : ℝ) / 20) ≤ x ^ ((1 : ℝ) / 20000) * x ^ ((1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right (by linarith only [h32_x]) (by positivity)
          _ = x ^ ((1 : ℝ) / 20000 + (1 : ℝ) / 20) := (Real.rpow_add hxpos _ _).symm
          _ ≤ x ^ ((1 : ℝ) / 7 - 1 / 10000) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 20) := Real.one_le_rpow hx1 (by norm_num)
      linarith only [hgap, hge1]
    have h2 : R_4 + 1 ≤ ⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ := by
      have hR4_cast : (R_4 : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 7 - 1 / 10000) := by
        linarith only [Nat.floor_le (by positivity : 0 ≤ x ^ ((1 : ℝ) / 20)), h1]
      exact Nat.le_floor (by push_cast; exact hR4_cast)
    omega
  refine ⟨fun p hp => ?_, fun h => by rwa [show S.min' h = S.min' hne from rfl]⟩
  have hp_pr : p.Prime := (Finset.mem_filter.mp (hSP hp)).2
  have hmin_le_p : S.min' hne ≤ p := Finset.min'_le S p hp
  have hp_le_hi : p ≤ ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊ := by
    have hpar_card : (subsetParent S).card = 3 := by
      unfold subsetParent; rw [dite_eq_left hne, Finset.card_erase_of_mem (Finset.min'_mem S hne), hcard4]
    have hmul_le_par : p * S.min' hne ^ 2 ≤ subsetProd (subsetParent S) := by
      by_cases hp_eq : p = S.min' hne
      · subst hp_eq
        have hpow : S.min' hne ^ (subsetParent S).card ≤ subsetProd (subsetParent S) := by
          unfold subsetProd
          have h1 : S.min' hne ^ (subsetParent S).card = ∏ _q ∈ subsetParent S, S.min' hne := by simp
          rw [h1]
          exact Finset.prod_le_prod fun q hq => Finset.min'_le S q (by
            unfold subsetParent at hq; rw [dite_eq_left hne] at hq; exact Finset.mem_of_mem_erase hq)
        rw [hpar_card] at hpow; linarith only [hpow]
      · have hp_par : p ∈ subsetParent S := by
          unfold subsetParent; rw [dite_eq_left hne]; exact Finset.mem_erase.mpr ⟨hp_eq, hp⟩
        have hrest_card : ((subsetParent S).erase p).card = 2 := by
          rw [Finset.card_erase_of_mem hp_par, hpar_card]
        have hpow : S.min' hne ^ 2 ≤ ∏ q ∈ (subsetParent S).erase p, q := by
          have h1 : S.min' hne ^ 2 = ∏ _q ∈ (subsetParent S).erase p, S.min' hne := by simp [hrest_card]
          rw [h1]
          exact Finset.prod_le_prod fun q hq => Finset.min'_le S q (by
            have hq' := Finset.mem_of_mem_erase hq
            unfold subsetParent at hq'; rw [dite_eq_left hne] at hq'; exact Finset.mem_of_mem_erase hq')
        have hsplit : subsetProd (subsetParent S) = p * ∏ q ∈ (subsetParent S).erase p, q := by
          unfold subsetProd; rw [Finset.mul_prod_erase _ (fun p => p) hp_par]
        rw [hsplit]; exact Nat.mul_le_mul_left p hpow
    have hR_le : (p : ℝ) * (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ^ 2 ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) := by
      have h1 : (p : ℝ) * (S.min' hne : ℝ) ^ 2 ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) := by
        have : ((p * S.min' hne ^ 2 : ℕ) : ℝ) ≤ (subsetProd (subsetParent S) : ℝ) := by exact_mod_cast hmul_le_par
        push_cast at this; exact this.trans hpar_R
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmin_gt.le 2) (Nat.cast_nonneg _)).trans h1
    have hp_R : (p : ℝ) ≤ 4 * x ^ ((1 : ℝ) / 7 + 30 * δ) := by
      have heq : (x ^ ((1 : ℝ) / 7 - 12 * δ) / 2) ^ 2 = x ^ ((2 : ℝ) / 7 - 24 * δ) / 4 := by
        rw [div_pow, sq, ← Real.rpow_add hxpos]; ring_nf
      rw [heq] at hR_le
      have hsplit : x ^ ((3 : ℝ) / 7 + 6 * δ) = x ^ ((2 : ℝ) / 7 - 24 * δ) * x ^ ((1 : ℝ) / 7 + 30 * δ) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have hpos := Real.rpow_pos_of_pos hxpos ((2 : ℝ) / 7 - 24 * δ)
      nlinarith only [hR_le, hsplit, hpos]
    refine Nat.le_floor (hp_R.trans ?_)
    calc (4 : ℝ) * x ^ ((1 : ℝ) / 7 + 30 * δ)
        ≤ x ^ ((1 : ℝ) / 20000) * x ^ ((1 : ℝ) / 7 + 30 * δ) :=
          mul_le_mul_of_nonneg_right (by linarith only [h32_x]) (by positivity)
      _ = x ^ ((1 : ℝ) / 7 + 30 * δ + 1 / 20000) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 7 + 1 / 10000) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_hi⟩, hp_pr⟩

/-- Upper bound on Drop-4 leaves (`S.card = 4 ∧ Y_b < subsetProd S`):
every prime in `S` is pinned inside `(x^{1/7 - 1/10000}, x^{1/7 + 1/10000}]`, so Selberg
upper-sieving at `R = ⌊x^{1/20}⌋₊` gives `≤ (5 / 1000) * x / Real.log x`. -/
theorem drop4_sum_le :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x δ : ℝ, x₀ ≤ x → 0 < δ → δ ≤ 1e-8 →
      ∀ z₀ : ℕ, 2 ≤ z₀ → (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 10) →
        let Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
        let Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
        let P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
        let Drop4 := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter (fun S => S.card = 4 ∧ Y_b < subsetProd S)
        (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊,
          ∑ S ∈ Drop4, if h : S.Nonempty then
            if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0
          else 0) ≤ (5 / 1000 : ℝ) * x / Real.log x := by
  obtain ⟨X_mn, hX_mn, hMN⟩ := mertens_narrow_upper
  refine ⟨max X_mn (Real.exp 100000),
    (exp_10_ge_10000.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x δ hx hδ0 hδ z₀ hz2 hz_le
  dsimp only
  have hx_mn : X_mn ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 100000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hxe]
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
  set P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
  set Drop4 := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter (fun S => S.card = 4 ∧ Y_b < subsetProd S)
  set B_4 := (Finset.Icc (⌊x ^ ((1 : ℝ) / 7 - 1 / 10000)⌋₊ + 1) ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊).filter Nat.Prime
  set R_4 := ⌊x ^ ((1 : ℝ) / 20)⌋₊
  have hR4_pos : 1 ≤ R_4 := Nat.le_floor (by
    rw [Real.rpow_def_of_pos hxpos]
    exact (by linarith only [Real.add_one_le_exp (5000 : ℝ)] : (1 : ℝ) ≤ Real.exp 5000).trans
      (Real.exp_le_exp.mpr (by linarith)))
  have h32_x : (32 : ℝ) < x ^ ((1 : ℝ) / 20000) := by
    rw [Real.rpow_def_of_pos hxpos]
    exact (lt_trans (by norm_num : (32 : ℝ) < 128) exp_5_gt_128).trans_le
      (Real.exp_le_exp.mpr (by linarith only [hlogx]))
  have hDrop4_sub : ∀ S ∈ Drop4, S ⊆ B_4 ∧ ∀ h : S.Nonempty, R_4 ≤ S.min' h - 1 := fun S hS =>
    drop4_mem_spec hxpos hx1 hlogx hδ0 hδ h32_x hS
  -- Swap `n` inside `S`, majorize `roughInd` by `selbergWeight R_4`, apply `selbergWeight_sum_le`!
  have hlogR4 : (1 / 20 : ℝ) * Real.log x ≤ Real.log ((R_4 + 1 : ℕ) : ℝ) := by
    have hlt : x ^ ((1 : ℝ) / 20) < ((R_4 + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    calc (1 / 20 : ℝ) * Real.log x = Real.log (x ^ ((1 : ℝ) / 20)) := (Real.log_rpow hxpos _).symm
      _ ≤ Real.log ((R_4 + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hlt.le
  have hper_S : ∀ S ∈ Drop4,
      (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊, if h : S.Nonempty then
        if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0
      else 0) ≤
      20 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) + x ^ ((1 : ℝ) / 10) := by
    intro S hS
    have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
    have hSP : S ⊆ P_a := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    have hprod_pos : 1 ≤ subsetProd S := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hSP hp)).2.pos
    simp_rw [dite_eq_left hne]
    rw [← Finset.sum_filter]
    have hbij : (∑ n ∈ (Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊).filter (fun n => subsetProd S ∣ n),
          roughInd (S.min' hne - 1) (n / subsetProd S)) ≤
        ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / subsetProd S), selbergWeight R_4 m := by
      have himg : (∑ n ∈ (Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊).filter (fun n => subsetProd S ∣ n),
            roughInd (S.min' hne - 1) (n / subsetProd S)) =
          ∑ m ∈ ((Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊).filter (fun n => subsetProd S ∣ n)).image (· / subsetProd S),
            roughInd (S.min' hne - 1) m := by
        symm
        refine Finset.sum_image fun n₁ h1 n₂ h2 heq => ?_
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
      rw [himg]
      have hsub : ((Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊).filter (fun n => subsetProd S ∣ n)).image (· / subsetProd S) ⊆
          Finset.Icc 1 (⌊x⌋₊ / subsetProd S) := by
        refine Finset.image_subset_iff.mpr fun n hn => ?_
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hnI).1; omega) hdvd) hprod_pos,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => roughInd_nonneg _ _).trans ?_
      exact Finset.sum_le_sum fun m hm => roughInd_le_selbergWeight hR4_pos (Finset.mem_Icc.mp hm).1 ((hDrop4_sub S hS).2 hne)
    refine hbij.trans ((selbergWeight_sum_le R_4 (⌊x⌋₊ / subsetProd S) hR4_pos).trans ?_)
    have hM_le : ((⌊x⌋₊ / subsetProd S : ℕ) : ℝ) ≤ x / (subsetProd S : ℝ) :=
      (Nat.cast_div_le (m := ⌊x⌋₊) (n := subsetProd S) (α := ℝ)).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))
    have hterm1 : ((⌊x⌋₊ / subsetProd S : ℕ) : ℝ) / Real.log ((R_4 + 1 : ℕ) : ℝ) ≤
        20 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) := by
      calc _ ≤ (x / (subsetProd S : ℝ)) / ((1 / 20 : ℝ) * Real.log x) :=
            div_le_div₀ (by positivity) hM_le (by positivity) hlogR4
        _ = 20 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) := by ring
    have hterm2 : (R_4 : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 10) := by
      calc (R_4 : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 20)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
        _ = x ^ ((1 : ℝ) / 10) := by rw [sq, ← Real.rpow_add hxpos]; norm_num
    linarith only [hterm1, hterm2]
  -- Sum over `S ∈ Drop4 ⊆ B_4.powersetCard 4`:
  have hDrop4_sub_pow : Drop4 ⊆ B_4.powersetCard 4 := fun S hS =>
    Finset.mem_powersetCard.mpr ⟨(hDrop4_sub S hS).1, (Finset.mem_filter.mp hS).2.1⟩
  have hM_B4 : (∑ p ∈ B_4, (1 / (p : ℝ))) ≤ 2 / 1000 := by
    have h := hMN x hx_mn ((1 : ℝ) / 7 - 1 / 10000) ((1 : ℝ) / 7 + 1 / 10000) (by norm_num) (by norm_num) (by norm_num)
    exact h.trans (by norm_num)
  have hsum_inv : (∑ S ∈ Drop4, (1 / (subsetProd S : ℝ))) ≤ (2 / 1000 : ℝ) ^ 4 := by
    have h1 : (∑ S ∈ Drop4, (1 / (subsetProd S : ℝ))) ≤ ∑ S ∈ B_4.powersetCard 4, (1 / (setProd S : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hDrop4_sub_pow fun _ _ _ => by positivity
    have h2 := factorial_mul_sum_inv_setProd_le B_4 (fun p hp => (Finset.mem_filter.mp hp).2.pos) 4
    have hfac : (1 : ℝ) ≤ ((Nat.factorial 4 : ℕ) : ℝ) := by norm_num [Nat.factorial]
    have h3 : (∑ S ∈ B_4.powersetCard 4, (1 / (setProd S : ℝ))) ≤ (∑ p ∈ B_4, (1 / (p : ℝ))) ^ 4 := by
      have hnn : 0 ≤ ∑ S ∈ B_4.powersetCard 4, (1 / (setProd S : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith only [h2, hfac, hnn]
    exact h1.trans (h3.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hM_B4 4))
  have hcard_Drop4 : (Drop4.card : ℝ) * x ^ ((1 : ℝ) / 10) ≤ (1 / 1000 : ℝ) * x / Real.log x := by
    have hB4_card : (B_4.card : ℝ) ≤ x ^ ((1 : ℝ) / 7 + 1 / 10000) := by
      have hsub : B_4 ⊆ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊ := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.pos, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
      have hc : B_4.card ≤ ⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊ :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (by exact_mod_cast hc : (B_4.card : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 7 + 1 / 10000)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hD4_c : (Drop4.card : ℝ) ≤ (B_4.card : ℝ) ^ 4 := by
      have hc : Drop4.card ≤ B_4.card.choose 4 := by
        rw [← Finset.card_powersetCard]; exact Finset.card_le_card hDrop4_sub_pow
      have hch : (B_4.card.choose 4 : ℝ) ≤ (B_4.card : ℝ) ^ 4 :=
        (Nat.choose_le_pow_div 4 B_4.card).trans
          (div_le_self (by positivity) (by norm_num [Nat.factorial]))
      exact (by exact_mod_cast hc : (Drop4.card : ℝ) ≤ (B_4.card.choose 4 : ℝ)).trans hch
    have hpow4 : (Drop4.card : ℝ) ≤ x ^ ((4 : ℝ) / 7 + 4 / 10000) := by
      refine hD4_c.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hB4_card 4).trans_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; norm_num
    calc (Drop4.card : ℝ) * x ^ ((1 : ℝ) / 10)
        ≤ x ^ ((4 : ℝ) / 7 + 4 / 10000) * x ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_right hpow4 (by positivity)
      _ = x ^ ((4 : ℝ) / 7 + 4 / 10000 + (1 : ℝ) / 10) := (Real.rpow_add hxpos _ _).symm
      _ ≤ (1 / 1000 : ℝ) * x / Real.log x := by
          rw [le_div_iff₀ (by linarith)]
          have hlog : 1000 * Real.log x ≤ x ^ ((1 : ℝ) / 4) := by
            rw [Real.rpow_def_of_pos hxpos]
            have hlin : 1000 * Real.log x ≤ (Real.log x * ((1 : ℝ) / 4)) ^ 2 / 2 := by nlinarith only [hlogx]
            have hexp2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := fun t ht => by
              have := Real.sum_le_exp_of_nonneg ht 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
            exact hlin.trans (hexp2 _ (by positivity))
          have hmul : x ^ ((4 : ℝ) / 7 + 4 / 10000 + (1 : ℝ) / 10) * (1000 * Real.log x) ≤
              x ^ ((4 : ℝ) / 7 + 4 / 10000 + (1 : ℝ) / 10) * x ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          have hsum_e : x ^ ((4 : ℝ) / 7 + 4 / 10000 + (1 : ℝ) / 10) * x ^ ((1 : ℝ) / 4) ≤ x := by
            rw [← Real.rpow_add hxpos]
            exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
          linarith only [hmul, hsum_e]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ S ∈ Drop4, (20 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) + x ^ ((1 : ℝ) / 10)) :=
        Finset.sum_le_sum hper_S
    _ = 20 * (∑ S ∈ Drop4, (1 / (subsetProd S : ℝ))) * (x / Real.log x) + (Drop4.card : ℝ) * x ^ ((1 : ℝ) / 10) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 20 * (2 / 1000 : ℝ) ^ 4 * (x / Real.log x) + (1 / 1000 : ℝ) * x / Real.log x := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_inv (by norm_num : (0 : ℝ) ≤ 20)) (by positivity : 0 ≤ x / Real.log x)
        linarith only [h1, hcard_Drop4]
    _ ≤ (5 / 1000 : ℝ) * x / Real.log x := by
        have : 0 ≤ x / Real.log x := by positivity
        have h1 : (20 * (2 / 1000 : ℝ) ^ 4 + 1 / 1000) * (x / Real.log x) ≤ (5 / 1000 : ℝ) * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (by norm_num) this
        linarith only [h1, (show (1 / 1000 : ℝ) * x / Real.log x = (1 / 1000 : ℝ) * (x / Real.log x) by ring),
          (show (5 / 1000 : ℝ) * x / Real.log x = (5 / 1000 : ℝ) * (x / Real.log x) by ring)]

/-! ### 4. Unified Gap-leaves Selberg upper bound (`≤ 0.010 * x / log x`) -/

private lemma gap_leaf_decomp {x δ : ℝ} {z₀ : ℕ}
    (hxpos : (0 : ℝ) < x) (hx1 : (1 : ℝ) ≤ x) (hlogx : (1000000000 : ℝ) ≤ Real.log x)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) {S : Finset ℕ}
    (hS : S ∈ (((Finset.Icc (z₀ + 1) ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊).filter Nat.Prime).powerset.filter
        (IsLeaf ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊ ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊)).filter
        (fun S => ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊ < subsetProd S ∧ subsetProd S ≤ ⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊)) :
    let Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
    let Y_lo := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
    let Y_hi := ⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊
    let P_big := (Finset.Icc (⌊x ^ ((1 : ℝ) / 15)⌋₊ + 1) Y_a).filter Nat.Prime
    let T_set := (Finset.Icc 1 6).biUnion (fun k => (P_big.powersetCard k).filter (fun T => subsetProd T ≤ Y_a))
    subsetParent S ∈ T_set ∧
      ∀ h : S.Nonempty, S.min' h ∈ (Finset.Icc (Y_lo / subsetProd (subsetParent S) + 1)
          (Y_hi / subsetProd (subsetParent S))).filter Nat.Prime ∧
        subsetProd S = S.min' h * subsetProd (subsetParent S) := by
  dsimp only
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
  set Y_lo := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
  set Y_hi := ⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊
  set P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
  set P_big := (Finset.Icc (⌊x ^ ((1 : ℝ) / 15)⌋₊ + 1) Y_a).filter Nat.Prime
  set T_set := (Finset.Icc 1 6).biUnion (fun k => (P_big.powersetCard k).filter (fun T => subsetProd T ≤ Y_a))
  obtain ⟨hLeaf_m, hYlo_lt, hYhi_le⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSP_m, hLeaf⟩ := Finset.mem_filter.mp hLeaf_m
  have hSP : S ⊆ P_a := Finset.mem_powerset.mp hSP_m
  have hne : S.Nonempty := hLeaf.1
  set T := subsetParent S
  have hpar_le : subsetProd T ≤ Y_a := by
    have hpar_unf := hLeaf.2.1
    by_cases hneP : (subsetParent S).Nonempty
    · unfold IsUnfolded at hpar_unf; rw [dite_eq_left hneP] at hpar_unf; exact hpar_unf.2.1
    · rw [show T = ∅ from Finset.not_nonempty_iff_eq_empty.mp hneP]; unfold subsetProd; simp
      exact Nat.le_floor (by
        rw [Real.rpow_def_of_pos hxpos]
        exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (1 : ℝ) ≤ Real.exp 1000).trans
          (Real.exp_le_exp.mpr (by nlinarith)))
  have hprod_eq : subsetProd S = S.min' hne * subsetProd T := by
    unfold subsetProd; dsimp only [T]; unfold subsetParent
    rw [dite_eq_left hne, Finset.mul_prod_erase S (fun p => p) (Finset.min'_mem S hne)]
  have hT_ne : T.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : subsetProd T = 1 := by rw [hemp]; unfold subsetProd; simp
    have h2 : S.min' hne ≤ Y_a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).1).2
    have hYa_lt_Ylo : Y_a < Y_lo := by
      have hlt : x ^ ((3 : ℝ) / 7 + 6 * δ) + 1 < x ^ ((1 : ℝ) / 2 - 5 * δ) := by
        have h1' : (2 : ℝ) * x ^ ((3 : ℝ) / 7 + 6 * δ) < x ^ ((1 : ℝ) / 2 - 5 * δ) := by
          have h2x : (2 : ℝ) < x ^ ((1 : ℝ) / 100) := by
            rw [Real.rpow_def_of_pos hxpos]
            exact (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1).trans_le (Real.exp_le_exp.mpr (by linarith))
          calc (2 : ℝ) * x ^ ((3 : ℝ) / 7 + 6 * δ)
              < x ^ ((1 : ℝ) / 100) * x ^ ((3 : ℝ) / 7 + 6 * δ) := mul_lt_mul_of_pos_right h2x (by positivity)
            _ = x ^ ((1 : ℝ) / 100 + ((3 : ℝ) / 7 + 6 * δ)) := (Real.rpow_add hxpos _ _).symm
            _ ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        have hge1 : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) := Real.one_le_rpow hx1 (by positivity)
        linarith only [h1', hge1]
      have hY1 : (Y_a : ℝ) + 1 < x ^ ((1 : ℝ) / 2 - 5 * δ) :=
        lt_of_le_of_lt (by linarith only [Nat.floor_le (by positivity : 0 ≤ x ^ ((3 : ℝ) / 7 + 6 * δ))]) hlt
      have hY2 : (Y_a : ℝ) < (Y_lo : ℝ) := by linarith only [hY1, Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - 5 * δ))]
      exact_mod_cast hY2
    rw [hprod_eq, h1, mul_one] at hYlo_lt; omega
  have hmin_gt15 : ⌊x ^ ((1 : ℝ) / 15)⌋₊ < S.min' hne := by
    have hYlo_half : x ^ ((1 : ℝ) / 2 - 5 * δ) / 2 < (Y_lo : ℝ) := by
      have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := by
        rw [Real.rpow_def_of_pos hxpos]
        exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
          (Real.exp_le_exp.mpr (by nlinarith))
      linarith only [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - 5 * δ)), h2]
    have hpar_R : (subsetProd T : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
      (by exact_mod_cast hpar_le : (subsetProd T : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
    have h1 : x ^ ((1 : ℝ) / 2 - 5 * δ) / 2 < (S.min' hne : ℝ) * x ^ ((3 : ℝ) / 7 + 6 * δ) := by
      have hltR : (Y_lo : ℝ) < (S.min' hne : ℝ) * (subsetProd T : ℝ) := by
        have : (Y_lo : ℝ) < (subsetProd S : ℝ) := by exact_mod_cast hYlo_lt
        rw [hprod_eq, Nat.cast_mul] at this; exact this
      exact lt_of_lt_of_le (hYlo_half.trans hltR) (mul_le_mul_of_nonneg_left hpar_R (Nat.cast_nonneg _))
    have hsplit : x ^ ((1 : ℝ) / 2 - 5 * δ) = x ^ ((1 : ℝ) / 14 - 11 * δ) * x ^ ((3 : ℝ) / 7 + 6 * δ) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    rw [hsplit] at h1
    have hpos := Real.rpow_pos_of_pos hxpos ((3 : ℝ) / 7 + 6 * δ)
    have hmin_gt : x ^ ((1 : ℝ) / 14 - 11 * δ) / 2 < (S.min' hne : ℝ) := by nlinarith only [h1, hpos]
    have hgap : x ^ ((1 : ℝ) / 15) ≤ x ^ ((1 : ℝ) / 14 - 11 * δ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have h2x : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
        rw [Real.rpow_def_of_pos hxpos]
        exact (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
      calc x ^ ((1 : ℝ) / 15) * 2 ≤ x ^ ((1 : ℝ) / 15) * x ^ ((1 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_left h2x (by positivity)
        _ = x ^ ((1 : ℝ) / 15 + 1 / 1000) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ ((1 : ℝ) / 14 - 11 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact_mod_cast lt_of_le_of_lt ((Nat.floor_le (by positivity)).trans hgap) hmin_gt
  have hT_sub_Pbig : T ⊆ P_big := fun q hq => by
    have hqS : q ∈ S := by dsimp only [T] at hq; unfold subsetParent at hq; rw [dite_eq_left hne] at hq; exact Finset.mem_of_mem_erase hq
    have hqPa := hSP hqS
    have hmin_le : S.min' hne ≤ q := Finset.min'_le S q hqS
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (Finset.mem_filter.mp hqPa).1).2⟩,
      (Finset.mem_filter.mp hqPa).2⟩
  have hT_card_le6 : T.card ≤ 6 := by
    by_contra hgt; push Not at hgt
    have hpow : (S.min' hne) ^ 7 ≤ subsetProd T := by
      have h1 : (S.min' hne) ^ T.card ≤ subsetProd T := by
        unfold subsetProd
        rw [show (S.min' hne) ^ T.card = ∏ _q ∈ T, S.min' hne by simp]
        exact Finset.prod_le_prod fun q hq => Finset.min'_le S q (by
          dsimp only [T] at hq; unfold subsetParent at hq; rw [dite_eq_left hne] at hq; exact Finset.mem_of_mem_erase hq)
      exact (Nat.pow_le_pow_right (by omega) hgt).trans h1
    have hmin_R : x ^ ((1 : ℝ) / 15) / 2 < (S.min' hne : ℝ) := by
      have h1 : (⌊x ^ ((1 : ℝ) / 15)⌋₊ : ℝ) + 1 ≤ (S.min' hne : ℝ) := by exact_mod_cast hmin_gt15
      have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 15) := by
        rw [Real.rpow_def_of_pos hxpos]
        exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans (Real.exp_le_exp.mpr (by linarith))
      linarith only [h1, h2, Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 15))]
    have h7 : (x ^ ((1 : ℝ) / 15) / 2) ^ 7 ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) := by
      have h1 : ((S.min' hne : ℝ) ^ 7) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
        (by exact_mod_cast hpow : ((S.min' hne : ℝ) ^ 7) ≤ (subsetProd T : ℝ)).trans
          ((by exact_mod_cast hpar_le : (subsetProd T : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity)))
      exact (pow_le_pow_left₀ (by positivity) hmin_R.le 7).trans h1
    have hcontra : x ^ ((3 : ℝ) / 7 + 6 * δ) < (x ^ ((1 : ℝ) / 15) / 2) ^ 7 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, lt_div_iff₀ (by norm_num)]
      have h128 : (128 : ℝ) < x ^ ((1 : ℝ) / 100) := by
        rw [Real.rpow_def_of_pos hxpos]
        exact exp_5_gt_128.trans_le (Real.exp_le_exp.mpr (by linarith))
      calc x ^ ((3 : ℝ) / 7 + 6 * δ) * (2 : ℝ) ^ 7
          < x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 100) := mul_lt_mul_of_pos_left (by norm_num; linarith only [h128]) (by positivity)
        _ = x ^ ((3 : ℝ) / 7 + 6 * δ + 1 / 100) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ ((1 : ℝ) / 15 * ((7 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    linarith only [h7, hcontra]
  have hT_in : T ∈ T_set := Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hT_ne, hT_card_le6⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hT_sub_Pbig, rfl⟩, hpar_le⟩⟩
  refine ⟨hT_in, fun h => ?_⟩
  have hT_pos : 0 < subsetProd T := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hT_sub_Pbig hq)).2.pos
  have hpeq : S.min' h = S.min' hne := rfl
  rw [hpeq]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).2⟩, hprod_eq⟩
  · have : Y_lo / subsetProd T < S.min' hne := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hprod_eq]; exact hYlo_lt)
    omega
  · exact (Nat.le_div_iff_mul_le hT_pos).mpr (by rw [← hprod_eq]; exact hYhi_le)

private lemma gap_band_T_le {x δ : ℝ}
    (hxpos : (0 : ℝ) < x) (hx1 : (1 : ℝ) ≤ x) (hlogx : (1000000000 : ℝ) ≤ Real.log x)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8)
    (hMR_x : ∀ L U : ℕ, x ^ ((1 : ℝ) / 20) / 2 ≤ (L : ℝ) → L ≤ U → (U : ℝ) ≤ x →
      (∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, (1 / (p : ℝ))) ≤
        Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) + 1 / 100000000)
    {T : Finset ℕ}
    (hTpos : 1 ≤ subsetProd T) (hTle : subsetProd T ≤ ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊) :
    (∑ p ∈ (Finset.Icc (⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊ / subsetProd T + 1)
        (⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊ / subsetProd T)).filter Nat.Prime, (1 / (p : ℝ))) ≤
      17 / 10000000 := by
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_lo := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
  set Y_hi := ⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊
  set L := Y_lo / subsetProd T
  set U := Y_hi / subsetProd T
  have hLU : L ≤ U := Nat.div_le_div_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  have hT_R : (subsetProd T : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
    (by exact_mod_cast hTle : (subsetProd T : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
  have hT_posR : (0 : ℝ) < (subsetProd T : ℝ) := Nat.cast_pos.mpr hTpos
  have hL_ge : x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ) - 2 ≤ (L : ℝ) := by
    have h1 : (Y_lo : ℝ) / (subsetProd T : ℝ) - 1 < (L : ℝ) := by
      have hq := Nat.div_add_mod Y_lo (subsetProd T)
      have hrem := Nat.mod_lt Y_lo hTpos
      have hlt1 : (Y_lo : ℝ) < (subsetProd T : ℝ) * ((L : ℝ) + 1) := by
        have : Y_lo < subsetProd T * (L + 1) := by dsimp only [L]; nlinarith
        exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hT_posR]; linarith only [hlt1]
    have h2 : (x ^ ((1 : ℝ) / 2 - 5 * δ) - 1) / (subsetProd T : ℝ) ≤ (Y_lo : ℝ) / (subsetProd T : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - 5 * δ))]) hT_posR.le
    have h3 : (1 : ℝ) / (subsetProd T : ℝ) ≤ 1 := (div_le_one hT_posR).mpr (by exact_mod_cast hTpos)
    linarith only [h1, h2, h3, (show (x ^ ((1 : ℝ) / 2 - 5 * δ) - 1) / (subsetProd T : ℝ) =
      x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ) - 1 / (subsetProd T : ℝ) by ring)]
  have hL_ge14 : x ^ ((1 : ℝ) / 14 - 11 * δ) / 2 ≤ (L : ℝ) := by
    have hdiv : x ^ ((1 : ℝ) / 14 - 11 * δ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ) := by
      rw [le_div_iff₀ hT_posR]
      calc x ^ ((1 : ℝ) / 14 - 11 * δ) * (subsetProd T : ℝ)
          ≤ x ^ ((1 : ℝ) / 14 - 11 * δ) * x ^ ((3 : ℝ) / 7 + 6 * δ) := mul_le_mul_of_nonneg_left hT_R (by positivity)
        _ = x ^ ((1 : ℝ) / 2 - 5 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have h4 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 14 - 11 * δ) := by
      rw [Real.rpow_def_of_pos hxpos]
      exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (4 : ℝ) ≤ Real.exp 1000).trans (Real.exp_le_exp.mpr (by nlinarith))
    linarith only [hL_ge, hdiv, h4]
  have hL_ge20 : x ^ ((1 : ℝ) / 20) / 2 ≤ (L : ℝ) :=
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)).trans hL_ge14
  have hU_le_div : (U : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) / (subsetProd T : ℝ) :=
    (Nat.cast_div_le (m := Y_hi) (n := subsetProd T) (α := ℝ)).trans
      (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hT_posR.le)
  have hU_le_x : (U : ℝ) ≤ x := hU_le_div.trans
    ((div_le_self (by positivity) (by exact_mod_cast hTpos)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x)))
  have hM := hMR_x L U hL_ge20 hLU hU_le_x
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge20
  have hUpos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le hLpos (by exact_mod_cast hLU)
  have hlogL_ge : (1 / 16 : ℝ) * Real.log x ≤ Real.log (L : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hL_ge14
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at h1
    nlinarith only [h1, hlogx, hδ, Real.log_two_lt_d9]
  have hlog_diff : Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 10 * δ * Real.log x + 1 := by
    rw [← Real.log_div hUpos.ne' hLpos.ne']
    have hrat : (U : ℝ) / (L : ℝ) ≤ x ^ (10 * δ) * 2 := by
      rw [div_le_iff₀ hLpos]
      have h1 : x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ) / 2 ≤ (L : ℝ) := by
        have h4 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ) := by
          have hdiv : x ^ ((1 : ℝ) / 14 - 11 * δ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ) := by
            rw [le_div_iff₀ hT_posR]
            calc _ ≤ x ^ ((1 : ℝ) / 14 - 11 * δ) * x ^ ((3 : ℝ) / 7 + 6 * δ) := mul_le_mul_of_nonneg_left hT_R (by positivity)
              _ = _ := by rw [← Real.rpow_add hxpos]; congr 1; ring
          have h4' : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 14 - 11 * δ) := by
            rw [Real.rpow_def_of_pos hxpos]
            exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (4 : ℝ) ≤ Real.exp 1000).trans (Real.exp_le_exp.mpr (by nlinarith))
          linarith only [hdiv, h4']
        linarith only [hL_ge, h4]
      calc (U : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) / (subsetProd T : ℝ) := hU_le_div
        _ = x ^ (10 * δ) * (x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ)) := by
            rw [← mul_div_assoc, ← Real.rpow_add hxpos]; congr 2; ring
        _ = x ^ (10 * δ) * 2 * (x ^ ((1 : ℝ) / 2 - 5 * δ) / (subsetProd T : ℝ) / 2) := by ring
        _ ≤ x ^ (10 * δ) * 2 * (L : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc Real.log ((U : ℝ) / (L : ℝ)) ≤ Real.log (x ^ (10 * δ) * 2) := Real.log_le_log (by positivity) hrat
      _ = 10 * δ * Real.log x + Real.log 2 := by rw [Real.log_mul (by positivity) (by norm_num), Real.log_rpow hxpos]
      _ ≤ 10 * δ * Real.log x + 1 := by linarith only [Real.log_two_lt_d9]
  have hlog_rat : Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) ≤ 165 / 100000000 := by
    have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith only [hlogL_ge, hlogx]
    have hlogU_pos : 0 < Real.log (U : ℝ) := lt_of_lt_of_le hlogL_pos (Real.log_le_log hLpos (by exact_mod_cast hLU))
    calc Real.log (Real.log (U : ℝ) / Real.log (L : ℝ))
        ≤ Real.log (U : ℝ) / Real.log (L : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hlogU_pos hlogL_pos)
      _ = (Real.log (U : ℝ) - Real.log (L : ℝ)) / Real.log (L : ℝ) := by field_simp [hlogL_pos.ne']
      _ ≤ (10 * δ * Real.log x + 1) / ((1 / 16 : ℝ) * Real.log x) :=
          div_le_div₀ (by positivity) hlog_diff (by positivity) hlogL_ge
      _ = 160 * δ + 16 / Real.log x := by field_simp [(by linarith : Real.log x ≠ 0)]; ring
      _ ≤ 160 * 1e-8 + 16 / 1000000000 := by
          have h1 : 16 / Real.log x ≤ 16 / 1000000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogx
          linarith only [hδ, h1]
      _ ≤ 165 / 100000000 := by norm_num
  linarith only [hM, hlog_rat]

/-- Unified upper bound on ALL Gap leaves (`Y_lo < subsetProd S ≤ Y_hi`, covering BOTH `GapEven`
and `GapOdd`!) with `3×` Selberg covering at `R_sel = ⌊x^{1/200}⌋₊`:
at most `(1 / 100) * x / Real.log x` for all `0 < δ ≤ 1e-8` and `x ≥ x₀`. -/
theorem gap_leaves_selberg_sum_le :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x δ : ℝ, x₀ ≤ x → 0 < δ → δ ≤ 1e-8 →
      ∀ z₀ : ℕ, 2 ≤ z₀ → (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 10) →
        let Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
        let Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
        let Y_lo := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
        let Y_hi := ⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊
        let P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
        let GapLeaves := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter
          (fun S => Y_lo < subsetProd S ∧ subsetProd S ≤ Y_hi)
        let R_sel := ⌊x ^ ((1 : ℝ) / 200)⌋₊
        (∑ S ∈ GapLeaves, ∑ m ∈ Finset.Icc 1 (3 * (⌊x⌋₊ / subsetProd S) + 3), selbergWeight R_sel m) ≤
          (1 / 100 : ℝ) * x / Real.log x := by
  obtain ⟨X_mr, hX_mr, hMR⟩ := mertens_log_ratio_upper
  refine ⟨max X_mr (Real.exp 1000000000),
    (exp_10_ge_10000.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x δ hx hδ0 hδ z₀ hz2 hz_le
  dsimp only
  have hx_mr : X_mr ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1000000000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (1000000000 : ℝ), hxe]
  have hlogx : (1000000000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
  set Y_lo := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
  set Y_hi := ⌊x ^ ((1 : ℝ) / 2 + 5 * δ)⌋₊
  set P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
  set GapLeaves := (P_a.powerset.filter (IsLeaf Y_a Y_b)).filter
    (fun S => Y_lo < subsetProd S ∧ subsetProd S ≤ Y_hi)
  set R_sel := ⌊x ^ ((1 : ℝ) / 200)⌋₊
  have hRsel_pos : 1 ≤ R_sel := Nat.le_floor (by
    rw [Real.rpow_def_of_pos hxpos]
    exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (1 : ℝ) ≤ Real.exp 1000).trans
      (Real.exp_le_exp.mpr (by linarith)))
  have hlogRsel : (1 / 200 : ℝ) * Real.log x ≤ Real.log ((R_sel + 1 : ℕ) : ℝ) := by
    have hlt : x ^ ((1 : ℝ) / 200) < ((R_sel + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    calc (1 / 200 : ℝ) * Real.log x = Real.log (x ^ ((1 : ℝ) / 200)) := (Real.log_rpow hxpos _).symm
      _ ≤ Real.log ((R_sel + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hlt.le
  -- Step 1: Apply `selbergWeight_sum_le` to each `S ∈ GapLeaves`:
  have hper_S : ∀ S ∈ GapLeaves,
      (∑ m ∈ Finset.Icc 1 (3 * (⌊x⌋₊ / subsetProd S) + 3), selbergWeight R_sel m) ≤
        600 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) + 2 * x ^ ((1 : ℝ) / 100) := by
    intro S hS
    refine (selbergWeight_sum_le R_sel (3 * (⌊x⌋₊ / subsetProd S) + 3) hRsel_pos).trans ?_
    have hM_le : ((3 * (⌊x⌋₊ / subsetProd S) + 3 : ℕ) : ℝ) ≤ 3 * (x / (subsetProd S : ℝ)) + 3 := by
      push_cast
      have h1 : ((⌊x⌋₊ / subsetProd S : ℕ) : ℝ) ≤ x / (subsetProd S : ℝ) :=
        (Nat.cast_div_le (m := ⌊x⌋₊) (n := subsetProd S) (α := ℝ)).trans
          (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))
      linarith only [h1]
    have h1 : ((3 * (⌊x⌋₊ / subsetProd S) + 3 : ℕ) : ℝ) / Real.log ((R_sel + 1 : ℕ) : ℝ) ≤
        600 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) + 600 / Real.log x := by
      calc _ ≤ (3 * (x / (subsetProd S : ℝ)) + 3) / ((1 / 200 : ℝ) * Real.log x) :=
            div_le_div₀ (by positivity) hM_le (by positivity) hlogRsel
        _ = 600 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) + 600 / Real.log x := by ring
    have h2 : (R_sel : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 100) := by
      calc (R_sel : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 200)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
        _ = x ^ ((1 : ℝ) / 100) := by rw [sq, ← Real.rpow_add hxpos]; norm_num
    have h3 : 600 / Real.log x ≤ x ^ ((1 : ℝ) / 100) := by
      have : 600 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact this.trans (Real.one_le_rpow hx1 (by norm_num))
    linarith only [h1, h2, h3]
  -- Step 2: Bound `GapLeaves.card ≤ Y_hi` using `setProd_injOn_powerset`!
  have hcard_Gap : (GapLeaves.card : ℝ) * (2 * x ^ ((1 : ℝ) / 100)) ≤ (1 / 1000 : ℝ) * x / Real.log x := by
    have hinj : Set.InjOn subsetProd (GapLeaves : Set (Finset ℕ)) := by
      have hsub : ∀ S ∈ GapLeaves, S ⊆ primeSetUpTo Y_a := fun S hS p hp => by
        have hpPa := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1 hp
        obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hpPa
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, (Finset.mem_Icc.mp hpI).2⟩, hpP⟩
      intro S₁ h1 S₂ h2 heq
      exact setProd_injOn_powerset Y_a (Finset.mem_powerset.mpr (hsub S₁ h1))
        (Finset.mem_powerset.mpr (hsub S₂ h2)) heq
    have hmaps : ∀ S ∈ GapLeaves, subsetProd S ∈ Finset.Icc 1 Y_hi := fun S hS => by
      have h1 := (Finset.mem_filter.mp hS).2
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    have hc : GapLeaves.card ≤ Y_hi := by
      calc GapLeaves.card = (GapLeaves.image subsetProd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 Y_hi).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ = Y_hi := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hcR : (GapLeaves.card : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) :=
      (by exact_mod_cast hc : (GapLeaves.card : ℝ) ≤ (Y_hi : ℝ)).trans (Nat.floor_le (by positivity))
    calc (GapLeaves.card : ℝ) * (2 * x ^ ((1 : ℝ) / 100))
        ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) * (2 * x ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = 2 * x ^ ((1 : ℝ) / 2 + 5 * δ + (1 : ℝ) / 100) := by rw [mul_left_comm, ← Real.rpow_add hxpos]
      _ ≤ (1 / 1000 : ℝ) * x / Real.log x := by
          rw [le_div_iff₀ (by linarith)]
          have hlog : 2000 * Real.log x ≤ x ^ ((1 : ℝ) / 4) := by
            rw [Real.rpow_def_of_pos hxpos]
            have hlin : 2000 * Real.log x ≤ (Real.log x * ((1 : ℝ) / 4)) ^ 2 / 2 := by nlinarith only [hlogx]
            have hexp2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := fun t ht => by
              have := Real.sum_le_exp_of_nonneg ht 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
            exact hlin.trans (hexp2 _ (by positivity))
          have h1 : x ^ ((1 : ℝ) / 2 + 5 * δ + (1 : ℝ) / 100) * (2000 * Real.log x) ≤
              x ^ ((1 : ℝ) / 2 + 5 * δ + (1 : ℝ) / 100) * x ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          have h2 : x ^ ((1 : ℝ) / 2 + 5 * δ + (1 : ℝ) / 100) * x ^ ((1 : ℝ) / 4) ≤ x := by
            rw [← Real.rpow_add hxpos]
            exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x)
          linarith only [h1, h2]
  -- Step 3: Bound `∑ S ∈ GapLeaves, 1 / subsetProd S` by grouping by `T = subsetParent S`!
  set P_big := (Finset.Icc (⌊x ^ ((1 : ℝ) / 15)⌋₊ + 1) Y_a).filter Nat.Prime
  set T_set := (Finset.Icc 1 6).biUnion (fun k => (P_big.powersetCard k).filter (fun T => subsetProd T ≤ Y_a))
  have hS_decomp : ∀ S ∈ GapLeaves,
      subsetParent S ∈ T_set ∧
      ∀ h : S.Nonempty, S.min' h ∈ (Finset.Icc (Y_lo / subsetProd (subsetParent S) + 1)
          (Y_hi / subsetProd (subsetParent S))).filter Nat.Prime ∧
        subsetProd S = S.min' h * subsetProd (subsetParent S) := fun S hS =>
    gap_leaf_decomp hxpos hx1 hlogx hδ0 hδ hS
  have hband_T : ∀ T ∈ T_set,
      (∑ p ∈ (Finset.Icc (Y_lo / subsetProd T + 1) (Y_hi / subsetProd T)).filter Nat.Prime, (1 / (p : ℝ))) ≤
        17 / 10000000 := fun T hT => by
    obtain ⟨k, _, hTf⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨hTpow, hTle⟩ := Finset.mem_filter.mp hTf
    have hTsub : T ⊆ P_big := (Finset.mem_powersetCard.mp hTpow).1
    have hTpos : 1 ≤ subsetProd T := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hTsub hq)).2.pos
    exact gap_band_T_le hxpos hx1 hlogx hδ0 hδ (hMR x hx_mr) hTpos hTle
  -- Bound `∑ T ∈ T_set, 1 / subsetProd T ≤ 82 / 10`:
  have hPbig_mert : (∑ p ∈ P_big, (1 / (p : ℝ))) ≤ 22 / 10 := by
    have hL_ge20 : x ^ ((1 : ℝ) / 20) / 2 ≤ (⌊x ^ ((1 : ℝ) / 15)⌋₊ : ℝ) := by
      have h1 : x ^ ((1 : ℝ) / 15) / 2 ≤ (⌊x ^ ((1 : ℝ) / 15)⌋₊ : ℝ) := by
        have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 15) := by
          rw [Real.rpow_def_of_pos hxpos]
          exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans (Real.exp_le_exp.mpr (by linarith))
        linarith only [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 15)), h2]
      exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)).trans h1
    have hLU : ⌊x ^ ((1 : ℝ) / 15)⌋₊ ≤ Y_a :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hYa_x : (Y_a : ℝ) ≤ x :=
      (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
    have hM := hMR x hx_mr ⌊x ^ ((1 : ℝ) / 15)⌋₊ Y_a hL_ge20 hLU hYa_x
    have hlogL : (1 / 16 : ℝ) * Real.log x ≤ Real.log (⌊x ^ ((1 : ℝ) / 15)⌋₊ : ℝ) := by
      have h1 : x ^ ((1 : ℝ) / 15) / 2 ≤ (⌊x ^ ((1 : ℝ) / 15)⌋₊ : ℝ) := by
        have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 15) := by
          rw [Real.rpow_def_of_pos hxpos]
          exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans (Real.exp_le_exp.mpr (by linarith))
        linarith only [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 15)), h2]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at h2
      linarith only [h2, hlogx, Real.log_two_lt_d9]
    have hlogU : Real.log (Y_a : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by
      have hY_pos : (0 : ℝ) < (Y_a : ℝ) := lt_of_lt_of_le (by positivity) (hL_ge20.trans (by exact_mod_cast hLU))
      calc Real.log (Y_a : ℝ) ≤ Real.log (x ^ ((1 : ℝ) / 2)) :=
            Real.log_le_log hY_pos ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
        _ = (1 / 2 : ℝ) * Real.log x := Real.log_rpow hxpos _
    have hrat : Real.log (Y_a : ℝ) / Real.log (⌊x ^ ((1 : ℝ) / 15)⌋₊ : ℝ) ≤ 8 := by
      calc _ ≤ ((1 / 2 : ℝ) * Real.log x) / ((1 / 16 : ℝ) * Real.log x) :=
            div_le_div₀ (by positivity) hlogU (by positivity) hlogL
        _ = 8 := by field_simp [(by linarith : Real.log x ≠ 0)]; norm_num
    have hlog8 : Real.log 8 ≤ 21 / 10 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hlog_pos : 0 < Real.log (Y_a : ℝ) / Real.log (⌊x ^ ((1 : ℝ) / 15)⌋₊ : ℝ) :=
      div_pos (lt_of_lt_of_le (by linarith only [hlogL, hlogx]) (Real.log_le_log (lt_of_lt_of_le (by positivity) hL_ge20) (by exact_mod_cast hLU)))
        (by linarith only [hlogL, hlogx])
    linarith only [hM, (Real.log_le_log hlog_pos hrat).trans hlog8]
  have hT_sum : (∑ T ∈ T_set, (1 / (subsetProd T : ℝ))) ≤ 82 / 10 := by
    have h1 : (∑ T ∈ T_set, (1 / (subsetProd T : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 6, ∑ T ∈ P_big.powersetCard k, (1 / (setProd T : ℝ)) := by
      refine (sum_biUnion_le_of_nonneg (f := fun T => (1 / (subsetProd T : ℝ))) fun _ => by positivity).trans ?_
      exact Finset.sum_le_sum fun k _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have h2 : ∀ k ∈ Finset.Icc 1 6, (∑ T ∈ P_big.powersetCard k, (1 / (setProd T : ℝ))) ≤
        (22 / 10 : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ) := fun k _ => by
      have hfac_pos : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [le_div_iff₀ hfac_pos, mul_comm]
      exact (factorial_mul_sum_inv_setProd_le P_big (fun p hp => (Finset.mem_filter.mp hp).2.pos) k).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hPbig_mert k)
    refine h1.trans ((Finset.sum_le_sum h2).trans ?_)
    rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    simp [Nat.factorial]; norm_num
  -- Combine `hS_decomp`, `hband_T`, `hT_sum` to bound `∑ S ∈ GapLeaves, 1 / subsetProd S ≤ 15 / 1000000`!
  have hGap_inv : (∑ S ∈ GapLeaves, (1 / (subsetProd S : ℝ))) ≤ 15 / 1000000 := by
    let φ : Finset ℕ → Σ _T : Finset ℕ, ℕ := fun S => if h : S.Nonempty then ⟨subsetParent S, S.min' h⟩ else ⟨∅, 0⟩
    have hφ_inj : Set.InjOn φ (GapLeaves : Set (Finset ℕ)) := by
      intro S₁ h1 S₂ h2 heq
      have hne1 : S₁.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      have hne2 : S₂.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
      dsimp only [φ] at heq; rw [dite_eq_left hne1, dite_eq_left hne2] at heq
      have hpar_eq : subsetParent S₁ = subsetParent S₂ := congrArg Sigma.fst heq
      have hmin_eq : S₁.min' hne1 = S₂.min' hne2 := congrArg Sigma.snd heq
      have hrec1 : insert (S₁.min' hne1) (subsetParent S₁) = S₁ := by
        unfold subsetParent; rw [dite_eq_left hne1]; exact Finset.insert_erase (Finset.min'_mem S₁ hne1)
      have hrec2 : insert (S₂.min' hne2) (subsetParent S₂) = S₂ := by
        unfold subsetParent; rw [dite_eq_left hne2]; exact Finset.insert_erase (Finset.min'_mem S₂ hne2)
      rw [← hrec1, ← hrec2, hpar_eq, hmin_eq]
    let PairsG := T_set.sigma (fun T => (Finset.Icc (Y_lo / subsetProd T + 1) (Y_hi / subsetProd T)).filter Nat.Prime)
    have hmaps : ∀ S ∈ GapLeaves, φ S ∈ PairsG := by
      intro S hS
      have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
      have hd := hS_decomp S hS
      dsimp only [φ]; rw [dite_eq_left hne]
      exact Finset.mem_sigma.mpr ⟨hd.1, (hd.2 hne).1⟩
    calc ∑ S ∈ GapLeaves, (1 / (subsetProd S : ℝ))
        = ∑ S ∈ GapLeaves, (1 / ((subsetProd (φ S).1 : ℝ) * ((φ S).2 : ℝ))) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
          dsimp only [φ]; rw [dite_eq_left hne, (hS_decomp S hS).2 hne |>.2]; push_cast; ring
      _ ≤ ∑ w ∈ PairsG, (1 / ((subsetProd w.1 : ℝ) * (w.2 : ℝ))) :=
          sum_le_sum_of_inj_maps (f := fun w : Σ _T : Finset ℕ, ℕ => (1 / ((subsetProd w.1 : ℝ) * (w.2 : ℝ))))
            hφ_inj hmaps fun _ _ => by positivity
      _ = ∑ T ∈ T_set, (1 / (subsetProd T : ℝ)) *
            ∑ p ∈ (Finset.Icc (Y_lo / subsetProd T + 1) (Y_hi / subsetProd T)).filter Nat.Prime, (1 / (p : ℝ)) := by
          dsimp only [PairsG]; rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ T ∈ T_set, (1 / (subsetProd T : ℝ)) * (17 / 10000000 : ℝ) :=
          Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hband_T T hT) (by positivity)
      _ = (∑ T ∈ T_set, (1 / (subsetProd T : ℝ))) * (17 / 10000000 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (82 / 10 : ℝ) * (17 / 10000000 : ℝ) := mul_le_mul_of_nonneg_right hT_sum (by norm_num)
      _ ≤ 15 / 1000000 := by norm_num
  -- Final assembly!
  calc ∑ S ∈ GapLeaves, ∑ m ∈ Finset.Icc 1 (3 * (⌊x⌋₊ / subsetProd S) + 3), selbergWeight R_sel m
      ≤ ∑ S ∈ GapLeaves, (600 * (1 / (subsetProd S : ℝ)) * (x / Real.log x) + 2 * x ^ ((1 : ℝ) / 100)) :=
        Finset.sum_le_sum hper_S
    _ = 600 * (∑ S ∈ GapLeaves, (1 / (subsetProd S : ℝ))) * (x / Real.log x) +
          (GapLeaves.card : ℝ) * (2 * x ^ ((1 : ℝ) / 100)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 600 * (15 / 1000000 : ℝ) * (x / Real.log x) + (1 / 1000 : ℝ) * x / Real.log x := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGap_inv (by norm_num : (0 : ℝ) ≤ 600)) (by positivity : 0 ≤ x / Real.log x)
        linarith only [h1, hcard_Gap]
    _ = (1 / 100 : ℝ) * x / Real.log x := by ring

/-! ### 5. Step-1 Gap 1B Selberg upper bound (`≤ 0.005 * x / log x`) -/

/-- Upper bound on Step-1 Gap 1B primes `p ∈ (Y_lo, √x]` with `3×` Selberg covering
at `R_sel = ⌊x^{1/200}⌋₊`: at most `(5 / 1000) * x / Real.log x`. -/
theorem step1_gap1B_selberg_sum_le :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x δ : ℝ, x₀ ≤ x → 0 < δ → δ ≤ 1e-8 →
      let Y_lo := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
      let R_sel := ⌊x ^ ((1 : ℝ) / 200)⌋₊
      (∑ p ∈ (Finset.Icc (Y_lo + 1) ⌊Real.sqrt x⌋₊).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 1 (3 * (⌊x⌋₊ / p) + 3), selbergWeight R_sel m) ≤
          (5 / 1000 : ℝ) * x / Real.log x := by
  obtain ⟨X_mr, hX_mr, hMR⟩ := mertens_log_ratio_upper
  refine ⟨max X_mr (Real.exp 1000000000),
    (exp_10_ge_10000.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x δ hx hδ0 hδ
  dsimp only
  have hx_mr : X_mr ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1000000000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (1000000000 : ℝ), hxe]
  have hlogx : (1000000000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  set Y_lo := ⌊x ^ ((1 : ℝ) / 2 - 5 * δ)⌋₊
  set U := ⌊Real.sqrt x⌋₊
  set R_sel := ⌊x ^ ((1 : ℝ) / 200)⌋₊
  have hRsel_pos : 1 ≤ R_sel := Nat.le_floor (by
    rw [Real.rpow_def_of_pos hxpos]
    exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (1 : ℝ) ≤ Real.exp 1000).trans
      (Real.exp_le_exp.mpr (by linarith)))
  have hlogRsel : (1 / 200 : ℝ) * Real.log x ≤ Real.log ((R_sel + 1 : ℕ) : ℝ) := by
    have hlt : x ^ ((1 : ℝ) / 200) < ((R_sel + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    calc (1 / 200 : ℝ) * Real.log x = Real.log (x ^ ((1 : ℝ) / 200)) := (Real.log_rpow hxpos _).symm
      _ ≤ Real.log ((R_sel + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hlt.le
  have hper_p : ∀ p ∈ (Finset.Icc (Y_lo + 1) U).filter Nat.Prime,
      (∑ m ∈ Finset.Icc 1 (3 * (⌊x⌋₊ / p) + 3), selbergWeight R_sel m) ≤
        600 * (1 / (p : ℝ)) * (x / Real.log x) + 2 * x ^ ((1 : ℝ) / 100) := fun p _ => by
    refine (selbergWeight_sum_le R_sel (3 * (⌊x⌋₊ / p) + 3) hRsel_pos).trans ?_
    have hM_le : ((3 * (⌊x⌋₊ / p) + 3 : ℕ) : ℝ) ≤ 3 * (x / (p : ℝ)) + 3 := by
      push_cast
      have h1 : ((⌊x⌋₊ / p : ℕ) : ℝ) ≤ x / (p : ℝ) :=
        (Nat.cast_div_le (m := ⌊x⌋₊) (n := p) (α := ℝ)).trans
          (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))
      linarith only [h1]
    have h1 : ((3 * (⌊x⌋₊ / p) + 3 : ℕ) : ℝ) / Real.log ((R_sel + 1 : ℕ) : ℝ) ≤
        600 * (1 / (p : ℝ)) * (x / Real.log x) + 600 / Real.log x := by
      calc _ ≤ (3 * (x / (p : ℝ)) + 3) / ((1 / 200 : ℝ) * Real.log x) :=
            div_le_div₀ (by positivity) hM_le (by positivity) hlogRsel
        _ = 600 * (1 / (p : ℝ)) * (x / Real.log x) + 600 / Real.log x := by ring
    have h2 : (R_sel : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 100) := by
      calc (R_sel : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 200)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
        _ = x ^ ((1 : ℝ) / 100) := by rw [sq, ← Real.rpow_add hxpos]; norm_num
    have h3 : 600 / Real.log x ≤ x ^ ((1 : ℝ) / 100) := by
      have : 600 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact this.trans (Real.one_le_rpow hx1 (by norm_num))
    linarith only [h1, h2, h3]
  have hYlo_half : x ^ ((1 : ℝ) / 2 - 5 * δ) / 2 ≤ (Y_lo : ℝ) := by
    have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := by
      rw [Real.rpow_def_of_pos hxpos]
      exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    linarith only [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - 5 * δ)), h2]
  have hYlo_ge20 : x ^ ((1 : ℝ) / 20) / 2 ≤ (Y_lo : ℝ) :=
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)).trans hYlo_half
  have hLU : Y_lo ≤ U := Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.sqrt_eq_rpow x).symm)
  have hU_x : (U : ℝ) ≤ x := (Nat.floor_le (Real.sqrt_nonneg x)).trans
    ((Real.sqrt_eq_rpow x).le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)))
  have hM := hMR x hx_mr Y_lo U hYlo_ge20 hLU hU_x
  have hband : (∑ p ∈ (Finset.Icc (Y_lo + 1) U).filter Nat.Prime, (1 / (p : ℝ))) ≤ 1 / 1000000 := by
    have hLpos : (0 : ℝ) < (Y_lo : ℝ) := lt_of_lt_of_le (by positivity) hYlo_ge20
    have hUpos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le hLpos (by exact_mod_cast hLU)
    have hlogL : (1 / 3 : ℝ) * Real.log x ≤ Real.log (Y_lo : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hYlo_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at h1
      nlinarith only [h1, hlogx, hδ, Real.log_two_lt_d9]
    have hlogU : Real.log (U : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by
      calc Real.log (U : ℝ) ≤ Real.log (x ^ ((1 : ℝ) / 2)) :=
            Real.log_le_log hUpos ((Nat.floor_le (Real.sqrt_nonneg x)).trans (Real.sqrt_eq_rpow x).le)
        _ = (1 / 2 : ℝ) * Real.log x := Real.log_rpow hxpos _
    have hlogL_lo : ((1 : ℝ) / 2 - 5 * δ) * Real.log x - 1 ≤ Real.log (Y_lo : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hYlo_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at h1
      linarith only [h1, Real.log_two_lt_d9]
    have hlogL_pos : 0 < Real.log (Y_lo : ℝ) := by linarith only [hlogL, hlogx]
    have hlogU_pos : 0 < Real.log (U : ℝ) := lt_of_lt_of_le hlogL_pos (Real.log_le_log hLpos (by exact_mod_cast hLU))
    have hrat : Real.log (Real.log (U : ℝ) / Real.log (Y_lo : ℝ)) ≤ 5 / 10000000 := by
      calc Real.log (Real.log (U : ℝ) / Real.log (Y_lo : ℝ))
          ≤ Real.log (U : ℝ) / Real.log (Y_lo : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hlogU_pos hlogL_pos)
        _ = (Real.log (U : ℝ) - Real.log (Y_lo : ℝ)) / Real.log (Y_lo : ℝ) := by field_simp [hlogL_pos.ne']
        _ ≤ (5 * δ * Real.log x + 1) / ((1 / 3 : ℝ) * Real.log x) :=
            div_le_div₀ (by positivity) (by linarith only [hlogU, hlogL_lo]) (by positivity) hlogL
        _ = 15 * δ + 3 / Real.log x := by field_simp [(by linarith : Real.log x ≠ 0)]; ring
        _ ≤ 15 * 1e-8 + 3 / 1000000000 := by
            have h1 : 3 / Real.log x ≤ 3 / 1000000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogx
            linarith only [hδ, h1]
        _ ≤ 5 / 10000000 := by norm_num
    linarith only [hM, hrat]
  have hcard_err : (((Finset.Icc (Y_lo + 1) U).filter Nat.Prime).card : ℝ) * (2 * x ^ ((1 : ℝ) / 100)) ≤
      (1 / 1000 : ℝ) * x / Real.log x := by
    have hc : ((Finset.Icc (Y_lo + 1) U).filter Nat.Prime).card ≤ U :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have hcR : (((Finset.Icc (Y_lo + 1) U).filter Nat.Prime).card : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
      (by exact_mod_cast hc : _ ≤ (U : ℝ)).trans ((Nat.floor_le (Real.sqrt_nonneg x)).trans (Real.sqrt_eq_rpow x).le)
    calc _ ≤ x ^ ((1 : ℝ) / 2) * (2 * x ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = 2 * x ^ ((51 : ℝ) / 100) := by rw [mul_left_comm, ← Real.rpow_add hxpos]; norm_num
      _ ≤ (1 / 1000 : ℝ) * x / Real.log x := by
          rw [le_div_iff₀ (by linarith)]
          have hlog : 2000 * Real.log x ≤ x ^ ((49 : ℝ) / 100) := by
            rw [Real.rpow_def_of_pos hxpos]
            have hlin : 2000 * Real.log x ≤ (Real.log x * ((49 : ℝ) / 100)) ^ 2 / 2 := by nlinarith only [hlogx]
            have hexp2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := fun t ht => by
              have := Real.sum_le_exp_of_nonneg ht 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
            exact hlin.trans (hexp2 _ (by positivity))
          have h1 : x ^ ((51 : ℝ) / 100) * (2000 * Real.log x) ≤ x ^ ((51 : ℝ) / 100) * x ^ ((49 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          have h2 : x ^ ((51 : ℝ) / 100) * x ^ ((49 : ℝ) / 100) = x := by
            rw [← Real.rpow_add hxpos]; norm_num
          linarith only [h1, h2]
  calc _ ≤ ∑ p ∈ (Finset.Icc (Y_lo + 1) U).filter Nat.Prime, (600 * (1 / (p : ℝ)) * (x / Real.log x) + 2 * x ^ ((1 : ℝ) / 100)) :=
        Finset.sum_le_sum hper_p
    _ = 600 * (∑ p ∈ (Finset.Icc (Y_lo + 1) U).filter Nat.Prime, (1 / (p : ℝ))) * (x / Real.log x) +
          (((Finset.Icc (Y_lo + 1) U).filter Nat.Prime).card : ℝ) * (2 * x ^ ((1 : ℝ) / 100)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 600 * (1 / 1000000 : ℝ) * (x / Real.log x) + (1 / 1000 : ℝ) * x / Real.log x := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hband (by norm_num : (0 : ℝ) ≤ 600)) (by positivity : 0 ≤ x / Real.log x)
        linarith only [h1, hcard_err]
    _ ≤ (5 / 1000 : ℝ) * x / Real.log x := by
        have : 0 ≤ x / Real.log x := by positivity
        have h1 : (600 * (1 / 1000000 : ℝ) + 1 / 1000) * (x / Real.log x) ≤ (5 / 1000 : ℝ) * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (by norm_num) this
        linarith only [h1, (show (1 / 1000 : ℝ) * x / Real.log x = (1 / 1000 : ℝ) * (x / Real.log x) by ring),
          (show (5 / 1000 : ℝ) * x / Real.log x = (5 / 1000 : ℝ) * (x / Real.log x) by ring)]

end
end MaynardPascadi.Part1Harman
