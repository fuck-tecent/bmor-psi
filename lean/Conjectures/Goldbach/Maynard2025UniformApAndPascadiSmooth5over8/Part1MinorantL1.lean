import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1MinorantLower

/-!
`Part1Minorant`: Complete `L¹` AP-discrepancy estimates for all components of `harmanMinorant`
over clean dyadic moduli `(D, R)`, Markov exceptional-set construction, and the full proof of
**Part 1 (`part1_theorem`, Maynard 2025 III Corollary 1.4)**!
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

/-! ### 1. General helpers: signed-norm linearization, `Nat.log 2` bounds, and `CleanModuli` -/

/-- Exact signed-norm identity turning `∑ d ∈ D_set, ∑ r ∈ R_set d, |f d r|` into the complex
norm of a `‖c d r‖ ≤ 1`-weighted double sum. -/
lemma abs_sum_eq_norm_signed {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ} (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ D_set, ∑ r ∈ R_set d, |f d r|) =
      ‖∑ d ∈ D_set, ∑ r ∈ R_set d,
        (if 0 ≤ f d r then (1 : ℂ) else -1) * (f d r : ℂ)‖ := by
  have hpt : ∀ d r, (if 0 ≤ f d r then (1 : ℂ) else -1) * (f d r : ℂ) = ((|f d r| : ℝ) : ℂ) := by
    intro d r
    by_cases h : 0 ≤ f d r
    · rw [ite_eq_left h, one_mul, abs_of_nonneg h]
    · rw [ite_eq_right h, abs_of_neg (not_le.mp h)]; push_cast; ring
  simp_rw [hpt, ← Complex.ofReal_sum]
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]

/-- Sign coefficients `if 0 ≤ f d r then 1 else -1` have complex norm `≤ 1`. -/
lemma norm_sign_coeff_le_one (r : ℝ) : ‖if 0 ≤ r then (1 : ℂ) else -1‖ ≤ 1 := by
  split_ifs <;> simp

/-- Clean dyadic moduli package matching `part1_gap1B_box_L1_bound` and `part1_type2_box_L1_bound`. -/
structure CleanModuli (x δ A : ℝ) (D R : ℕ)
    (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ) : Prop where
  hD1 : 1 ≤ D
  hR1 : 1 ≤ R
  hD_lo : x ^ ((2 : ℝ) / 5 + 5 * δ) / 2 ≤ (D : ℝ)
  hD_hi : (D : ℝ) ≤ x ^ ((3 : ℝ) / 7) * (Real.log x) ^ (6 * A + 24)
  hDR_lo : x ^ ((1 : ℝ) / 2 - 2 * δ) / 4 ≤ (D : ℝ) * (R : ℝ)
  hDR_hi : (D : ℝ) * (R : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ)
  hD_sub : D_set ⊆ Finset.Icc D (2 * D)
  hR_sub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r => Squarefree r ∧ d.Coprime r)
  hD_div : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4)
  hR_div : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ (Real.log x) ^ (A + 4)
  ha_cop : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r)

/-- Elementary `Nat.log 2 n + 1 ≤ 3 * Real.log x` whenever `n ≤ 2 * ⌊x⌋₊` and `x ≥ exp 100000`. -/
lemma natLog2_add_one_le_three_log {x : ℝ} (hxe : Real.exp 100000 ≤ x) {n : ℕ} (hn : n ≤ 2 * hNhi x) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  by_cases hn0 : n = 0
  · subst hn0; simp; linarith only [hlogx]
  · have h2pow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn0
    have hn_le : (n : ℝ) ≤ 2 * x := by
      calc (n : ℝ) ≤ ((2 * hNhi x : ℕ) : ℝ) := by exact_mod_cast hn
        _ = 2 * (hNhi x : ℝ) := by push_cast; ring
        _ ≤ 2 * x := mul_le_mul_of_nonneg_left (Nat.floor_le hxpos.le) two_pos.le
    have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (2 * x) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ)) (h2pow.trans hn_le)
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog2x : Real.log (2 * x) ≤ Real.log x + 1 := by
      rw [Real.log_mul two_pos.ne' hxpos.ne']
      linarith only [Real.log_two_lt_d9]
    have hnat_le : (Nat.log 2 n : ℝ) ≤ 2 * Real.log x + 2 := by
      have h1 : (Nat.log 2 n : ℝ) * (1 / 2 : ℝ) ≤ Real.log x + 1 :=
        (mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)).trans (hlog_pow.trans hlog2x)
      linarith only [h1]
    push_cast; linarith only [hnat_le, hlogx]

/-- Upper bound `(hJgrid x : ℝ) ≤ 8 * (Real.log x) ^ 4` for `x ≥ exp 100000`. -/
lemma hJgrid_le_eight_log4 {x : ℝ} (hxe : Real.exp 100000 ≤ x) :
    (hJgrid x : ℝ) ≤ 8 * (Real.log x) ^ 4 := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have h1 : ((⌈(Real.log x) ^ 3⌉₊ : ℕ) : ℝ) ≤ 2 * (Real.log x) ^ 3 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log x) ^ 3)
    have h3 : (1 : ℝ) ≤ (Real.log x) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx]
      nlinarith only [hsq, hlogx]
    linarith only [hlt, h3]
  have h2 : ((Nat.log 2 (2 * hNhi x) + 2 : ℕ) : ℝ) ≤ 4 * Real.log x := by
    have h3 := natLog2_add_one_le_three_log hxe (le_refl (2 * hNhi x))
    push_cast at h3 ⊢; linarith only [h3, hlogx]
  unfold hJgrid; push_cast
  calc ((⌈(Real.log x) ^ 3⌉₊ : ℕ) : ℝ) * ((Nat.log 2 (2 * hNhi x) : ℝ) + 2)
      ≤ (2 * (Real.log x) ^ 3) * (4 * Real.log x) := by
        have h2' : (Nat.log 2 (2 * hNhi x) : ℝ) + 2 ≤ 4 * Real.log x := by
          simpa [Nat.cast_add] using h2
        exact mul_le_mul h1 h2' (by positivity) (by positivity)
    _ = 8 * (Real.log x) ^ 4 := by ring

/-- Upper bound `(hJgap x : ℝ) ≤ 40 * Real.log x` for `x ≥ exp 100000`. -/
lemma hJgap_le_forty_log {x : ℝ} (hxe : Real.exp 100000 ≤ x) :
    (hJgap x : ℝ) ≤ 40 * Real.log x := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have h3 := natLog2_add_one_le_three_log hxe (le_refl (2 * hNhi x))
  unfold hJgap; push_cast at h3 ⊢; linarith only [h3, hlogx]

/-- Upper bound on the number of clean `(d, r)` pairs: `∑ d ∈ D_set, (R_set d).card ≤ 4 * D * R`. -/
lemma card_clean_pairs_le {x δ A : ℝ} {D R : ℕ} {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
    {a : ℕ → ℕ → ℤ} (hc : CleanModuli x δ A D R D_set R_set a) :
    (∑ d ∈ D_set, ((R_set d).card : ℝ)) ≤ 4 * (D : ℝ) * (R : ℝ) := by
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have h1 : D_set.card ≤ 2 * D :=
      (Finset.card_le_card hc.hD_sub).trans (by rw [Nat.card_Icc]; have := hc.hD1; omega)
    exact_mod_cast h1
  have hRcard : ∀ d ∈ D_set, ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := fun d hd => by
    have h1 : (R_set d).card ≤ 2 * R :=
      (Finset.card_le_card ((hc.hR_sub d hd).trans (Finset.filter_subset _ _))).trans
        (by rw [Nat.card_Icc]; have := hc.hR1; omega)
    exact_mod_cast h1
  calc _ ≤ ∑ _d ∈ D_set, (2 * (R : ℝ)) := Finset.sum_le_sum hRcard
    _ = (D_set.card : ℝ) * (2 * (R : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (D : ℝ)) * (2 * (R : ℝ)) := mul_le_mul_of_nonneg_right hDcard (by positivity)
    _ = 4 * (D : ℝ) * (R : ℝ) := by ring

/-! ### 2. Component 1: `L¹` AP-discrepancy for `wUnf` (elementary Brun Type I!) -/

/-- Exact bijection between multiples `n = D₀ * k ∈ (L, U]` satisfying `Q n` and
`k ∈ (L / D₀, U / D₀]` satisfying `Q (D₀ * k)`. -/
lemma sum_Icc_dvd_indicator_eq {N_max L U D₀ : ℕ} (hD₀ : 1 ≤ D₀) (hU : U ≤ N_max)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ n ∈ (Finset.Icc 1 N_max).filter Q,
        if n ∈ Finset.Icc (L + 1) U ∧ D₀ ∣ n then (1 : ℝ) else 0) =
      (((Finset.Icc (L / D₀ + 1) (U / D₀)).filter (fun k : ℕ => Q (D₀ * k))).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  symm
  refine Finset.card_bij (fun k _ => D₀ * k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkI, hQk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkI
    have hLlt : L < D₀ * k := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hD₀).mp (by omega)
    have hUge : D₀ * k ≤ U := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hD₀).mp hk2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hUge.trans hU⟩, hQk⟩,
      ⟨Finset.mem_Icc.mpr ⟨by omega, hUge⟩, ⟨k, rfl⟩⟩⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hD₀ heq
  · intro n hn
    obtain ⟨hnQ, hnLU, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hQn⟩ := Finset.mem_filter.mp hnQ
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnLU
    refine ⟨n / D₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, Nat.mul_div_cancel' hdvd⟩
    · have h1 : L / D₀ < n / D₀ := (Nat.div_lt_iff_lt_mul hD₀).mpr (by rw [Nat.div_mul_cancel hdvd]; omega)
      omega
    · exact Nat.div_le_div_right hn2
    · rwa [Nat.mul_div_cancel' hdvd]

/-- Pointwise AP-discrepancy bound `|Part1MinorantDef.apDisc| ≤ 2` for multiples of `D₀` in `(L, U]`. -/
lemma abs_apDisc_Icc_dvd_le {N_max L U D₀ q : ℕ} {a : ℤ}
    (hD₀ : 1 ≤ D₀) (hU : U ≤ N_max) (hq : 1 ≤ q) (ha : (a.natAbs).Coprime q) :
    |Part1MinorantDef.apDisc N_max (fun n => if n ∈ Finset.Icc (L + 1) U ∧ D₀ ∣ n then (1 : ℝ) else 0) q a| ≤ 2 := by
  unfold Part1MinorantDef.apDisc; dsimp only
  rw [sum_Icc_dvd_indicator_eq hD₀ hU (fun n => (q : ℤ) ∣ ((n : ℤ) - a)),
    sum_Icc_dvd_indicator_eq hD₀ hU (fun n => n.Coprime q), one_div_mul_eq_div]
  exact ap_discrepancy_Icc_mul_pointwise D₀ (L / D₀) (U / D₀) q a hq ha

/-- Pointwise AP-discrepancy bound for `wUnf x δ`:
`|Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) q a| ≤ 2 * (hYa x δ : ℝ) * ((hZ0 x : ℝ) ^ (2 * hKbrun x))`. -/
lemma abs_apDisc_wUnf_le {x δ : ℝ} (hp : HarmanParamsOk x δ) {q : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (ha : (a.natAbs).Coprime q) :
    |Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) q a| ≤ 2 * (hYa x δ : ℝ) * ((hZ0 x : ℝ) ^ (2 * hKbrun x)) := by
  -- Express `wUnf x δ n` as a linear combination of `1_{n ∈ Icc (hNlo+1) (hNhi) ∧ (subsetProd S * setProd s) ∣ n}`:
  have hw_eq : ∀ n : ℕ, wUnf x δ n =
      ∑ S ∈ hUnf x δ,
        ∑ s ∈ (primeSetUpTo (hZ0 x)).powerset.filter
            (fun s => s.card ≤ if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x),
          ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ s.card) *
            (if n ∈ Finset.Icc (hNlo x + 1) (hNhi x) ∧ (subsetProd S * setProd s) ∣ n then (1 : ℝ) else 0) := by
    intro n
    unfold wUnf
    by_cases hn : n ∈ Finset.Icc (hNlo x + 1) (hNhi x)
    · rw [ite_eq_left hn]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_pow : S ∈ (hPa x δ).powerset := (Finset.mem_filter.mp hS).1
      have hS_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset hS_pow
      unfold brunSieve
      by_cases hdvd : subsetProd S ∣ n
      · rw [ite_eq_left hdvd]
        have hfilt : (primeSetUpTo (hZ0 x)).powerset.filter
              (fun s => s.card ≤ (if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x) ∧
                setProd s ∣ n / subsetProd S) =
            ((primeSetUpTo (hZ0 x)).powerset.filter
              (fun s => s.card ≤ if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x)).filter
              (fun s => setProd s ∣ n / subsetProd S) := by
          ext s; simp only [Finset.mem_filter, and_assoc]
        rw [hfilt, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hiff : setProd s ∣ n / subsetProd S ↔ (subsetProd S * setProd s) ∣ n :=
          Nat.dvd_div_iff_mul_dvd hdvd
        by_cases hsd : setProd s ∣ n / subsetProd S
        · rw [ite_eq_left hsd, ite_eq_left ⟨hn, hiff.mp hsd⟩, mul_one]
        · rw [ite_eq_right hsd, ite_eq_right (fun h => hsd (hiff.mpr h.2)), mul_zero, mul_zero]
      · rw [ite_eq_right hdvd, mul_zero]
        symm; refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right (fun h => hdvd (dvd_trans ⟨setProd s, rfl⟩ h.2)), mul_zero]
    · rw [ite_eq_right hn]
      symm; refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right (fun h => hn h.1), mul_zero]
  have hfn : wUnf x δ = fun n =>
      ∑ S ∈ hUnf x δ,
        ∑ s ∈ (primeSetUpTo (hZ0 x)).powerset.filter
            (fun s => s.card ≤ if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x),
          ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ s.card) *
            (if n ∈ Finset.Icc (hNlo x + 1) (hNhi x) ∧ (subsetProd S * setProd s) ∣ n then (1 : ℝ) else 0) :=
    funext hw_eq
  rw [hfn, apDisc_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- Bound `#(hUnf x δ) ≤ hYa x δ`:
  have hUnf_card : ((hUnf x δ).card : ℝ) ≤ (hYa x δ : ℝ) := by
    have hsub : (hUnf x δ).image subsetProd ⊆ Finset.Icc 1 (hYa x δ) := by
      intro m hm
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hSp, hSu⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_Icc.mpr ⟨subsetProd_pos_of_mem_powerset hSp, ?_⟩
      by_cases hne : S.Nonempty
      · exact ((isUnfolded_nonempty_iff hne).mp hSu).2.1
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hSe; simp only [subsetProd, Finset.prod_empty]; have := hp.hZ0_lt_Ya; omega
    have hinj : Set.InjOn subsetProd (hUnf x δ : Set (Finset ℕ)) :=
      (subsetProd_injOn_hPa x δ).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hc : (hUnf x δ).card ≤ hYa x δ := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact_mod_cast hc
  -- Bound `#(s ⊆ primeSetUpTo z₀, |s| ≤ 2 * hKbrun x) ≤ z₀ ^ (2 * hKbrun x)`:
  have hBrun_card : (((primeSetUpTo (hZ0 x)).powerset.filter (fun s => s.card ≤ 2 * hKbrun x)).card : ℝ) ≤
      (hZ0 x : ℝ) ^ (2 * hKbrun x) := by
    set Bset := (primeSetUpTo (hZ0 x)).powerset.filter (fun s => s.card ≤ 2 * hKbrun x)
    have hsub : Bset.image setProd ⊆ Finset.Icc 1 ((hZ0 x) ^ (2 * hKbrun x)) := by
      intro m hm
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hsp, hsc⟩ := Finset.mem_filter.mp hs
      have hsub_p := Finset.mem_powerset.mp hsp
      exact Finset.mem_Icc.mpr ⟨setProd_pos_of_subset_primes hsub_p,
        (setProd_le_pow hsub_p).trans (Nat.pow_le_pow_right (by have := hp.hZ0_ge; omega) hsc)⟩
    have hinj : Set.InjOn setProd (Bset : Set (Finset ℕ)) :=
      (setProd_injOn_powerset (hZ0 x)).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hc : Bset.card ≤ (hZ0 x) ^ (2 * hKbrun x) := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact_mod_cast hc
  have hper_S : ∀ S ∈ hUnf x δ,
      |Part1MinorantDef.apDisc (hNmax x) (fun n =>
        ∑ s ∈ (primeSetUpTo (hZ0 x)).powerset.filter
            (fun s => s.card ≤ if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x),
          ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ s.card) *
            (if n ∈ Finset.Icc (hNlo x + 1) (hNhi x) ∧ (subsetProd S * setProd s) ∣ n then (1 : ℝ) else 0)) q a| ≤
        2 * (hZ0 x : ℝ) ^ (2 * hKbrun x) := by
    intro S hS
    rw [apDisc_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hS_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hS).1
    have hsub_s : (primeSetUpTo (hZ0 x)).powerset.filter
          (fun s => s.card ≤ if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x) ⊆
        (primeSetUpTo (hZ0 x)).powerset.filter (fun s => s.card ≤ 2 * hKbrun x) := by
      intro s hs
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨h1, ?_⟩
      split_ifs at h2 <;> omega
    calc _ ≤ ∑ _s ∈ (primeSetUpTo (hZ0 x)).powerset.filter
              (fun s => s.card ≤ if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x), (2 : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [apDisc_const_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
              one_mul, one_mul]
            have hs_pos : 1 ≤ setProd s :=
              setProd_pos_of_subset_primes (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
            exact abs_apDisc_Icc_dvd_le (Nat.mul_pos hS_pos hs_pos) (by unfold hNmax; omega) hq ha
      _ = (((primeSetUpTo (hZ0 x)).powerset.filter
            (fun s => s.card ≤ if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x)).card : ℝ) * 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((primeSetUpTo (hZ0 x)).powerset.filter (fun s => s.card ≤ 2 * hKbrun x)).card : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_s) two_pos.le
      _ ≤ ((hZ0 x : ℝ) ^ (2 * hKbrun x)) * 2 := mul_le_mul_of_nonneg_right hBrun_card two_pos.le
      _ = 2 * (hZ0 x : ℝ) ^ (2 * hKbrun x) := by ring
  calc _ ≤ ∑ _S ∈ hUnf x δ, (2 * (hZ0 x : ℝ) ^ (2 * hKbrun x)) := Finset.sum_le_sum hper_S
    _ = ((hUnf x δ).card : ℝ) * (2 * (hZ0 x : ℝ) ^ (2 * hKbrun x)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (hYa x δ : ℝ) * (2 * (hZ0 x : ℝ) ^ (2 * hKbrun x)) := mul_le_mul_of_nonneg_right hUnf_card (by positivity)
    _ = 2 * (hYa x δ : ℝ) * (hZ0 x : ℝ) ^ (2 * hKbrun x) := by ring

/-- `L¹` AP-discrepancy bound for `wUnf`: `≤ (1 / 16) * x / (Real.log x) ^ (A + 4)`. -/
theorem L1_apDisc_wUnf (δ A : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (_hA : 0 < A) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ (D R : ℕ) (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ),
        CleanModuli x δ A D R D_set R_set a →
        (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) (d * r) (a d r)|) ≤
          (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
  obtain ⟨X_ok, hX_ok, hOK⟩ := eventually_harmanParamsOk δ hδ0 hδ
  have hdom := eventually_const_log_rpow_le_rpow 256 (A + 4) ((1 : ℝ) / 20) (by norm_num)
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      X_ok ≤ x ∧ 256 * (Real.log x) ^ (A + 4) ≤ x ^ ((1 : ℝ) / 20) :=
    (Filter.eventually_ge_atTop X_ok).and hdom
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₁ 10000, le_max_right _ _, ?_⟩
  intro x hx D R D_set R_set a hc
  obtain ⟨hx_ok, hx_dom⟩ := hX₁ x (le_trans (le_max_left _ _) hx)
  have hp := hOK x hx_ok
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  -- Bound `(hZ0 x : ℝ) ^ (2 * hKbrun x) ≤ x ^ (1 / 200)`:
  have hZ0_pow : (hZ0 x : ℝ) ^ (2 * hKbrun x) ≤ x ^ ((1 : ℝ) / 200) := by
    have hZ0_le_exp : (hZ0 x : ℝ) ≤ Real.exp (Real.log x / (8000 * (Real.log (Real.log x) + 10))) :=
      Nat.floor_le (Real.exp_pos _).le
    have hK_le : ((2 * hKbrun x : ℕ) : ℝ) ≤ 40 * (Real.log (Real.log x) + 10) := by
      have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith only [hlogx])
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * Real.log (Real.log x))
      unfold hKbrun; push_cast; linarith only [hlt, hll_nn]
    have hll_pos : 0 < Real.log (Real.log x) + 10 := by
      have : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith only [hlogx])
      linarith only [this]
    calc (hZ0 x : ℝ) ^ (2 * hKbrun x)
        ≤ (Real.exp (Real.log x / (8000 * (Real.log (Real.log x) + 10)))) ^ (2 * hKbrun x) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hZ0_le_exp _
      _ = Real.exp (((2 * hKbrun x : ℕ) : ℝ) * (Real.log x / (8000 * (Real.log (Real.log x) + 10)))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((40 * (Real.log (Real.log x) + 10)) * (Real.log x / (8000 * (Real.log (Real.log x) + 10)))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ = Real.exp (Real.log x * ((1 : ℝ) / 200)) := by
          congr 1; field_simp [hll_pos.ne']; ring
      _ = x ^ ((1 : ℝ) / 200) := (Real.rpow_def_of_pos hxpos _).symm
  have hYa_le : (hYa x δ : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) := Nat.floor_le (by positivity)
  have hpt : ∀ d ∈ D_set, ∀ r ∈ R_set d,
      |Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) (d * r) (a d r)| ≤ 2 * x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 200) := by
    intro d hd r hr
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hc.hD_sub hd)).1 |> fun h => hc.hD1.trans h
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hc.hR_sub d hd hr)).1).1 |> fun h => hc.hR1.trans h
    refine (abs_apDisc_wUnf_le hp (Nat.mul_pos hd1 hr1) (hc.ha_cop d hd r hr)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hYa_le two_pos.le) hZ0_pow (by positivity) (by positivity)
  calc (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wUnf x δ) (d * r) (a d r)|)
      ≤ ∑ d ∈ D_set, ∑ _r ∈ R_set d, (2 * x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 200)) :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr => hpt d hd r hr
    _ = (∑ d ∈ D_set, ((R_set d).card : ℝ)) * (2 * x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 200)) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    _ ≤ (4 * (D : ℝ) * (R : ℝ)) * (2 * x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 200)) :=
        mul_le_mul_of_nonneg_right (card_clean_pairs_le hc) (by positivity)
    _ ≤ (4 * x ^ ((1 : ℝ) / 2 + δ)) * (2 * x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 200)) := by
        have h1 : 4 * (D : ℝ) * (R : ℝ) ≤ 4 * x ^ ((1 : ℝ) / 2 + δ) := by
          have := hc.hDR_hi; linarith only [this]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 8 * (x ^ ((1 : ℝ) / 2 + δ) * x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ ((1 : ℝ) / 200)) := by ring
    _ = 8 * x ^ (((1 : ℝ) / 2 + δ) + ((3 : ℝ) / 7 + 6 * δ) + (1 : ℝ) / 200) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    _ ≤ 8 * x ^ ((19 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ])) (by norm_num)
    _ ≤ (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
        rw [le_div_iff₀ (by positivity)]
        calc 8 * x ^ ((19 : ℝ) / 20) * (Real.log x) ^ (A + 4)
            = (1 / 32 : ℝ) * (x ^ ((19 : ℝ) / 20) * (256 * (Real.log x) ^ (A + 4))) := by ring
          _ ≤ (1 / 32 : ℝ) * (x ^ ((19 : ℝ) / 20) * x ^ ((1 : ℝ) / 20)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_dom (by positivity)) (by norm_num)
          _ = (1 / 32 : ℝ) * x := by
              rw [← Real.rpow_add hxpos]; norm_num
          _ ≤ (1 / 16 : ℝ) * x := by linarith only [hxpos]

/-! ### 3. Components 3 & 4: `L¹` AP-discrepancy for `wGapSmooth` (smoothed Selberg Type I!) -/

/-- `L¹` AP-discrepancy bound for `wGapSmooth x δ (P_all x δ)` for ANY `P_all ⊆ (Y_lo, Y_hi]`:
`≤ (1 / 16) * x / (Real.log x) ^ (A + 4)`. -/
theorem L1_apDisc_wGapSmooth (δ A : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A)
    (P_all : ℝ → ℝ → Finset ℕ)
    (hP_all : ∀ x, HarmanParamsOk x δ → P_all x δ ⊆ Finset.Icc (hYlo x δ + 1) (hYhi x δ)) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ (D R : ℕ) (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ),
        CleanModuli x δ A D R D_set R_set a →
        (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wGapSmooth x δ (P_all x δ)) (d * r) (a d r)|) ≤
          (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
  obtain ⟨X_ok, hX_ok, hOK⟩ := eventually_harmanParamsOk δ hδ0 hδ
  obtain ⟨X_g, hX_g, hGap⟩ := part1_gap1B_box_L1_bound δ A hδ0 hδ hA
  have hK_dom := eventually_const_log_rpow_le_rpow 100 2 ((1 : ℝ) / 100) (by norm_num)
  have hY_dom := eventually_const_log_rpow_le_rpow 4 0 ((1 : ℝ) / 2 - 5 * δ) (by linarith only [hδ])
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      X_ok ≤ x ∧ X_g ≤ x ∧
      100 * (Real.log x) ^ (2 : ℝ) ≤ x ^ ((1 : ℝ) / 100) ∧
      4 * (Real.log x) ^ (0 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) :=
    (Filter.eventually_ge_atTop X_ok).and ((Filter.eventually_ge_atTop X_g).and (hK_dom.and hY_dom))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₁ 10000, le_max_right _ _, ?_⟩
  intro x hx D R D_set R_set a hc
  obtain ⟨hx_ok, hx_g, hx_Kdom, hx_Ydom⟩ := hX₁ x (le_trans (le_max_left _ _) hx)
  have hp := hOK x hx_ok
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hlogx : (100000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hlog_pos : (0 : ℝ) < Real.log x := by linarith only [hlogx]
  have hx_Kdom' : 100 * (Real.log x) ^ 2 ≤ x ^ ((1 : ℝ) / 100) := by
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx_Kdom
  have hPsub := hP_all x hp
  -- Expand `Part1MinorantDef.apDisc (wGapSmooth)` as a sum over `j ∈ range (hJgap x)`:
  have hw_eq : wGapSmooth x δ (P_all x δ) = fun n =>
      ∑ j ∈ Finset.range (hJgap x),
        ∑ p ∈ gapPbox x δ (P_all x δ) j,
          if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0 :=
    funext fun _ => rfl
  rw [hw_eq]
  have hsplit_j : (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ j ∈ Finset.range (hJgap x),
          ∑ p ∈ gapPbox x δ (P_all x δ) j,
            if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0)
          (d * r) (a d r)|) ≤
      ∑ j ∈ Finset.range (hJgap x), ∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ p ∈ gapPbox x δ (P_all x δ) j,
            if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0)
          (d * r) (a d r)| := by
    calc _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ j ∈ Finset.range (hJgap x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ p ∈ gapPbox x δ (P_all x δ) j,
                if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0)
              (d * r) (a d r)| := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
          rw [apDisc_sum]; exact Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
          trans (∑ d ∈ D_set, ∑ j ∈ Finset.range (hJgap x), ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ p ∈ gapPbox x δ (P_all x δ) j,
                if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0)
              (d * r) (a d r)|)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
  refine hsplit_j.trans ?_
  -- Bound each `j ∈ range (hJgap x)` by `3 * Real.log x * (x / (Real.log x) ^ (A + 15))`:
  have hper_j : ∀ j ∈ Finset.range (hJgap x),
      (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ p ∈ gapPbox x δ (P_all x δ) j,
            if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0)
          (d * r) (a d r)|) ≤
        3 * Real.log x * (x / (Real.log x) ^ (A + 15)) := by
    intro j _
    set P_box := gapPbox x δ (P_all x δ) j
    by_cases hPne : P_box.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hPne
      have hp₀_all : p₀ ∈ P_all x δ := (Finset.mem_filter.mp hp₀).1
      have hp₀_box := (Finset.mem_filter.mp hp₀).2
      have hp₀_I := Finset.mem_Icc.mp (hPsub hp₀_all)
      set P : ℝ := gPt (hYlo x δ : ℝ) (1 / 10) j
      have hYlo_pos : (0 : ℝ) < (hYlo x δ : ℝ) := by
        have : 1 ≤ hYlo x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega
        exact_mod_cast this
      have hP_pos : 0 < P := gPt_pos hYlo_pos (by norm_num) j
      have hP_ge_Ylo : (hYlo x δ : ℝ) ≤ P := by
        calc (hYlo x δ : ℝ) = gPt (hYlo x δ : ℝ) (1 / 10) 0 := by simp [gPt]
          _ ≤ P := gPt_mono hYlo_pos.le (by norm_num) (Nat.zero_le j)
      have hP_lo : x ^ ((1 : ℝ) / 2 - 5 * δ) / 2 ≤ P := by
        have h1 : x ^ ((1 : ℝ) / 2 - 5 * δ) - 1 < (hYlo x δ : ℝ) := by unfold hYlo; exact Nat.sub_one_lt_floor _
        have h4 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) := by simpa [Real.rpow_zero] using hx_Ydom
        linarith only [h1, h4, hP_ge_Ylo]
      have hP_lt_p0 : P < (p₀ : ℝ) := by
        have h1 : (gLo (hYlo x δ : ℝ) (1 / 10) j : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_box.1
        unfold gLo at h1; linarith only [h1, Nat.lt_floor_add_one P]
      have hP_le_Yhi : P ≤ (hYhi x δ : ℝ) := hP_lt_p0.le.trans (by exact_mod_cast hp₀_I.2)
      have hP_hi : P ≤ 2 * x ^ ((1 : ℝ) / 2 + 5 * δ) := by
        have h1 : (hYhi x δ : ℝ) ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) := Nat.floor_le (by positivity)
        have hnn : 0 ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) := by positivity
        linarith only [hP_le_Yhi, h1, hnn]
      have hP_box_bounds : ∀ p ∈ P_box, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := fun p hp' => by
        have hpb := (Finset.mem_filter.mp hp').2
        refine ⟨?_, ?_⟩
        · have h1 : (gLo (hYlo x δ : ℝ) (1 / 10) j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpb.1
          unfold gLo at h1; linarith only [h1, Nat.lt_floor_add_one P]
        · have h1 : (p : ℝ) ≤ gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) :=
            (by exact_mod_cast hpb.2 : (p : ℝ) ≤ (gHi (hYlo x δ : ℝ) (1 / 10) j : ℝ)).trans
              (Nat.floor_le (gPt_pos hYlo_pos (by norm_num) _).le)
          have h2 : gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) = (11 / 10 : ℝ) * P := by
            unfold P gPt; rw [pow_succ]; ring
          linarith only [h1, h2, hP_pos]
      have hP_pos_all : ∀ p ∈ P_box, 1 ≤ p := fun p hp' => by
        have := (Finset.mem_Icc.mp (hPsub (Finset.mem_filter.mp hp').1)).1; omega
      have hP_le_11P : ∀ p ∈ P_box, (p : ℝ) ≤ (11 / 10 : ℝ) * P := fun p hp' => by
        have h1 : (p : ℝ) ≤ gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) :=
          (by exact_mod_cast (Finset.mem_filter.mp hp').2.2 : (p : ℝ) ≤ (gHi (hYlo x δ : ℝ) (1 / 10) j : ℝ)).trans
            (Nat.floor_le (gPt_pos hYlo_pos (by norm_num) _).le)
        have h2 : gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) = (11 / 10 : ℝ) * P := by
          unfold P gPt; rw [pow_succ]; ring
        linarith only [h1, h2]
      -- Bounds on `k ∈ gapJset x δ j`:
      have hNhi_div_P_ge : (1 : ℝ) ≤ (hNhi x : ℝ) / P := by
        rw [le_div_iff₀ hP_pos, one_mul]
        have : hYhi x δ ≤ hNhi x := by have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega
        exact hP_le_Yhi.trans (by exact_mod_cast this)
      have h2k_le : ∀ k ∈ gapJset x δ j, ((2 : ℝ) ^ k) ≤ (hNhi x : ℝ) / P := by
        intro k hk
        have hk_le : k ≤ Nat.log 2 (max 1 ⌊(hNhi x : ℝ) / P⌋₊) := (Finset.mem_Icc.mp hk).2
        have hfl_ge1 : 1 ≤ ⌊(hNhi x : ℝ) / P⌋₊ := Nat.le_floor hNhi_div_P_ge
        have hmax : max 1 ⌊(hNhi x : ℝ) / P⌋₊ = ⌊(hNhi x : ℝ) / P⌋₊ := max_eq_right hfl_ge1
        rw [hmax] at hk_le
        have hpow_le : 2 ^ k ≤ ⌊(hNhi x : ℝ) / P⌋₊ :=
          (Nat.pow_le_pow_right (by norm_num) hk_le).trans (Nat.pow_log_le_self 2 (by omega))
        exact (by exact_mod_cast hpow_le : ((2 : ℝ) ^ k) ≤ (⌊(hNhi x : ℝ) / P⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      -- Set `K_cap := 4 * hNhi x` and apply `apDisc_smooth_selberg_eq`:
      set K_cap : ℕ := 4 * hNhi x
      have hKcap_ok : ∀ k ∈ gapJset x δ j, ∀ d₁ ∈ Finset.Icc 1 (hRsel x), ∀ d₂ ∈ Finset.Icc 1 (hRsel x),
          ⌈3 * ((2 : ℝ) ^ k / (Nat.lcm d₁ d₂ : ℝ))⌉₊ ≤ K_cap := by
        intro k hk d₁ hd₁ d₂ hd₂
        have hL1 : 1 ≤ Nat.lcm d₁ d₂ :=
          Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (Finset.mem_Icc.mp hd₁).1; omega)
            (by have := (Finset.mem_Icc.mp hd₂).1; omega))
        have hL_ge1 : (1 : ℝ) ≤ (Nat.lcm d₁ d₂ : ℝ) := by exact_mod_cast hL1
        have hP_ge1 : (1 : ℝ) ≤ P := (Nat.one_le_cast.mpr (show 1 ≤ hYlo x δ by
          have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega)).trans hP_ge_Ylo
        have h1 : 3 * ((2 : ℝ) ^ k / (Nat.lcm d₁ d₂ : ℝ)) ≤ (K_cap : ℝ) := by
          calc 3 * ((2 : ℝ) ^ k / (Nat.lcm d₁ d₂ : ℝ))
              ≤ 3 * ((2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hL_ge1) (by norm_num)
            _ ≤ 3 * ((hNhi x : ℝ) / P) := mul_le_mul_of_nonneg_left (h2k_le k hk) (by norm_num)
            _ ≤ 3 * (hNhi x : ℝ) := mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg _) hP_ge1) (by norm_num)
            _ ≤ (K_cap : ℝ) := by unfold K_cap; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (hNhi x)]
        exact Nat.ceil_le.mpr h1
      have hsupp_ok : ∀ p ∈ P_box, ∀ k ∈ gapJset x δ j, ∀ m : ℕ,
          dispPhi ((m : ℝ) / (2 : ℝ) ^ k) ≠ 0 → 1 ≤ p * m ∧ p * m ≤ hNmax x := by
        intro p hp' k hk m hne
        have hmem : (m : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
          by_contra hnot; exact hne (dispPhi_eq_zero_of_not_mem hnot)
        have hm1 : 1 ≤ m := by
          by_contra hm0; have hm' : m = 0 := by omega
          subst hm'; simp at hmem; linarith only [hmem.1]
        have hm_le : (m : ℝ) ≤ (5 / 2 : ℝ) * (2 : ℝ) ^ k := (div_le_iff₀ (by positivity)).mp hmem.2
        have hpm_le : ((p * m : ℕ) : ℝ) ≤ (hNmax x : ℝ) := by
          push_cast
          calc (p : ℝ) * (m : ℝ)
              ≤ ((11 / 10 : ℝ) * P) * ((5 / 2 : ℝ) * ((hNhi x : ℝ) / P)) :=
                mul_le_mul (hP_le_11P p hp') (hm_le.trans (mul_le_mul_of_nonneg_left (h2k_le k hk) (by norm_num)))
                  (Nat.cast_nonneg _) (by positivity)
            _ = (11 / 4 : ℝ) * (hNhi x : ℝ) := by
                have : ((11 / 10 : ℝ) * P) * ((5 / 2 : ℝ) * ((hNhi x : ℝ) / P)) =
                    (11 / 4 : ℝ) * (hNhi x : ℝ) * (P / P) := by ring
                rw [this, div_self hP_pos.ne', mul_one]
            _ ≤ (hNmax x : ℝ) := by unfold hNmax; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (hNhi x)]
        exact ⟨Nat.mul_pos (hP_pos_all p hp') hm1, by exact_mod_cast hpm_le⟩
      -- Expand `Part1MinorantDef.apDisc` via `apDisc_smooth_selberg_eq` and swap sums!
      have hrew : ∀ d ∈ D_set, ∀ r ∈ R_set d,
          |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ p ∈ P_box,
              if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0)
            (d * r) (a d r)| ≤
          ∑ k ∈ gapJset x δ j, ∑ d₁ ∈ Finset.Icc 1 (hRsel x), ∑ d₂ ∈ Finset.Icc 1 (hRsel x),
            |type1SmoothDisc P_box (Nat.lcm d₁ d₂) K_cap (d * r) ((2 : ℝ) ^ k / (Nat.lcm d₁ d₂ : ℝ)) (a d r)| := by
        intro d _ r _
        rw [apDisc_smooth_selberg_eq hp.hRsel_pos hP_pos_all hKcap_ok hsupp_ok]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ => ?_)
        rw [abs_mul, abs_mul]
        have hlam : |selbergLambda (hRsel x) d₁| * |selbergLambda (hRsel x) d₂| ≤ 1 :=
          (mul_le_mul (abs_selbergLambda_le_one (hRsel x) d₁ hp.hRsel_pos)
            (abs_selbergLambda_le_one (hRsel x) d₂ hp.hRsel_pos) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul_of_nonneg_right hlam (abs_nonneg _)).trans_eq (one_mul _)
      have hswap : (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ p ∈ P_box,
                if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0)
              (d * r) (a d r)|) ≤
          ∑ k ∈ gapJset x δ j, ∑ d₁ ∈ Finset.Icc 1 (hRsel x), ∑ d₂ ∈ Finset.Icc 1 (hRsel x),
            ∑ d ∈ D_set, ∑ r ∈ R_set d,
              |type1SmoothDisc P_box (Nat.lcm d₁ d₂) K_cap (d * r) ((2 : ℝ) ^ k / (Nat.lcm d₁ d₂ : ℝ)) (a d r)| := by
        refine (Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr => hrew d hd r hr).trans_eq ?_
        -- Swap `(d, r)` inside `(k, d₁, d₂)`:
        have hsw : ∀ (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ),
            (∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ i ∈ s, F i d r) =
            ∑ i ∈ s, ∑ d ∈ D_set, ∑ r ∈ R_set d, F i d r := fun s F => by
          trans (∑ d ∈ D_set, ∑ i ∈ s, ∑ r ∈ R_set d, F i d r)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        refine (hsw (gapJset x δ j) _).trans (Finset.sum_congr rfl fun k _ => ?_)
        refine (hsw (Finset.Icc 1 (hRsel x)) _).trans (Finset.sum_congr rfl fun d₁ _ => ?_)
        exact hsw (Finset.Icc 1 (hRsel x)) _
      refine hswap.trans ?_
      -- Bound each `(k, d₁, d₂)` via `abs_sum_eq_norm_signed` + `part1_gap1B_box_L1_bound`!
      have hper_kd : ∀ k ∈ gapJset x δ j, ∀ d₁ ∈ Finset.Icc 1 (hRsel x), ∀ d₂ ∈ Finset.Icc 1 (hRsel x),
          (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |type1SmoothDisc P_box (Nat.lcm d₁ d₂) K_cap (d * r) ((2 : ℝ) ^ k / (Nat.lcm d₁ d₂ : ℝ)) (a d r)|) ≤
          x / (x ^ ((1 : ℝ) / 100) * (Real.log x) ^ (A + 15)) := by
        intro k hk d₁ hd₁ d₂ hd₂
        set L := Nat.lcm d₁ d₂
        set K : ℝ := (2 : ℝ) ^ k / (L : ℝ)
        have hL1 : 1 ≤ L :=
          Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (Finset.mem_Icc.mp hd₁).1; omega)
            (by have := (Finset.mem_Icc.mp hd₂).1; omega))
        have hL_le : (L : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
          have h1 : L ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (by have := (Finset.mem_Icc.mp hd₁).1; omega)
            (by have := (Finset.mem_Icc.mp hd₂).1; omega)) (Nat.lcm_dvd_mul d₁ d₂)
          have h2 : d₁ * d₂ ≤ (hRsel x) * (hRsel x) :=
            Nat.mul_le_mul (Finset.mem_Icc.mp hd₁).2 (Finset.mem_Icc.mp hd₂).2
          calc (L : ℝ) ≤ ((hRsel x : ℝ) * (hRsel x : ℝ)) := by exact_mod_cast h1.trans h2
            _ ≤ x ^ ((1 : ℝ) / 200) * x ^ ((1 : ℝ) / 200) :=
                mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
            _ = x ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hxpos]; norm_num
        -- Lower bound `x^{47/100} ≤ K`:
        have hK_lo : x ^ ((47 : ℝ) / 100) ≤ K := by
          have hk_ge : Nat.log 2 (max 1 ⌊(hNlo x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) (j + 1)⌋₊) ≤ k :=
            (Finset.mem_Icc.mp hk).1
          have h2k_gt : ((max 1 ⌊(hNlo x : ℝ) / ((11 / 10 : ℝ) * P)⌋₊ : ℕ) : ℝ) < 2 * ((2 : ℝ) ^ k) := by
            have hgpt : gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) = (11 / 10 : ℝ) * P := by
              unfold P gPt; rw [pow_succ]; ring
            rw [hgpt] at hk_ge
            have h1 : max 1 ⌊(hNlo x : ℝ) / ((11 / 10 : ℝ) * P)⌋₊ < 2 ^ (k + 1) :=
              (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le
                (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hk_ge))
            have h2 : ((max 1 ⌊(hNlo x : ℝ) / ((11 / 10 : ℝ) * P)⌋₊ : ℕ) : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
            rwa [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h2
          have hNlo_ge : x / (2 * (Real.log x) ^ 2) ≤ (hNlo x : ℝ) := by
            have h1 : x / (Real.log x) ^ 2 - 1 < (hNlo x : ℝ) := by unfold hNlo; exact Nat.sub_one_lt_floor _
            have h2 : (2 : ℝ) ≤ x / (Real.log x) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]
              have h3 : (2 : ℝ) * (Real.log x) ^ 2 ≤ x ^ ((1 : ℝ) / 100) := by
                linarith only [hx_Kdom', sq_nonneg (Real.log x)]
              have h5 : x ^ ((1 : ℝ) / 100) ≤ x :=
                (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by norm_num)).trans_eq (Real.rpow_one x)
              linarith only [h3, h5]
            have hhalf : x / (2 * (Real.log x) ^ 2) = (x / (Real.log x) ^ 2) / 2 := by ring
            linarith only [h1, h2, hhalf]
          have hP_le_x : P ≤ x ^ ((1 : ℝ) / 2 + 5 * δ) :=
            hP_le_Yhi.trans (Nat.floor_le (by positivity))
          have hfrac_ge : x ^ ((1 : ℝ) / 2 - 5 * δ) / (4 * (Real.log x) ^ 2) ≤
              (hNlo x : ℝ) / ((11 / 10 : ℝ) * P) := by
            calc x ^ ((1 : ℝ) / 2 - 5 * δ) / (4 * (Real.log x) ^ 2)
                = (x ^ ((1 : ℝ) / 2 - 5 * δ) * x ^ ((1 : ℝ) / 2 + 5 * δ) / (2 * (Real.log x) ^ 2)) /
                    (2 * x ^ ((1 : ℝ) / 2 + 5 * δ)) := by
                  field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hxpos _).ne']; ring
              _ = (x / (2 * (Real.log x) ^ 2)) / (2 * x ^ ((1 : ℝ) / 2 + 5 * δ)) := by
                  rw [← Real.rpow_add hxpos, show ((1 : ℝ) / 2 - 5 * δ) + ((1 : ℝ) / 2 + 5 * δ) = 1 by ring, Real.rpow_one]
              _ ≤ (hNlo x : ℝ) / ((11 / 10 : ℝ) * P) :=
                  div_le_div₀ (by positivity) hNlo_ge (by positivity) (by linarith only [hP_le_x, hP_pos])
          have h2k_ge : x ^ ((1 : ℝ) / 2 - 5 * δ) / (16 * (Real.log x) ^ 2) ≤ (2 : ℝ) ^ k := by
            have hfl_ge : (hNlo x : ℝ) / ((11 / 10 : ℝ) * P) - 1 < (⌊(hNlo x : ℝ) / ((11 / 10 : ℝ) * P)⌋₊ : ℝ) :=
              Nat.sub_one_lt_floor _
            have hmax_ge : (⌊(hNlo x : ℝ) / ((11 / 10 : ℝ) * P)⌋₊ : ℝ) ≤
                ((max 1 ⌊(hNlo x : ℝ) / ((11 / 10 : ℝ) * P)⌋₊ : ℕ) : ℝ) := by
              exact_mod_cast le_max_right 1 _
            have hbig : (8 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) / (4 * (Real.log x) ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              have h5 : x ^ ((1 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ])
              linarith only [hx_Kdom', h5, sq_nonneg (Real.log x)]
            have hq : x ^ ((1 : ℝ) / 2 - 5 * δ) / (16 * (Real.log x) ^ 2) =
                (x ^ ((1 : ℝ) / 2 - 5 * δ) / (4 * (Real.log x) ^ 2)) / 4 := by ring
            linarith only [h2k_gt, hfl_ge, hmax_ge, hfrac_ge, hbig, hq]
          calc x ^ ((47 : ℝ) / 100)
              = x ^ ((48 : ℝ) / 100) / x ^ ((1 : ℝ) / 100) := by
                rw [eq_div_iff (Real.rpow_pos_of_pos hxpos _).ne', ← Real.rpow_add hxpos]; norm_num
            _ ≤ (x ^ ((1 : ℝ) / 2 - 5 * δ) / (16 * (Real.log x) ^ 2)) / x ^ ((1 : ℝ) / 100) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                rw [le_div_iff₀ (by positivity)]
                have h16 : 16 * (Real.log x) ^ 2 ≤ x ^ ((1 : ℝ) / 100) := by
                  linarith only [hx_Kdom', sq_nonneg (Real.log x)]
                calc x ^ ((48 : ℝ) / 100) * (16 * (Real.log x) ^ 2)
                    ≤ x ^ ((48 : ℝ) / 100) * x ^ ((1 : ℝ) / 100) :=
                      mul_le_mul_of_nonneg_left h16 (by positivity)
                  _ = x ^ ((49 : ℝ) / 100) := by rw [← Real.rpow_add hxpos]; norm_num
                  _ ≤ x ^ ((1 : ℝ) / 2 - 5 * δ) :=
                      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ok, hX_ok]) (by linarith only [hδ])
            _ ≤ (2 : ℝ) ^ k / (L : ℝ) :=
                div_le_div₀ (by positivity) h2k_ge (Nat.cast_pos.mpr hL1) hL_le
        have hPK_le : P * K ≤ 16 * x := by
          have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
          calc P * ((2 : ℝ) ^ k / (L : ℝ))
              ≤ P * ((2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hL_ge1) hP_pos.le
            _ ≤ P * ((hNhi x : ℝ) / P) := mul_le_mul_of_nonneg_left (h2k_le k hk) hP_pos.le
            _ = (hNhi x : ℝ) := mul_div_cancel₀ _ hP_pos.ne'
            _ ≤ x := Nat.floor_le hxpos.le
            _ ≤ 16 * x := by linarith only [hxpos]
        rw [abs_sum_eq_norm_signed]
        exact hGap x hx_g D R L K_cap K P D_set P_box R_set a
          (fun d r => if 0 ≤ type1SmoothDisc P_box L K_cap (d * r) K (a d r) then 1 else -1)
          hc.hD1 hc.hR1 hL1 hc.hD_lo hc.hD_hi hc.hDR_lo hc.hDR_hi
          hP_lo hP_hi hK_lo hPK_le (hKcap_ok k hk d₁ hd₁ d₂ hd₂) hP_box_bounds
          hc.hD_sub hc.hR_sub (fun d hd r hr => ⟨hc.ha_cop d hd r hr, norm_sign_coeff_le_one _⟩)
      -- Count `#(gapJset x δ j) ≤ 3 * log x` and `#(Icc 1 (hRsel x))^2 ≤ x^{1/100}`!
      have hJcard : ((gapJset x δ j).card : ℝ) ≤ 3 * Real.log x := by
        have h1 : (gapJset x δ j).card ≤ Nat.log 2 (max 1 ⌊(hNhi x : ℝ) / P⌋₊) + 1 := by
          unfold gapJset; dsimp only [P]; rw [Nat.card_Icc]; omega
        have hfl_le : max 1 ⌊(hNhi x : ℝ) / P⌋₊ ≤ 2 * hNhi x := by
          have hP_ge1 : (1 : ℝ) ≤ P := (Nat.one_le_cast.mpr (show 1 ≤ hYlo x δ by
            have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega)).trans hP_ge_Ylo
          have hfl : ⌊(hNhi x : ℝ) / P⌋₊ ≤ hNhi x := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) hP_ge1)
          have hNhi1 : 1 ≤ hNhi x := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega
          omega
        exact (by exact_mod_cast h1 : ((gapJset x δ j).card : ℝ) ≤ ((Nat.log 2 (max 1 ⌊(hNhi x : ℝ) / P⌋₊) + 1 : ℕ) : ℝ)).trans
          (natLog2_add_one_le_three_log hp.hx_exp hfl_le)
      have hRsq : (((Finset.Icc 1 (hRsel x)).card : ℝ) ^ 2) ≤ x ^ ((1 : ℝ) / 100) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        calc (hRsel x : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 200)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
          _ = x ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      calc _ ≤ ∑ _k ∈ gapJset x δ j, ∑ _d₁ ∈ Finset.Icc 1 (hRsel x), ∑ _d₂ ∈ Finset.Icc 1 (hRsel x),
              (x / (x ^ ((1 : ℝ) / 100) * (Real.log x) ^ (A + 15))) :=
            Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ =>
              hper_kd k hk d₁ hd₁ d₂ hd₂
        _ = ((gapJset x δ j).card : ℝ) * (((Finset.Icc 1 (hRsel x)).card : ℝ) ^ 2) *
              (x / (x ^ ((1 : ℝ) / 100) * (Real.log x) ^ (A + 15))) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (3 * Real.log x) * x ^ ((1 : ℝ) / 100) * (x / (x ^ ((1 : ℝ) / 100) * (Real.log x) ^ (A + 15))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hJcard hRsq (by positivity) (by positivity)) (by positivity)
        _ = 3 * Real.log x * (x / (Real.log x) ^ (A + 15)) := by
            field_simp [(Real.rpow_pos_of_pos hxpos _).ne', (Real.rpow_pos_of_pos hlog_pos _).ne']
    · have hemp : P_box = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPne
      have hzero : ∀ d r, Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ p ∈ P_box,
          if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0) d r = 0 := by
        intro d r; rw [hemp]; simp [Part1MinorantDef.apDisc]
      simp_rw [hzero, abs_zero, Finset.sum_const_zero]; positivity
  calc _ ≤ ∑ _j ∈ Finset.range (hJgap x), (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        Finset.sum_le_sum hper_j
    _ = (hJgap x : ℝ) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (40 * Real.log x) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        mul_le_mul_of_nonneg_right (hJgap_le_forty_log hp.hx_exp) (by positivity)
    _ ≤ (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
        have hsplit : (Real.log x) ^ (A + 15) = (Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring
        have h11 : (2000 : ℝ) * (Real.log x) ^ 2 ≤ (Real.log x) ^ (11 : ℝ) := by
          rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h9 : (2000 : ℝ) ≤ (Real.log x) ^ 9 := by
            calc (2000 : ℝ) ≤ (Real.log x) ^ 1 := by rw [pow_one]; linarith only [hlogx]
              _ ≤ (Real.log x) ^ 9 := pow_le_pow_right₀ (by linarith only [hlogx]) (by norm_num)
          calc (2000 : ℝ) * (Real.log x) ^ 2 ≤ (Real.log x) ^ 9 * (Real.log x) ^ 2 :=
                mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
            _ = (Real.log x) ^ 11 := by ring
        rw [hsplit]
        have hL : (40 * Real.log x) * (3 * Real.log x * (x / ((Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ)))) =
            (x / (Real.log x) ^ (A + 4)) * (120 * (Real.log x) ^ 2 / (Real.log x) ^ (11 : ℝ)) := by ring
        have hR : (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) = (x / (Real.log x) ^ (A + 4)) * (1 / 16 : ℝ) := by ring
        rw [hL, hR]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith only [h11, sq_nonneg (Real.log x)]

/-! ### 4. Component 2: `L¹` AP-discrepancy for `wStep1T2` (prime × prime Type II!) -/

/-- `L¹` AP-discrepancy bound for `wStep1T2`: `≤ (1 / 16) * x / (Real.log x) ^ (A + 4)`. -/
theorem L1_apDisc_wStep1T2 (δ A : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) (hA : 0 < A) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ (D R : ℕ) (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ),
        CleanModuli x δ A D R D_set R_set a →
        (∑ d ∈ D_set, ∑ r ∈ R_set d, |Part1MinorantDef.apDisc (hNmax x) (wStep1T2 x δ) (d * r) (a d r)|) ≤
          (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
  obtain ⟨X_ok, hX_ok, hOK⟩ := eventually_harmanParamsOk δ hδ0 hδ
  obtain ⟨C_g, hC_g, hChar⟩ := grh_char_bound_prime_Icc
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
  have hw_eq : wStep1T2 x δ = fun n =>
      ∑ j ∈ Finset.range (hJgrid x),
        ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j, if m * p = n then (1 : ℝ) else 0 :=
    funext fun _ => rfl
  rw [hw_eq]
  have hsplit_j : (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ j ∈ Finset.range (hJgrid x),
          ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j, if m * p = n then (1 : ℝ) else 0)
          (d * r) (a d r)|) ≤
      ∑ j ∈ Finset.range (hJgrid x), ∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j,
            if m * p = n then (1 : ℝ) else 0)
          (d * r) (a d r)| := by
    calc _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ j ∈ Finset.range (hJgrid x),
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j,
                if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
          rw [apDisc_sum]; exact Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
          trans (∑ d ∈ D_set, ∑ j ∈ Finset.range (hJgrid x), ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j,
                if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)|)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
  refine hsplit_j.trans ?_
  have hper_j : ∀ j ∈ Finset.range (hJgrid x),
      (∑ d ∈ D_set, ∑ r ∈ R_set d,
        |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j,
            if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
        3 * Real.log x * (x / (Real.log x) ^ (A + 15)) := by
    intro j _
    set M_box := step1T2Mset x δ j
    set N_box := step1T2Nset x δ j
    by_cases hne : M_box.Nonempty ∧ N_box.Nonempty
    · obtain ⟨⟨m₀, hm₀⟩, ⟨p₀, hp₀⟩⟩ := hne
      set N : ℝ := gPt (hYa x δ : ℝ) (hEta x) j
      have hYa_pos : (0 : ℝ) < (hYa x δ : ℝ) := by
        have : 1 ≤ hYa x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
        exact_mod_cast this
      have hN_pos : 0 < N := gPt_pos hYa_pos hη_pos.le j
      have hN_ge_Ya : (hYa x δ : ℝ) ≤ N := by
        calc (hYa x δ : ℝ) = gPt (hYa x δ : ℝ) (hEta x) 0 := by simp [gPt]
          _ ≤ N := gPt_mono hYa_pos.le hη_pos.le (Nat.zero_le j)
      have hp₀I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀).1
      have hN_lt_p0 : N < (p₀ : ℝ) := by
        have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast hp₀I.1
        unfold gLo at h1; linarith only [h1, Nat.lt_floor_add_one N]
      have hN_le_Ylo : N ≤ (hYlo x δ : ℝ) := hN_lt_p0.le.trans (by exact_mod_cast (le_trans hp₀I.2 (min_le_left _ _)))
      have hN_lo : x ^ ((3 : ℝ) / 7 + 59 / 10 * δ) ≤ N := by
        have h1 : x ^ ((3 : ℝ) / 7 + 6 * δ) - 1 < (hYa x δ : ℝ) := by unfold hYa; exact Nat.sub_one_lt_floor _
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
      have hN_bounds : ∀ p ∈ N_box, N ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * N := fun p hp' => by
        have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp').1
        refine ⟨?_, ?_⟩
        · have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpI.1
          unfold gLo at h1; linarith only [h1, Nat.lt_floor_add_one N]
        · have h1 : (p : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
            (by exact_mod_cast (le_trans hpI.2 (min_le_right _ _)) :
              (p : ℝ) ≤ (gHi (hYa x δ : ℝ) (hEta x) j : ℝ)).trans (Nat.floor_le (gPt_pos hYa_pos hη_pos.le _).le)
          have h2 : gPt (hYa x δ : ℝ) (hEta x) (j + 1) = (1 + hEta x) * N := by
            unfold N gPt; rw [pow_succ]; ring
          nlinarith only [h1, h2, hη_le1, hN_pos]
      have hN_rough : ∀ p ∈ N_box, ∀ q ∈ p.primeFactors, harmanZ0 x ≤ q := fun p hp' q hq => by
        have hp_pr := (Finset.mem_filter.mp hp').2
        have hqp : q = p := by
          obtain ⟨hq_pr, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          exact (hp_pr.eq_one_or_self_of_dvd q hqd).resolve_left hq_pr.ne_one
        subst hqp
        have hp_gt : hYa x δ < q := by
          have h1 : (hYa x δ : ℝ) < (q : ℝ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp').1).1
            have h2 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
            unfold gLo at h2; linarith only [h2, Nat.lt_floor_add_one N, hN_ge_Ya]
          exact_mod_cast h1
        have := hp.hZ0_lt_Ya; unfold hZ0 at this; omega
      have hN_char : ∀ f ∈ Finset.Icc 2 ⌊(Real.log x) ^ (8 * A + 60)⌋₊,
          ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
            ‖∑ p ∈ N_box, ψ (p : ZMod f)‖ ≤
              (C_g * (f : ℝ) * (Real.log (2 * (f : ℝ) * (2 * N))) ^ 2 + 1) *
                (2 * N / Real.sqrt (harmanZ0 x : ℝ)) := by
        intro f hf ψ hψ
        have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
        let : NeZero f := ⟨by omega⟩
        set N₁ := gLo (hYa x δ : ℝ) (hEta x) j
        set N₂ := min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j)
        have hZ2 : 2 ≤ harmanZ0 x := by have := hp.hZ0_ge; unfold hZ0 at this; omega
        have hZ_le_N1 : harmanZ0 x ≤ N₁ := by
          have h1 : (hYa x δ : ℝ) ≤ N := hN_ge_Ya
          have h2 : hYa x δ ≤ N₁ := Nat.le_floor h1
          have := hp.hZ0_lt_Ya; unfold hZ0 at this; omega
        have hN1_le_N2 : N₁ ≤ N₂ := by omega
        have hN2_le_2N : (N₂ : ℝ) ≤ 2 * N := by
          have h1 : (N₂ : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
            (by exact_mod_cast min_le_right (hYlo x δ) _ : (N₂ : ℝ) ≤ (gHi (hYa x δ : ℝ) (hEta x) j : ℝ)).trans
              (Nat.floor_le (gPt_pos hYa_pos hη_pos.le _).le)
          have h2 : gPt (hYa x δ : ℝ) (hEta x) (j + 1) = (1 + hEta x) * N := by
            unfold N gPt; rw [pow_succ]; ring
          nlinarith only [h1, h2, hη_le1, hN_pos]
        have hN2_pos : (0 : ℝ) < (N₂ : ℝ) := by
          have : 1 ≤ N₂ := by omega
          exact_mod_cast this
        have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (show 0 < f by omega)
        refine (hChar f ψ hψ hf2 N₁ N₂ (harmanZ0 x) hZ2 hZ_le_N1 hN1_le_N2).trans ?_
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
      -- Dyadically decompose `M_box` using `dyadic_biUnion_eq` with `U := hNhi x`:
      have hM_in : ∀ m ∈ M_box, 1 ≤ m ∧ m ≤ hNhi x := fun m hm => by
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have hm_pr := (Finset.mem_filter.mp hm).2
        have hN_ge1 : (1 : ℝ) ≤ N := (Nat.one_le_cast.mpr (show 1 ≤ hYa x δ by
          have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega)).trans hN_ge_Ya
        exact ⟨hm_pr.one_le, hmI.2.trans (Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) hN_ge1))⟩
      have hM_part := dyadic_biUnion_eq hM_in
      have hM_disj := dyadic_pairwiseDisjoint M_box (Nat.log 2 (hNhi x) + 1)
      have hsum_k : ∀ n : ℕ, (∑ m ∈ M_box, ∑ p ∈ N_box, if m * p = n then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
            ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
              ∑ p ∈ N_box, if m * p = n then (1 : ℝ) else 0 := fun n => by
        conv_lhs => rw [← hM_part]
        rw [Finset.sum_biUnion hM_disj]
      simp_rw [hsum_k]
      have hswap_k : (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
              ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                ∑ p ∈ N_box, if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
          ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), ∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                ∑ p ∈ N_box, if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
        calc _ ≤ ∑ d ∈ D_set, ∑ r ∈ R_set d, ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
                |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                    ∑ p ∈ N_box, if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)| := by
              refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
              rw [apDisc_sum]; exact Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
              trans (∑ d ∈ D_set, ∑ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), ∑ r ∈ R_set d,
                |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                    ∑ p ∈ N_box, if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)|)
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · exact Finset.sum_comm
      refine hswap_k.trans ?_
      have hper_k : ∀ k ∈ Finset.range (Nat.log 2 (hNhi x) + 1),
          (∑ d ∈ D_set, ∑ r ∈ R_set d,
            |Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1)),
                ∑ p ∈ N_box, if m * p = n then (1 : ℝ) else 0) (d * r) (a d r)|) ≤
            x / (Real.log x) ^ (A + 15) := by
        intro k _
        set M_sub := M_box.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1))
        by_cases hMne : M_sub.Nonempty
        · obtain ⟨m₁, hm₁⟩ := hMne
          set M : ℝ := (2 : ℝ) ^ k
          have hm₁_M := (Finset.mem_filter.mp hm₁).1
          have hm₁_dy := (Finset.mem_filter.mp hm₁).2
          have hm₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁_M).1
          -- Lower bound `x^{1/2 + 49/10 * δ} ≤ M`:
          have hM_lo : x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) ≤ M := by
            have hNlo_ge : x / (2 * (Real.log x) ^ 2) ≤ (hNlo x : ℝ) := by
              have h1 : x / (Real.log x) ^ 2 - 1 < (hNlo x : ℝ) := by unfold hNlo; exact Nat.sub_one_lt_floor _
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
            have hm1_ge : x ^ ((1 : ℝ) / 2 + 5 * δ) / (8 * (Real.log x) ^ 2) ≤ (m₁ : ℝ) := by
              have h1 : (hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1) - 1 < (m₁ : ℝ) :=
                (Nat.sub_one_lt_floor _).trans_le (by exact_mod_cast hm₁I.1)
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
            have hm1_lt_2M : (m₁ : ℝ) < 2 * M := by
              have h1 : (m₁ : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hm₁_dy.2
              rwa [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h1
            have hM_ge : x ^ ((1 : ℝ) / 2 + 5 * δ) / (16 * (Real.log x) ^ 2) ≤ M := by
              have hhalf : x ^ ((1 : ℝ) / 2 + 5 * δ) / (16 * (Real.log x) ^ 2) =
                  (x ^ ((1 : ℝ) / 2 + 5 * δ) / (8 * (Real.log x) ^ 2)) / 2 := by ring
              linarith only [hm1_ge, hm1_lt_2M, hhalf]
            refine le_trans ?_ hM_ge
            rw [le_div_iff₀ (by positivity)]
            calc x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) * (16 * (Real.log x) ^ 2)
                ≤ x ^ ((1 : ℝ) / 2 + 49 / 10 * δ) * x ^ (δ / 10) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hx_d1', sq_nonneg (Real.log x)]) (by positivity)
              _ = x ^ ((1 : ℝ) / 2 + 5 * δ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          have hMN_le : M * N ≤ 4 * x := by
            have hM_le_m1 : M ≤ (m₁ : ℝ) := by dsimp only [M]; exact_mod_cast hm₁_dy.1
            have hm1_le : (m₁ : ℝ) ≤ (hNhi x : ℝ) / N :=
              (by exact_mod_cast hm₁I.2 : (m₁ : ℝ) ≤ (⌊(hNhi x : ℝ) / N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
            calc M * N ≤ (m₁ : ℝ) * N := mul_le_mul_of_nonneg_right hM_le_m1 hN_pos.le
              _ ≤ ((hNhi x : ℝ) / N) * N := mul_le_mul_of_nonneg_right hm1_le hN_pos.le
              _ = (hNhi x : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
              _ ≤ x := Nat.floor_le hxpos.le
              _ ≤ 4 * x := by linarith only [hxpos]
          have hM_bounds : ∀ m ∈ M_sub, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := fun m hm => by
            have hdy := (Finset.mem_filter.mp hm).2
            refine ⟨by dsimp only [M]; exact_mod_cast hdy.1, ?_⟩
            have h1 : (m : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hdy.2
            rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h1
            exact h1.le
          have hMN_max : ∀ m ∈ M_sub, ∀ p ∈ N_box, 1 ≤ m * p ∧ m * p ≤ hNmax x := fun m hm p hp' => by
            have hm1' := (hM_in m (Finset.mem_filter.mp hm).1).1
            have hp1' := (Finset.mem_filter.mp hp').2.one_le
            have hmpR : ((m * p : ℕ) : ℝ) ≤ (hNmax x : ℝ) := by
              have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
              have hm_le : (m : ℝ) ≤ (hNhi x : ℝ) / N :=
                (by exact_mod_cast hmI.2 : (m : ℝ) ≤ (⌊(hNhi x : ℝ) / N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
              push_cast
              calc (m : ℝ) * (p : ℝ) ≤ ((hNhi x : ℝ) / N) * (2 * N) :=
                    mul_le_mul hm_le (hN_bounds p hp').2 (Nat.cast_nonneg _) (by positivity)
                _ = 2 * (hNhi x : ℝ) := by field_simp [hN_pos.ne']
                _ ≤ (hNmax x : ℝ) := by unfold hNmax; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (hNhi x)]
            exact ⟨Nat.mul_pos hm1' hp1', by exact_mod_cast hmpR⟩
          rw [abs_sum_eq_norm_signed]
          have hrew_bil : ∀ d r, ((Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_sub, ∑ p ∈ N_box,
              if m * p = n then (1 : ℝ) else 0) (d * r) (a d r) : ℝ) : ℂ) =
              bilApDiscType2 M_sub N_box (fun _ => 1) (fun _ => 1) (d * r) (a d r) :=
            fun d r => apDisc_bil_eq hMN_max (d * r) (a d r)
          simp_rw [hrew_bil]
          exact hT2 x hx_t2 D R M N D_set M_sub N_box R_set a
            (fun d r => if 0 ≤ Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_sub, ∑ p ∈ N_box,
                if m * p = n then (1 : ℝ) else 0) (d * r) (a d r) then 1 else -1)
            hc.hD1 hc.hR1 hc.hD_lo hc.hD_hi hc.hDR_lo hc.hDR_hi
            hM_lo hN_lo hN_hi hMN_le hc.hD_sub hc.hR_sub hc.hD_div hc.hR_div
            (fun d hd r hr => ⟨hc.ha_cop d hd r hr, norm_sign_coeff_le_one _⟩)
            hM_bounds hN_bounds hN_rough hN_char
        · have hemp : M_sub = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMne
          have hzero : ∀ d r, Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_sub, ∑ p ∈ N_box,
              if m * p = n then (1 : ℝ) else 0) d r = 0 := by
            intro d r; rw [hemp]; simp [Part1MinorantDef.apDisc]
          simp_rw [hzero, abs_zero, Finset.sum_const_zero]; positivity
      calc _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 (hNhi x) + 1), (x / (Real.log x) ^ (A + 15)) :=
            Finset.sum_le_sum hper_k
        _ = ((Nat.log 2 (hNhi x) + 1 : ℕ) : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * Real.log x) * (x / (Real.log x) ^ (A + 15)) :=
            mul_le_mul_of_nonneg_right (natLog2_add_one_le_three_log hp.hx_exp (by omega)) (by positivity)
    · have hzero : ∀ d r, Part1MinorantDef.apDisc (hNmax x) (fun n => ∑ m ∈ M_box, ∑ p ∈ N_box,
          if m * p = n then (1 : ℝ) else 0) d r = 0 := by
        intro d r
        rcases not_and_or.mp hne with h1 | h2
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; simp [Part1MinorantDef.apDisc]
        · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; simp [Part1MinorantDef.apDisc]
      simp_rw [hzero, abs_zero, Finset.sum_const_zero]; positivity
  calc _ ≤ ∑ _j ∈ Finset.range (hJgrid x), (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        Finset.sum_le_sum hper_j
    _ = (hJgrid x : ℝ) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (8 * (Real.log x) ^ 4) * (3 * Real.log x * (x / (Real.log x) ^ (A + 15))) :=
        mul_le_mul_of_nonneg_right (hJgrid_le_eight_log4 hp.hx_exp) (by positivity)
    _ ≤ (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) := by
        have hsplit : (Real.log x) ^ (A + 15) = (Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring
        have h11 : (500 : ℝ) * (Real.log x) ^ 5 ≤ (Real.log x) ^ (11 : ℝ) := by
          rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h6 : (500 : ℝ) ≤ (Real.log x) ^ 6 := by
            calc (500 : ℝ) ≤ (Real.log x) ^ 1 := by rw [pow_one]; linarith only [hlogx]
              _ ≤ (Real.log x) ^ 6 := pow_le_pow_right₀ (by linarith only [hlogx]) (by norm_num)
          calc (500 : ℝ) * (Real.log x) ^ 5 ≤ (Real.log x) ^ 6 * (Real.log x) ^ 5 :=
                mul_le_mul_of_nonneg_right h6 (by positivity)
            _ = (Real.log x) ^ 11 := by ring
        rw [hsplit]
        have hL : (8 * (Real.log x) ^ 4) * (3 * Real.log x * (x / ((Real.log x) ^ (A + 4) * (Real.log x) ^ (11 : ℝ)))) =
            (x / (Real.log x) ^ (A + 4)) * (24 * (Real.log x) ^ 5 / (Real.log x) ^ (11 : ℝ)) := by ring
        have hR : (1 / 16 : ℝ) * x / (Real.log x) ^ (A + 4) = (x / (Real.log x) ^ (A + 4)) * (1 / 16 : ℝ) := by ring
        rw [hL, hR]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith only [h11, (by positivity : 0 ≤ (Real.log x) ^ 5)]

end

end MaynardPascadi.Part1Minorant
