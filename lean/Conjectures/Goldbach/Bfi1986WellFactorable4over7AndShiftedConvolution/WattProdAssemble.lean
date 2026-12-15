import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdReindex

noncomputable section

open MeasureTheory Real Complex BigOperators
open scoped FourierTransform
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Weighted

namespace Bfi47Spec.Watt

private abbrev conj := starRingEnd ℂ

/-!
# Watt Product Smooth Exceptional Large Sieve — Final Assembly

Combines `WattProdReindex` (`prodOff_sum_q'_eq_mellin`, `innerModeSum_reindex`,
`modeRTerm_summable`) with Range 1 (`range1_t_sum_bound`, `range1_nonstat_cond`,
`range1_outer_sum_bound`) and Range 2 (`range2_t_poisson_eval`, `range2_single_f1_R_sum`,
`range2_outer_sum_bound`) to prove `watt_prod_sieve_discrete_gen` and the exact Slot 3
contract theorem `watt_prod_sieve_discrete`.
-/

/-! ### 1. Splitting `∑' R` into Range 1 (`1 ≤ R ≤ R₁`) and Range 2 (`R₁ < R`) -/

private theorem norm_tsum_split_Icc {f : ℕ → ℂ} (hf0 : f 0 = 0) (hs : Summable f) (R₁ : ℕ) :
    ‖∑' R : ℕ, f R‖ ≤
      (∑ R ∈ Finset.Icc 1 R₁, ‖f R‖) + ‖∑' R : ℕ, if R₁ < R then f R else 0‖ := by
  let f1 : ℕ → ℂ := fun R => if R ∈ Finset.Icc 1 R₁ then f R else 0
  let f2 : ℕ → ℂ := fun R => if R₁ < R then f R else 0
  have hs1 : Summable f1 := summable_of_ne_finset_zero (s := Finset.Icc 1 R₁) fun R hR =>
    ite_eq_right hR
  have hs2 : Summable f2 := Summable.of_norm_bounded hs.norm fun R => by
    dsimp only [f2]; split_ifs <;> simp
  have hsum : (∑' R : ℕ, f R) = (∑' R : ℕ, f1 R) + (∑' R : ℕ, f2 R) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun R => ?_
    dsimp only [f1, f2]
    by_cases h0 : R = 0
    · subst h0; simp [hf0]
    · by_cases hle : R ≤ R₁
      · have hmem : R ∈ Finset.Icc 1 R₁ := Finset.mem_Icc.mpr ⟨by omega, hle⟩
        have hnot : ¬ R₁ < R := by omega
        rw [ite_eq_left hmem, ite_eq_right hnot, add_zero]
      · have hnot : R ∉ Finset.Icc 1 R₁ := fun h => hle (Finset.mem_Icc.mp h).2
        have hgt : R₁ < R := by omega
        rw [ite_eq_right hnot, ite_eq_left hgt, zero_add]
  have hf1_eq : (∑' R : ℕ, f1 R) = ∑ R ∈ Finset.Icc 1 R₁, f R := by
    rw [tsum_eq_sum (s := Finset.Icc 1 R₁) (fun R hR => ite_eq_right hR)]
    exact Finset.sum_congr rfl fun R hR => ite_eq_left hR
  rw [hsum, hf1_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)

theorem norm_exp_two_pi_I_real (r : ℝ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (2 * ↑Real.pi * Complex.I * (r : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero]

theorem norm_exp_mellin_real (t_M r : ℝ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp,
    show (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (r : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero]

private theorem A1_props_of_supp {c : ℕ} {ε : ℤ} {F M Q' d u ξ KW : ℝ} {W : ℝ → ℂ}
    (hc : 1 ≤ c) (hε : |ε| = 1) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hFM : F * M ≤ Q')
    (hd : 0 < d) (hu_lo : d / 4 * Real.exp (-8) ≤ u) (hu_hi : u ≤ 4 * d * Real.exp 8)
    (hξ : |ξ| ≤ prodXiMax) (hKW : 0 ≤ KW)
    (hW_sm : ContDiff ℝ 4 W) (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hW_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ)))
    {C_A1 : ℝ}
    (hCA1 : ∀ {W : ℝ → ℂ} {M KW d u s₁ β₁ : ℝ},
      0 < M → 0 ≤ KW → 0 < d → d / 4 * Real.exp (-8) ≤ u → u ≤ 4 * d * Real.exp 8 →
      1 / 2 ≤ s₁ → s₁ ≤ 2 → |β₁| * M ≤ 12 * Real.exp 8 →
      ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
      let A₁ : ℝ → ℂ := fun x =>
        conj (W x) * R15Spec.profile 0 d (u * s₁ * (x / M)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * x : ℝ) : ℂ))
      ContDiff ℝ 4 A₁ ∧ (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ C_A1 * KW * M ^ (-(k : ℤ))))
    {f₁ : ℕ} (hf₁_supp : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F)) :
    let A₁ : ℝ → ℂ := fun x =>
      conj (W x) * R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * (x / M)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ) * x : ℝ) : ℂ))
    ContDiff ℝ 4 A₁ ∧ (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) ∧
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ C_A1 * KW * M ^ (-(k : ℤ))) := by
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ'_pos : 0 < Q' := by linarith
  have hε1 : |(ε : ℝ)| = 1 := by rw [← Int.cast_abs, hε, Int.cast_one]
  have hs1_lo : 1 / 2 ≤ (f₁ : ℝ) / F := (le_div_iff₀ hF_pos).mpr (by linarith [hf₁_supp.1])
  have hs1_hi : (f₁ : ℝ) / F ≤ 2 := (div_le_iff₀ hF_pos).mpr hf₁_supp.2
  have hβ_bd : |(ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ| * M ≤ 12 * Real.exp 8 := by
    rw [abs_mul, abs_mul, abs_mul, hε1, one_mul, abs_of_pos (by linarith : 0 < (f₁ : ℝ) / F),
      abs_of_pos (by positivity : 0 < F / ((c : ℝ) * Q'))]
    have hFM_div : F * M / ((c : ℝ) * Q') ≤ 1 :=
      (div_le_one (by positivity)).mpr (hFM.trans (le_mul_of_one_le_left hQ'_pos.le (Nat.one_le_cast.mpr hc)))
    calc ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * |ξ| * M
        = ((f₁ : ℝ) / F) * (F * M / ((c : ℝ) * Q')) * |ξ| := by ring
      _ ≤ 2 * 1 * prodXiMax :=
          mul_le_mul (mul_le_mul hs1_hi hFM_div (by positivity) (by norm_num)) hξ (abs_nonneg _) (by norm_num)
      _ ≤ 12 * Real.exp 8 := by unfold prodXiMax; linarith [Real.exp_pos 8]
  exact hCA1 hM_pos hKW hd hu_lo hu_hi hs1_lo hs1_hi hβ_bd hW_sm hW_supp hW_bd

/-! ### 2. Range 1 (`1 ≤ R ≤ R₁`) Total Bound over `c ∈ Icc 1 C₀` -/

private theorem modeRTerm_range1_le {d_s c b g d_g a f₁ R K : ℕ} {σ : ℤ}
    {F M Q' Q_lev t_M KΦ KW K_A K_Ψ C_K δ : ℝ} {Φ W : ℝ → ℂ} {A₁ : ℕ → ℝ → ℂ}
    (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hb : b ∣ d_s) (hg : 1 ≤ g) (hdg : d_g ∣ g)
    (ha : 1 ≤ a) (hga_le : ((g * a : ℕ) : ℝ) ≤ 2 * F) (hf1_pos : 1 ≤ f₁)
    (hga_f1 : g * a ∣ f₁) (hf1_le : (f₁ : ℝ) ≤ 2 * F) (hσ : |σ| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hQlev : Q_lev = (d_s : ℝ) * Q')
    (hFM : F * M ≤ Q') (hδ : 0 < δ) (hcube : ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ))
    (hQbig : 65536 ≤ Q_lev ^ δ)
    (hR_mem : R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / (((g / d_g : ℕ) : ℝ) * (c : ℝ) * Q')⌋₊)
    (hKΦ : 0 ≤ KΦ) (hKW : 0 ≤ KW) (hKA : 0 ≤ K_A) (hKΨ : 0 ≤ K_Ψ) (_hCK : 0 < C_K)
    (hΦ_bd : ∀ x, ‖Φ x‖ ≤ KΦ) (hW_bd : ∀ x, ‖W x‖ ≤ KW)
    (hA1_cont : Continuous (A₁ f₁)) (hA1_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ f₁ x = 0)
    (hA1_bd : ∀ x, ‖A₁ f₁ x‖ ≤ K_A)
    (hΨ_sm : ContDiff ℝ K (fun τ : ℝ => if 0 < τ then (prodPsi τ : ℂ) *
        Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ)) else 0))
    (hΨ_supp : ∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, (if 0 < τ then (prodPsi τ : ℂ) *
        Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ)) else 0) = 0)
    (hΨ_bd : ∀ j ≤ K, ∀ τ, ‖iteratedDeriv j (fun τ : ℝ => if 0 < τ then (prodPsi τ : ℂ) *
        Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ)) else 0) τ‖ ≤ K_Ψ)
    (hr1_t : ∀ {A₁ Ψ : ℝ → ℂ} {M K_A K_Ψ T₀ Φ_rec ξ₁ : ℝ} {R : ℕ} [NeZero R]
      {A_num : ℤ} {u_mod : (ZMod R)ˣ},
      0 < M → 0 ≤ K_A → 0 ≤ K_Ψ → 0 < T₀ → A_num ≠ 0 →
      Continuous A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) → (∀ x, ‖A₁ x‖ ≤ K_A) →
      ContDiff ℝ K Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
      (∀ j ≤ K, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
      4 * |Φ_rec| + 8 * M * |ξ₁| ≤ T₀ / (R : ℝ) → 1 ≤ T₀ / (R : ℝ) →
      ‖∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
          Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / ((t : ℝ) / T₀) : ℝ) : ℂ)) *
            ZMod.stdAddChar (((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * (t : ZMod R)⁻¹)‖ ≤
        10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) +
          4 * C_K * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ))) :
    let h_g := g / d_g
    let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
    let c₀ := (c * L_c) / g
    let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
    ‖modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R‖ ≤
      KΦ * KW * K_Ψ * K_A *
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then
            10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
              4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ))
          else 0 := by
  intro h_g L_c c₀ T₀
  have hQ'_pos : 0 < Q' := by linarith
  have hM_pos : 0 < M := by linarith
  have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hb hd_s
  have hdg_pos : 1 ≤ d_g := Nat.pos_of_dvd_of_pos hdg hg
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg hdg) hdg_pos
  have hLc_pos : 1 ≤ L_c := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
    (Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hb_pos)).ne'
    (Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hg)).ne')
  have hT₀_pos : 0 < T₀ := div_pos hQ'_pos (Nat.cast_pos.mpr (Nat.mul_pos hLc_pos ha))
  have hR_le : (h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q' ≤ 32 * F ^ 2 * M := by
    have h1 : (R : ℝ) ≤ 32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q') :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hR_mem).2
    have hden : 0 < (h_g : ℝ) * (c : ℝ) * Q' := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  unfold modeRTerm
  split_ifs with hR
  · have : NeZero R := ⟨by omega⟩
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f₂ hf₂ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂ hm₂ => ?_)
    by_cases hdvd : h_g ∣ f₂ * m₂
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      have hf2_pos : 1 ≤ f₂ := (Finset.mem_Icc.mp hf₂).1
      have hm2_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
      have hf2_le : (f₂ : ℝ) ≤ 2 * F := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf₂).2
      have hm2_le : (m₂ : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm₂).2
      have hcond := range1_nonstat_cond hd_s hc hb hg hdg ha hga_le hf1_le hf2_le hm2_le hR.1 hσ
        hF hM hQ' hQlev hFM hδ hcube hQbig hR_le
      set A_num : ℤ := ((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ
      have hA_nat_pos : 1 ≤ ((f₂ * m₂) / h_g) * (f₁ / (g * a)) :=
        Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hf2_pos hm2_pos) hdvd) hhg_pos)
          (Nat.div_pos (Nat.le_of_dvd hf1_pos hga_f1) (Nat.mul_pos hg ha))
      have hσ_ne : σ ≠ 0 := by intro h; rw [h, abs_zero] at hσ; norm_num at hσ
      have hA_ne : A_num ≠ 0 := mul_ne_zero (by omega : ((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) ≠ 0) hσ_ne
      have hA_abs : A_num.natAbs = ((f₂ * m₂) / h_g) * (f₁ / (g * a)) := by
        unfold A_num; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hσa : σ.natAbs = 1 := by
          exact_mod_cast (show (σ.natAbs : ℤ) = 1 by rw [Int.natCast_natAbs]; exact hσ)
        rw [hσa, mul_one]
      rcases (ZMod.isUnit_iff_coprime c₀ R).mpr hR.2.2.1.symm with ⟨u_mod, hu_eq⟩
      have hu_inv : ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R) = (c₀ : ZMod R)⁻¹ := by
        rw [← hu_eq, ZMod.inv_coe_unit]
      have ht_bd := hr1_t (u_mod := u_mod) (A_num := A_num) hM_pos hKA hKΨ hT₀_pos hA_ne
        hA1_cont hA1_supp hA1_bd hΨ_sm hΨ_supp hΨ_bd hcond.2.2 hcond.2.1
      have hsum_eq :
          (∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              (if 0 < (t : ℝ) / T₀ then (prodPsi ((t : ℝ) / T₀) : ℂ) *
                Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) else 0) *
              𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')) / ((t : ℝ) / T₀)) *
              Complex.exp (2 * ↑Real.pi * Complex.I *
                (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
              ZMod.stdAddChar
                (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                  (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)) =
          ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
            (if 0 < (t : ℝ) / T₀ then (prodPsi ((t : ℝ) / T₀) : ℂ) *
              Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) else 0) *
            𝓕 (A₁ f₁) (((σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')) / ((t : ℝ) / T₀)) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
            ZMod.stdAddChar (((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * (t : ZMod R)⁻¹) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hu_inv]; unfold A_num; push_cast; rfl
      have hQlev_ge1 : 1 ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
      have hQδ2_pos : 0 < Q_lev ^ (δ / 2) := Real.rpow_pos_of_pos (by linarith) _
      have hzpow_le : (T₀ / (R : ℝ)) ^ (-(K : ℤ)) ≤ (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hQδ2_pos K) (pow_le_pow_left₀ hQδ2_pos.le hcond.1 K)
      have hΦW_le : ‖(Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
          (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ)))‖ ≤ KΦ * KW := by
        rw [norm_mul, norm_mul, norm_mul, norm_exp_mellin_real, norm_exp_mellin_real, mul_one, mul_one]
        exact mul_le_mul (hΦ_bd _) (hW_bd _) (norm_nonneg _) hKΦ
      rw [norm_mul, hsum_eq]
      refine (mul_le_mul hΦW_le ht_bd (norm_nonneg _) (mul_nonneg hKΦ hKW)).trans ?_
      rw [hA_abs]
      have hterm2 : 4 * C_K * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)) ≤
          4 * C_K * K_Ψ * K_A * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)) :=
        mul_le_mul_of_nonneg_left hzpow_le (by positivity)
      have hcomb :
          10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
            4 * C_K * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)) ≤
          K_Ψ * K_A * (10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
            4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ))) := by linarith
      calc (KΦ * KW) * _ ≤ (KΦ * KW) * (K_Ψ * K_A * _) :=
            mul_le_mul_of_nonneg_left hcomb (mul_nonneg hKΦ hKW)
        _ = _ := by ring
    · rw [ite_eq_right hdvd, ite_eq_right hdvd, norm_zero, mul_zero]
  · rw [norm_zero]
    have hQlev_nn : 0 ≤ Q_lev := by rw [hQlev]; positivity
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (zpow_nonneg (Real.rpow_nonneg hQlev_nn _) _))
      · exact le_rfl)

/-! ### 3. Range 2 (`R > R₁`) Single-`R` Taylor + Divisibility Partition + `range2_t_poisson_eval` -/

private theorem r2RSummand_nonneg {T₀ α_R F₂ M₂ : ℝ} {c₀ A₀ : ℕ} {σ : ℤ} {R : ℕ}
    (hT₀ : 0 ≤ T₀) (hα : 0 ≤ α_R) (hF₂ : 0 ≤ F₂) (hM₂ : 0 ≤ M₂) :
    0 ≤ r2RSummand T₀ α_R F₂ M₂ c₀ A₀ σ R := by
  unfold r2RSummand
  by_cases hR0 : R = 0
  · rw [ite_eq_left hR0]
  · rw [ite_eq_right hR0]
    refine mul_nonneg (mul_nonneg (div_nonneg hT₀ (Nat.cast_nonneg R)) (Real.rpow_nonneg (by positivity) _)) ?_
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · refine tsum_nonneg fun l => ?_
      by_cases hl : l = 0
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    · refine Finset.sum_nonneg fun h₁ _ => Finset.sum_nonneg fun h₂ _ => ?_
      by_cases hd1 : h₁ * h₂ ∣ R
      · rw [ite_eq_left hd1]
        refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun ν _ => ?_
        by_cases hd2 : ν ∣ R / (h₁ * h₂)
        · rw [ite_eq_left hd2]
          refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)
          · refine tsum_nonneg fun l => ?_
            by_cases hl : l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l
            · rw [ite_eq_left hl]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by split_ifs <;> positivity)
            · rw [ite_eq_right hl]
          · refine tsum_nonneg fun l => ?_
            by_cases hl : l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l
            · rw [ite_eq_left hl]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
            · rw [ite_eq_right hl]
          · refine Finset.sum_nonneg fun _ _ => tsum_nonneg fun l => ?_
            by_cases hl : l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l
            · rw [ite_eq_left hl]
              refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (tsum_nonneg fun r => ?_)
              by_cases hr : r = 0
              · rw [ite_eq_left hr]
              · rw [ite_eq_right hr]
                refine tsum_nonneg fun k => ?_
                by_cases hk : k = 0
                · rw [ite_eq_left hk]
                · rw [ite_eq_right hk]; dsimp only; split_ifs <;> positivity
            · rw [ite_eq_right hl]
        · rw [ite_eq_right hd2]
      · rw [ite_eq_right hd1]

private theorem range2_t_poisson_r2 :
    ∃ C_tp : ℝ, 0 < C_tp ∧
      ∀ {A₁ Ψ Φ₂ W₂ : ℝ → ℂ} {M F₂ M₂ K_A K_Ψ KΦ KW T₀ ξ₁ : ℝ}
        {R c₀ A₀ : ℕ} [NeZero R] {σ : ℤ},
        0 < M → 0 < F₂ → 0 < M₂ → 0 ≤ K_A → 0 ≤ K_Ψ → 0 ≤ KΦ → 0 ≤ KW → 0 < T₀ →
        1 ≤ c₀ → 1 ≤ A₀ → R.Coprime c₀ → |σ| = 1 →
        ContDiff ℝ 4 A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K_A * M ^ (-(k : ℤ))) →
        ContDiff ℝ 2 Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
        (∀ j ≤ 2, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
        ContDiff ℝ 4 Φ₂ → (∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (M₂ / 2) (2 * M₂), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ KW * M₂ ^ (-(k : ℤ))) →
        ‖∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
              ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
                Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
                  ZMod.stdAddChar
                    (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)‖ ≤
          C_tp * K_Ψ * K_A * KΦ * KW * M * r2RSummand T₀ (M * |ξ₁| / (R : ℝ)) F₂ M₂ c₀ A₀ σ R := by
  obtain ⟨C_tp, hCtp, hEval⟩ := range2_t_poisson_eval
  refine ⟨C_tp, hCtp, fun {A₁ Ψ Φ₂ W₂ M F₂ M₂ K_A K_Ψ KΦ KW T₀ ξ₁ R c₀ A₀} inst {σ}
      hM hF₂ hM₂ hKA hKΨ hKΦ hKW hT₀ hc₀ hA₀ hcop hσ
      hA1 hA1s hA1b hΨ hΨs hΨb hΦ hΦs hΦb hW hWs hWb => ?_⟩
  have hRne : R ≠ 0 := NeZero.ne R
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hRne)
  have h1 := hEval (ξ₁ := ξ₁) hM hF₂ hM₂ hKA hKΨ hKΦ hKW hT₀ hc₀ hA₀ hcop hσ
    hA1 hA1s hA1b hΨ hΨs hΨb hΦ hΦs hΦb hW hWs hWb
  refine h1.trans_eq ?_
  unfold r2RSummand
  rw [ite_eq_right hRne, show M * |ξ₁| / (R : ℝ) * (R : ℝ) = M * |ξ₁| by field_simp [hRpos.ne']]
  ring

/-! Clean helper: exact finite arithmetic partition of `h_g ∣ f₂ * m₂` into `(h_f, δ_f, f₂'', m₂')`. -/
private theorem sum_dvd_prod_partition {h_g : ℕ} {F M : ℝ} (hhg : 1 ≤ h_g) (hF : 1 ≤ F) (hM : 1 ≤ M)
    (G : ℕ → ℕ → ℂ) :
    (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        if h_g ∣ f₂ * m₂ then G f₂ m₂ else 0) =
      ∑ h_f ∈ h_g.divisors,
        let h_m := h_g / h_f
        ∑ δ_f ∈ h_m.divisors,
          ((ArithmeticFunction.moebius δ_f : ℤ) : ℂ) *
            ∑ f₂'' ∈ Finset.Icc 1 ⌊2 * (F / ((h_f * δ_f : ℕ) : ℝ))⌋₊,
              ∑ m₂' ∈ Finset.Icc 1 ⌊2 * (M / (h_m : ℝ))⌋₊,
                G ((h_f * δ_f) * f₂'') (h_m * m₂') := by
  have hpart_hf :
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then G f₂ m₂ else 0) =
        ∑ h_f ∈ h_g.divisors, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          if Nat.gcd h_g f₂ = h_f then
            ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if (h_g / h_f) ∣ m₂ then G f₂ m₂ else 0
          else 0 := by
    symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    have hmem : Nat.gcd h_g f₂ ∈ h_g.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩
    rw [Finset.sum_ite_eq h_g.divisors (Nat.gcd h_g f₂), ite_eq_left hmem]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    set d := Nat.gcd h_g f₂
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left f₂ hhg
    have hcop : (h_g / d).Coprime (f₂ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hiff : h_g ∣ f₂ * m₂ ↔ (h_g / d) ∣ m₂ := by
      have h1 : h_g = d * (h_g / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left h_g f₂)).symm
      have h2 : f₂ = d * (f₂ / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right h_g f₂)).symm
      conv_lhs => rw [h1, h2, mul_assoc, Nat.mul_dvd_mul_iff_left hd_pos]
      exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
    by_cases h : (h_g / d) ∣ m₂
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  rw [hpart_hf]
  refine Finset.sum_congr rfl fun h_f hhf => ?_
  set h_m := h_g / h_f
  have hhf_dvd : h_f ∣ h_g := (Nat.mem_divisors.mp hhf).1
  have hhf_pos : 1 ≤ h_f := Nat.pos_of_mem_divisors hhf
  have hhm_pos : 1 ≤ h_m := Nat.div_pos (Nat.le_of_dvd hhg hhf_dvd) hhf_pos
  have hprod_hg : h_f * h_m = h_g := Nat.mul_div_cancel' hhf_dvd
  -- Reindex `m₂ = h_m * m₂'`.
  have hm2_eq (f₂ : ℕ) :
      (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_m ∣ m₂ then G f₂ m₂ else 0) =
        ∑ m₂' ∈ Finset.Icc 1 ⌊2 * (M / (h_m : ℝ))⌋₊, G f₂ (h_m * m₂') := by
    refine Finset.sum_bij_ne_zero (fun m₂ _ _ => m₂ / h_m) ?_ ?_ ?_ ?_
    · intro m₂ hm₂ hne0
      have hdvd : h_m ∣ m₂ := by by_contra hn; exact hne0 (ite_eq_right hn)
      have hm := Finset.mem_Icc.mp hm₂
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm.1 hdvd) hhm_pos, Nat.le_floor ?_⟩
      have h1 : (m₂ : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by positivity)).mp hm.2
      have h2 : ((m₂ / h_m : ℕ) : ℝ) * (h_m : ℝ) = (m₂ : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd)
      rw [show 2 * (M / (h_m : ℝ)) = 2 * M / (h_m : ℝ) by ring,
        le_div_iff₀ (Nat.cast_pos.mpr hhm_pos), h2]
      exact h1
    · intro m₁ _ hne1 m₂ _ hne2 heq
      have h1 : h_m ∣ m₁ := by by_contra hn; exact hne1 (ite_eq_right hn)
      have h2 : h_m ∣ m₂ := by by_contra hn; exact hne2 (ite_eq_right hn)
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro m₂' hm₂' hne0
      have hm := Finset.mem_Icc.mp hm₂'
      have hmem : h_m * m₂' ∈ Finset.Icc 1 ⌊2 * M⌋₊ := by
        refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hhm_pos hm.1, Nat.le_floor ?_⟩
        have h1 : (m₂' : ℝ) ≤ 2 * (M / (h_m : ℝ)) := (Nat.le_floor_iff (by positivity)).mp hm.2
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h_m)
        have h3 : (h_m : ℝ) * (2 * (M / (h_m : ℝ))) = 2 * M := by
          field_simp [(Nat.cast_pos.mpr hhm_pos).ne']
        push_cast; linarith
      refine ⟨h_m * m₂', hmem, ?_, Nat.mul_div_cancel_left m₂' hhm_pos⟩
      intro h0; apply hne0; rwa [ite_eq_left (dvd_mul_right h_m m₂')] at h0
    · intro m₂ _ hne0
      have hdvd : h_m ∣ m₂ := by by_contra hn; exact hne0 (ite_eq_right hn)
      rw [ite_eq_left hdvd, Nat.mul_div_cancel' hdvd]
  simp_rw [hm2_eq]
  -- Expand `gcd h_g f₂ = h_f ↔ h_f ∣ f₂ ∧ (f₂ / h_f).Coprime h_m` via Möbius `δ_f ∈ h_m.divisors`.
  have hgcd_iff (f₂ : ℕ) : Nat.gcd h_g f₂ = h_f ↔ h_f ∣ f₂ ∧ (f₂ / h_f).Coprime h_m := by
    constructor
    · intro h
      have hd : h_f ∣ f₂ := by rw [← h]; exact Nat.gcd_dvd_right _ _
      refine ⟨hd, ?_⟩
      have hcop := Nat.coprime_div_gcd_div_gcd (m := h_g) (n := f₂) (by rw [h]; exact hhf_pos)
      rw [h] at hcop; exact hcop.symm
    · rintro ⟨hd, hcop⟩
      calc Nat.gcd h_g f₂ = Nat.gcd (h_f * h_m) (h_f * (f₂ / h_f)) := by
            rw [hprod_hg, Nat.mul_div_cancel' hd]
        _ = h_f * Nat.gcd h_m (f₂ / h_f) := Nat.gcd_mul_left h_f h_m (f₂ / h_f)
        _ = h_f := by rw [hcop.symm.gcd_eq_one, mul_one]
  have hstep_f :
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          if Nat.gcd h_g f₂ = h_f then ∑ m₂' ∈ Finset.Icc 1 ⌊2 * (M / (h_m : ℝ))⌋₊, G f₂ (h_m * m₂')
          else 0) =
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ δ_f ∈ h_m.divisors,
          if h_f * δ_f ∣ f₂ then
            ((ArithmeticFunction.moebius δ_f : ℤ) : ℂ) *
              ∑ m₂' ∈ Finset.Icc 1 ⌊2 * (M / (h_m : ℝ))⌋₊, G f₂ (h_m * m₂')
          else 0 := by
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    by_cases hd : h_f ∣ f₂
    · have hmoeb := (sum_moebius_divisors_coprime_C (f₂ / h_f) h_m hhm_pos).symm
      have hmul_sum :
          (if (f₂ / h_f).Coprime h_m then (1 : ℂ) else 0) *
            (∑ m₂' ∈ Finset.Icc 1 ⌊2 * (M / (h_m : ℝ))⌋₊, G f₂ (h_m * m₂')) =
          ∑ δ_f ∈ h_m.divisors, if h_f * δ_f ∣ f₂ then
            ((ArithmeticFunction.moebius δ_f : ℤ) : ℂ) *
              ∑ m₂' ∈ Finset.Icc 1 ⌊2 * (M / (h_m : ℝ))⌋₊, G f₂ (h_m * m₂')
          else 0 := by
        rw [hmoeb, Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ_f _ => ?_
        have hiff : δ_f ∣ f₂ / h_f ↔ h_f * δ_f ∣ f₂ := by
          conv_rhs => rw [← Nat.mul_div_cancel' hd]
          exact (Nat.mul_dvd_mul_iff_left hhf_pos).symm
        by_cases hδ : δ_f ∣ f₂ / h_f
        · rw [ite_eq_left hδ, ite_eq_left (hiff.mp hδ)]
        · rw [ite_eq_right hδ, ite_eq_right (fun h => hδ (hiff.mpr h)), zero_mul]
      rw [← hmul_sum]
      by_cases hcop : (f₂ / h_f).Coprime h_m
      · rw [ite_eq_left ((hgcd_iff f₂).mpr ⟨hd, hcop⟩), ite_eq_left hcop, one_mul]
      · rw [ite_eq_right (fun h => hcop ((hgcd_iff f₂).mp h).2), ite_eq_right hcop, zero_mul]
    · rw [ite_eq_right (fun h => hd ((hgcd_iff f₂).mp h).1)]
      symm; refine Finset.sum_eq_zero fun δ_f _ => ?_
      exact ite_eq_right (fun h => hd (dvd_trans (dvd_mul_right h_f δ_f) h))
  rw [hstep_f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ_f hδf => ?_
  have hδf_pos : 1 ≤ δ_f := Nat.pos_of_mem_divisors hδf
  have hprod_pos : 1 ≤ h_f * δ_f := Nat.mul_pos hhf_pos hδf_pos
  rw [Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun f₂ _ _ => f₂ / (h_f * δ_f)) ?_ ?_ ?_ ?_
  · intro f₂ hf₂ hne0
    have hdvd : h_f * δ_f ∣ f₂ := by by_contra hn; exact hne0 (ite_eq_right hn)
    have hf := Finset.mem_Icc.mp hf₂
    refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hf.1 hdvd) hprod_pos, Nat.le_floor ?_⟩
    have h1 : (f₂ : ℝ) ≤ 2 * F := (Nat.le_floor_iff (by positivity)).mp hf.2
    have h2 : ((f₂ / (h_f * δ_f) : ℕ) : ℝ) * ((h_f * δ_f : ℕ) : ℝ) = (f₂ : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd)
    rw [show 2 * (F / ((h_f * δ_f : ℕ) : ℝ)) = 2 * F / ((h_f * δ_f : ℕ) : ℝ) by ring,
      le_div_iff₀ (Nat.cast_pos.mpr hprod_pos), h2]
    exact h1
  · intro f₁ _ hne1 f₂ _ hne2 heq
    have h1 : h_f * δ_f ∣ f₁ := by by_contra hn; exact hne1 (ite_eq_right hn)
    have h2 : h_f * δ_f ∣ f₂ := by by_contra hn; exact hne2 (ite_eq_right hn)
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  · intro f₂'' hf₂'' hne0
    have hf := Finset.mem_Icc.mp hf₂''
    have hmem : (h_f * δ_f) * f₂'' ∈ Finset.Icc 1 ⌊2 * F⌋₊ := by
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hprod_pos hf.1, Nat.le_floor ?_⟩
      have h1 : (f₂'' : ℝ) ≤ 2 * (F / ((h_f * δ_f : ℕ) : ℝ)) := (Nat.le_floor_iff (by positivity)).mp hf.2
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (h_f * δ_f))
      have h3 : ((h_f * δ_f : ℕ) : ℝ) * (2 * (F / ((h_f * δ_f : ℕ) : ℝ))) = 2 * F := by
        field_simp [(Nat.cast_pos.mpr hprod_pos).ne']
      rw [Nat.cast_mul]; linarith
    refine ⟨(h_f * δ_f) * f₂'', hmem, ?_, Nat.mul_div_cancel_left f₂'' hprod_pos⟩
    intro h0; apply hne0; rwa [ite_eq_left (dvd_mul_right (h_f * δ_f) f₂'')] at h0
  · intro f₂ _ hne0
    have hdvd : h_f * δ_f ∣ f₂ := by by_contra hn; exact hne0 (ite_eq_right hn)
    rw [ite_eq_left hdvd, Nat.mul_div_cancel' hdvd]

/-- Single-`R` Range 2 (`R > R₁`) bound of `‖modeRTerm ... R‖` in terms of `r2RSummand`. -/
private theorem modeRTerm_range2_single_R_bound {c g d_g L_c c₀ a f₁ R : ℕ} {σ : ℤ}
    {F M Q' t_M KΦ KW K_A C_Ψ2 C_mt C_tp : ℝ} {Φ W : ℝ → ℂ} {A₁ : ℕ → ℝ → ℂ}
    (hc : 1 ≤ c) (hg : 1 ≤ g) (hdg : d_g ∣ g) (hLc : 1 ≤ L_c) (hc₀ : 1 ≤ c₀) (ha : 1 ≤ a)
    (hf1_pos : 1 ≤ f₁) (hga_f1 : g * a ∣ f₁) (hf1_le : (f₁ : ℝ) ≤ 2 * F) (hσ : |σ| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q')
    (hR_gt : ⌊32 * F ^ 2 * M / (((g / d_g : ℕ) : ℝ) * (c : ℝ) * Q')⌋₊ < R)
    (hKΦ : 0 ≤ KΦ) (hKW : 0 ≤ KW) (hKA : 0 ≤ K_A)
    (hCΨ2 : 0 < C_Ψ2) (hCmt : 0 < C_mt) (hCtp : 0 < C_tp)
    (hΦ_sm : ContDiff ℝ 4 Φ) (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ)))
    (hW_sm : ContDiff ℝ 4 W) (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hW_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ)))
    (hA1_sm : ContDiff ℝ 4 (A₁ f₁)) (hA1_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ f₁ x = 0)
    (hA1_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (A₁ f₁) x‖ ≤ K_A * M ^ (-(k : ℤ)))
    (hΨ2 : ∀ (t_M : ℝ) (j : ℕ),
      let Ψ : ℝ → ℂ := fun τ =>
        if 0 < τ then (prodPsi τ : ℂ) *
          Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
        else 0
      ContDiff ℝ 2 Ψ ∧ (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) ∧
        (∀ m ≤ 2, ∀ τ, ‖iteratedDeriv m Ψ τ‖ ≤ C_Ψ2 * (1 + |t_M|) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * (4 / 3 : ℝ) ^ j))
    (hmt : ∀ {W : ℝ → ℂ} {L K h t_M : ℝ} (j : ℕ),
      0 < L → 0 ≤ K → 0 < h →
      ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (L / 2) (2 * L), W x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ K * L ^ (-(k : ℤ))) →
      let f : ℝ → ℂ := fun x =>
        if 0 < x then
          W (h * x) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (h * x / L) : ℂ)) *
            (((h * x / (2 * L) : ℝ) : ℂ) ^ j)
        else 0
      ContDiff ℝ 4 f ∧ (∀ x ∉ Set.Icc (L / (2 * h)) (2 * L / h), f x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k f x‖ ≤ C_mt * K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(k : ℤ))))
    (htp : ∀ {A₁ Ψ Φ₂ W₂ : ℝ → ℂ} {M F₂ M₂ K_A K_Ψ KΦ KW T₀ ξ₁ : ℝ}
      {R c₀ A₀ : ℕ} [NeZero R] {σ : ℤ},
      0 < M → 0 < F₂ → 0 < M₂ → 0 ≤ K_A → 0 ≤ K_Ψ → 0 ≤ KΦ → 0 ≤ KW → 0 < T₀ →
      1 ≤ c₀ → 1 ≤ A₀ → R.Coprime c₀ → |σ| = 1 →
      ContDiff ℝ 4 A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K_A * M ^ (-(k : ℤ))) →
      ContDiff ℝ 2 Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
      (∀ j ≤ 2, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
      ContDiff ℝ 4 Φ₂ → (∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ))) →
      ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (M₂ / 2) (2 * M₂), W₂ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ KW * M₂ ^ (-(k : ℤ))) →
      ‖∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
          Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
                ZMod.stdAddChar
                  (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)‖ ≤
        C_tp * K_Ψ * K_A * KΦ * KW * M * r2RSummand T₀ (M * |ξ₁| / (R : ℝ)) F₂ M₂ c₀ A₀ σ R) :
    let h_g := g / d_g
    let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
    let α_R := M * (h_g : ℝ) / ((c : ℝ) * Q')
    ‖modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R‖ ≤
      C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * KΦ * KW * K_A * (1 + |t_M|) ^ 10 * M *
        ∑ h_f ∈ h_g.divisors,
          let h_m := h_g / h_f
          ∑ δ_f ∈ h_m.divisors,
            r2RSummand T₀ α_R (F / ((h_f * δ_f : ℕ) : ℝ)) (M / (h_m : ℝ)) c₀ (δ_f * (f₁ / (g * a))) σ R := by
  intro h_g T₀ α_R
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ'_pos : 0 < Q' := by linarith
  have hdg_pos : 1 ≤ d_g := Nat.pos_of_dvd_of_pos hdg hg
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg hdg) hdg_pos
  have hT₀_pos : 0 < T₀ := div_pos hQ'_pos (Nat.cast_pos.mpr (Nat.mul_pos hLc ha))
  have hσ1 : |(σ : ℝ)| = 1 := by rw [← Int.cast_abs, hσ, Int.cast_one]
  unfold modeRTerm
  split_ifs with hR
  · have : NeZero R := ⟨by omega⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR.1
    have hR_lb : 32 * F ^ 2 * M < (h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q' := by
      have h1 : 32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q') < (R : ℝ) :=
        (Nat.floor_lt (by positivity)).mp hR_gt
      have h2 := (div_lt_iff₀ (by positivity : 0 < (h_g : ℝ) * (c : ℝ) * Q')).mp h1
      linarith
    set z_R : ℂ := 2 * ↑Real.pi * Complex.I *
      (((-(σ : ℝ) * (8 * F ^ 2 * M) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q')) : ℝ) : ℂ)
    have hz_le2 : ‖z_R‖ ≤ 2 := by
      unfold z_R
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_real, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
        abs_div, abs_mul, abs_neg, hσ1, one_mul,
        abs_of_pos (by positivity : 0 < 8 * F ^ 2 * M),
        abs_of_pos (by positivity : 0 < (h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q')]
      have hdiv : 8 * F ^ 2 * M / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc 2 * Real.pi * (8 * F ^ 2 * M / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q'))
          ≤ 2 * Real.pi * (1 / 4) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ ≤ 2 := by linarith [Real.pi_lt_four]
    let ξ₁ : ℝ := (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')
    let Ψ_j (j : ℕ) (τ : ℝ) : ℂ :=
      if 0 < τ then (prodPsi τ : ℂ) *
        Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
      else 0
    let Φ_j (j : ℕ) (x : ℝ) : ℂ :=
      if 0 < x then
        Φ x * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (x / F) : ℂ)) *
          (((x / (2 * F) : ℝ) : ℂ) ^ j)
      else 0
    let W_j (j : ℕ) (x : ℝ) : ℂ :=
      if 0 < x then
        W x * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (x / M) : ℂ)) *
          (((x / (2 * M) : ℝ) : ℂ) ^ j)
      else 0
    let InnerJ (j : ℕ) : ℂ :=
      ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        if h_g ∣ f₂ * m₂ then
          Φ_j j (f₂ : ℝ) * W_j j (m₂ : ℝ) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
              ZMod.stdAddChar
                (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                  (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)
        else 0
    -- Step A: Taylor-expand `exp(2πi Φ_rec / τ)` and pull `∑' j` outside `(f₂, m₂, t)`.
    have htaylor_pull :
        (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then
            (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
            (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              (if 0 < (t : ℝ) / T₀ then (prodPsi ((t : ℝ) / T₀) : ℂ) *
                Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) else 0) *
              𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
              Complex.exp (2 * ↑Real.pi * Complex.I *
                (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
              ZMod.stdAddChar
                (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                  (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)
          else 0) =
        ∑' j : ℕ, (z_R ^ j / (j.factorial : ℂ)) * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j * InnerJ j := by
      have hs_single (f₂ m₂ t : ℕ) (ht : t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R)) :
          Summable (fun j : ℕ =>
            (z_R ^ j / (j.factorial : ℂ)) * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j *
              (Φ_j j (f₂ : ℝ) * W_j j (m₂ : ℝ) *
                (Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
                  ZMod.stdAddChar
                    (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                      (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)))) := by
        have ht_pos : 0 < (t : ℝ) / T₀ := div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1) hT₀_pos
        set B_base : ℝ := ‖Φ (f₂ : ℝ)‖ * ‖W (m₂ : ℝ)‖ * |prodPsi ((t : ℝ) / T₀)| * ((t : ℝ) / T₀)⁻¹ *
          ‖𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀))‖
        set r_scale : ℝ := ‖z_R‖ * ((f₁ : ℝ) / (2 * F)) * ((f₂ : ℝ) / (2 * F)) * ((m₂ : ℝ) / (2 * M)) * ((t : ℝ) / T₀)⁻¹
        refine Summable.of_norm_bounded (g := fun j : ℕ => B_base * (r_scale ^ j / (j.factorial : ℝ)))
          ((Real.summable_pow_div_factorial r_scale).mul_left B_base) fun j => ?_
        have hΨj_n : ‖Ψ_j j ((t : ℝ) / T₀)‖ = |prodPsi ((t : ℝ) / T₀)| * ((t : ℝ) / T₀)⁻¹ * (((t : ℝ) / T₀)⁻¹) ^ j := by
          dsimp only [Ψ_j]; rw [ite_eq_left ht_pos, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)).re =
              -(1 + (j : ℝ)) * Real.log ((t : ℝ) / T₀) := by
            simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
              Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
              Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
            ring
          rw [hre, show -(1 + (j : ℝ)) * Real.log ((t : ℝ) / T₀) =
              -Real.log ((t : ℝ) / T₀) + (j : ℕ) * (-Real.log ((t : ℝ) / T₀)) by ring,
            Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log ht_pos]
          ring
        have hΦj_n : ‖Φ_j j (f₂ : ℝ)‖ ≤ ‖Φ (f₂ : ℝ)‖ * ((f₂ : ℝ) / (2 * F)) ^ j := by
          dsimp only [Φ_j]; split_ifs with hf
          · rw [norm_mul, norm_mul, norm_exp_mellin_real, mul_one, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
          · simp; positivity
        have hWj_n : ‖W_j j (m₂ : ℝ)‖ ≤ ‖W (m₂ : ℝ)‖ * ((m₂ : ℝ) / (2 * M)) ^ j := by
          dsimp only [W_j]; split_ifs with hm
          · rw [norm_mul, norm_mul, norm_exp_mellin_real, mul_one, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
          · simp; positivity
        have hstd : ‖ZMod.stdAddChar (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
            (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)‖ = 1 := (ZMod.toCircle _).norm_coe
        simp_rw [norm_mul, norm_div, norm_pow]
        rw [Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity), hstd, mul_one, hΨj_n]
        calc (‖z_R‖ ^ j / (j.factorial : ℝ)) * ((f₁ : ℝ) / (2 * F)) ^ j *
              (‖Φ_j j (f₂ : ℝ)‖ * ‖W_j j (m₂ : ℝ)‖ *
                (|prodPsi ((t : ℝ) / T₀)| * ((t : ℝ) / T₀)⁻¹ * (((t : ℝ) / T₀)⁻¹) ^ j * ‖𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀))‖))
            ≤ (‖z_R‖ ^ j / (j.factorial : ℝ)) * ((f₁ : ℝ) / (2 * F)) ^ j *
              ((‖Φ (f₂ : ℝ)‖ * ((f₂ : ℝ) / (2 * F)) ^ j) * (‖W (m₂ : ℝ)‖ * ((m₂ : ℝ) / (2 * M)) ^ j) *
                (|prodPsi ((t : ℝ) / T₀)| * ((t : ℝ) / T₀)⁻¹ * (((t : ℝ) / T₀)⁻¹) ^ j * ‖𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀))‖)) := by
              gcongr
          _ = B_base * (r_scale ^ j / (j.factorial : ℝ)) := by
              unfold B_base r_scale; simp only [mul_pow]; ring
      have hterm_eq (f₂ : ℕ) (hf₂ : f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊)
          (m₂ : ℕ) (hm₂ : m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊)
          (t : ℕ) (ht : t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R)) :
          (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
          (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
          ((if 0 < (t : ℝ) / T₀ then (prodPsi ((t : ℝ) / T₀) : ℂ) *
              Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) else 0) *
            𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
            ZMod.stdAddChar
              (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)) =
          ∑' j : ℕ, (z_R ^ j / (j.factorial : ℂ)) * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j *
            (Φ_j j (f₂ : ℝ) * W_j j (m₂ : ℝ) *
              (Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
                ZMod.stdAddChar
                  (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                    (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹))) := by
        have hf2_pos : (0 : ℝ) < (f₂ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hf₂).1
        have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm₂).1
        have ht_pos : 0 < (t : ℝ) / T₀ := div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1) hT₀_pos
        set w_arg : ℂ := z_R * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) * (((f₂ : ℝ) / (2 * F) : ℝ) : ℂ) *
          (((m₂ : ℝ) / (2 * M) : ℝ) : ℂ) * ((((t : ℝ) / T₀)⁻¹ : ℝ) : ℂ)
        have hw_eq : 2 * ↑Real.pi * Complex.I *
            (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ) =
            w_arg := by
          unfold w_arg z_R
          have hreal : -(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀) =
              (-(σ : ℝ) * (8 * F ^ 2 * M) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q')) *
                ((f₁ : ℝ) / (2 * F)) * ((f₂ : ℝ) / (2 * F)) * ((m₂ : ℝ) / (2 * M)) * ((t : ℝ) / T₀)⁻¹ := by
            field_simp [hF_pos.ne', hM_pos.ne', (Nat.cast_pos.mpr hhg_pos).ne', hR_pos.ne',
              (Nat.cast_pos.mpr hc).ne', hQ'_pos.ne', ht_pos.ne']; ring
          rw [hreal]; push_cast; ring
        have hexp_w : Complex.exp w_arg = ∑' j : ℕ, w_arg ^ j / (j.factorial : ℂ) := by
          rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
        rw [hw_eq, hexp_w]
        simp_rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
        refine tsum_congr fun j => ?_
        dsimp only [Φ_j, W_j, Ψ_j]
        simp only [ite_eq_left hf2_pos, ite_eq_left hm2_pos, ite_eq_left ht_pos]
        have hτj : ((((t : ℝ) / T₀)⁻¹ : ℝ) : ℂ) ^ j = Complex.exp (-(j : ℂ) * (Real.log ((t : ℝ) / T₀) : ℂ)) := by
          rw [← Complex.ofReal_pow]
          conv_lhs => rw [← Real.exp_log ht_pos, ← Real.exp_neg, ← Real.exp_nat_mul]
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        have hexp_j :
            Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) *
              ((((t : ℝ) / T₀)⁻¹ : ℝ) : ℂ) ^ j =
            Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) := by
          rw [hτj, ← Complex.exp_add]; congr 1; ring
        unfold w_arg
        simp only [mul_pow]
        set Z := ZMod.stdAddChar
          (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
            (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)
        calc (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
              (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
              ((prodPsi ((t : ℝ) / T₀) : ℂ) *
                Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) *
                𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
                (z_R ^ j * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j * (((f₂ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j *
                  (((m₂ : ℝ) / (2 * M) : ℝ) : ℂ) ^ j * ((((t : ℝ) / T₀)⁻¹ : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) * Z)
            = (z_R ^ j / (j.factorial : ℂ)) * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j *
              ((Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ)) *
                  (((f₂ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j) *
                (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ)) *
                  (((m₂ : ℝ) / (2 * M) : ℝ) : ℂ) ^ j) *
                ((prodPsi ((t : ℝ) / T₀) : ℂ) *
                  (Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) *
                    ((((t : ℝ) / T₀)⁻¹ : ℝ) : ℂ) ^ j) *
                  𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) * Z)) := by ring
          _ = _ := by rw [hexp_j]
      have hswap_t (f₂ : ℕ) (hf₂ : f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊)
          (m₂ : ℕ) (hm₂ : m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊) :
          (if h_g ∣ f₂ * m₂ then
            (Φ (f₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((f₂ : ℝ) / F) : ℂ))) *
            (W (m₂ : ℝ) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((m₂ : ℝ) / M) : ℂ))) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              (if 0 < (t : ℝ) / T₀ then (prodPsi ((t : ℝ) / T₀) : ℂ) *
                Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((t : ℝ) / T₀) : ℂ)) else 0) *
              𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
              Complex.exp (2 * ↑Real.pi * Complex.I *
                (((-(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') / ((t : ℝ) / T₀)) : ℝ) : ℂ)) *
              ZMod.stdAddChar
                (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                  (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)
          else 0) =
          ∑' j : ℕ, (z_R ^ j / (j.factorial : ℂ)) * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j *
            if h_g ∣ f₂ * m₂ then
              Φ_j j (f₂ : ℝ) * W_j j (m₂ : ℝ) *
                ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
                  Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
                  ZMod.stdAddChar
                    (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                      (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)
            else 0 := by
        by_cases hdvd : h_g ∣ f₂ * m₂
        · rw [ite_eq_left hdvd, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun t ht => hterm_eq f₂ hf₂ m₂ hm₂ t ht]
          rw [← Summable.tsum_finsetSum (fun t ht => hs_single f₂ m₂ t ht)]
          refine tsum_congr fun j => ?_
          rw [ite_eq_left hdvd, Finset.mul_sum, Finset.mul_sum]
        · rw [ite_eq_right hdvd]; symm
          rw [tsum_congr fun j => by rw [ite_eq_right hdvd, mul_zero], tsum_zero]
      have hs_fm (f₂ : ℕ) (m₂ : ℕ) :
          Summable (fun j : ℕ =>
            (z_R ^ j / (j.factorial : ℂ)) * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j *
              if h_g ∣ f₂ * m₂ then
                Φ_j j (f₂ : ℝ) * W_j j (m₂ : ℝ) *
                  ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
                    Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
                    ZMod.stdAddChar
                      (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                        (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)
              else 0) := by
        by_cases hdvd : h_g ∣ f₂ * m₂
        · refine (summable_sum fun t ht => hs_single f₂ m₂ t ht).congr fun j => ?_
          rw [ite_eq_left hdvd, Finset.mul_sum, Finset.mul_sum]
        · exact (summable_zero : Summable fun _ : ℕ => (0 : ℂ)).congr fun j => by rw [ite_eq_right hdvd, mul_zero]
      rw [Finset.sum_congr rfl fun f₂ hf₂ => Finset.sum_congr rfl fun m₂ hm₂ => hswap_t f₂ hf₂ m₂ hm₂]
      rw [Finset.sum_congr rfl fun f₂ _ => (Summable.tsum_finsetSum fun m₂ _ => hs_fm f₂ m₂).symm,
        ← Summable.tsum_finsetSum fun f₂ _ => summable_sum fun m₂ _ => hs_fm f₂ m₂]
      refine tsum_congr fun j => ?_
      dsimp only [InnerJ]; simp_rw [Finset.mul_sum]
    -- Step B: Bound `‖InnerJ j‖` for every `j : ℕ` via `sum_dvd_prod_partition` + `htp`!
    have hInner_bd (j : ℕ) :
        ‖InnerJ j‖ ≤
          C_tp * (C_Ψ2 * (1 + |t_M|) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * (4 / 3 : ℝ) ^ j) * K_A *
            (C_mt * KΦ * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4) *
            (C_mt * KW * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4) * M *
            ∑ h_f ∈ h_g.divisors,
              let h_m := h_g / h_f
              ∑ δ_f ∈ h_m.divisors,
                r2RSummand T₀ α_R (F / ((h_f * δ_f : ℕ) : ℝ)) (M / (h_m : ℝ)) c₀ (δ_f * (f₁ / (g * a))) σ R := by
      have hpart := sum_dvd_prod_partition hhg_pos hF hM (fun f₂ m₂ =>
        Φ_j j (f₂ : ℝ) * W_j j (m₂ : ℝ) *
          ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
            Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
            ZMod.stdAddChar
              (((((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹))
      change ‖∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, _‖ ≤ _
      rw [hpart, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h_f hhf => ?_)
      set h_m := h_g / h_f
      have hhf_dvd : h_f ∣ h_g := (Nat.mem_divisors.mp hhf).1
      have hhf_pos : 1 ≤ h_f := Nat.pos_of_mem_divisors hhf
      have hhm_pos : 1 ≤ h_m := Nat.div_pos (Nat.le_of_dvd hhg_pos hhf_dvd) hhf_pos
      have hprod_hg : h_f * h_m = h_g := Nat.mul_div_cancel' hhf_dvd
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ_f hδf => ?_)
      have hδf_pos : 1 ≤ δ_f := Nat.pos_of_mem_divisors hδf
      have hμ1 : ‖((ArithmeticFunction.moebius δ_f : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_C_le_one δ_f
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      set F₂ : ℝ := F / ((h_f * δ_f : ℕ) : ℝ)
      set M₂ : ℝ := M / (h_m : ℝ)
      set A₀ : ℕ := δ_f * (f₁ / (g * a))
      have hF₂_pos : 0 < F₂ := div_pos hF_pos (Nat.cast_pos.mpr (Nat.mul_pos hhf_pos hδf_pos))
      have hM₂_pos : 0 < M₂ := div_pos hM_pos (Nat.cast_pos.mpr hhm_pos)
      have hA₀_pos : 1 ≤ A₀ := Nat.mul_pos hδf_pos (Nat.div_pos (Nat.le_of_dvd hf1_pos hga_f1) (Nat.mul_pos hg ha))
      obtain ⟨hΨj_sm, hΨj_supp, hΨj_bd⟩ := hΨ2 t_M j
      obtain ⟨hΦ2_sm, hΦ2_supp, hΦ2_bd⟩ := hmt j hF_pos hKΦ (Nat.cast_pos.mpr (Nat.mul_pos hhf_pos hδf_pos)) hΦ_sm hΦ_supp hΦ_bd
      obtain ⟨hW2_sm, hW2_supp, hW2_bd⟩ := hmt j hM_pos hKW (Nat.cast_pos.mpr hhm_pos) hW_sm hW_supp hW_bd
      have hΦ2_supp' : ∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂),
          (if 0 < x then Φ (((h_f * δ_f : ℕ) : ℝ) * x) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (((h_f * δ_f : ℕ) : ℝ) * x / F) : ℂ)) *
            (((((h_f * δ_f : ℕ) : ℝ) * x / (2 * F) : ℝ) : ℂ) ^ j) else 0) = 0 := fun x hx =>
        hΦ2_supp x (fun hm => hx ⟨by
          have heq : F / (2 * ((h_f * δ_f : ℕ) : ℝ)) = F₂ / 2 := by unfold F₂; ring
          exact heq ▸ hm.1, by
          have heq : 2 * F / ((h_f * δ_f : ℕ) : ℝ) = 2 * F₂ := by unfold F₂; ring
          exact heq ▸ hm.2⟩)
      have hW2_supp' : ∀ x ∉ Set.Icc (M₂ / 2) (2 * M₂),
          (if 0 < x then W ((h_m : ℝ) * x) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((h_m : ℝ) * x / M) : ℂ)) *
            ((((h_m : ℝ) * x / (2 * M) : ℝ) : ℂ) ^ j) else 0) = 0 := fun x hx =>
        hW2_supp x (fun hm => hx ⟨by
          have heq : M / (2 * (h_m : ℝ)) = M₂ / 2 := by unfold M₂; ring
          exact heq ▸ hm.1, by
          have heq : 2 * M / (h_m : ℝ) = 2 * M₂ := by unfold M₂; ring
          exact heq ▸ hm.2⟩)
      have htp_app := htp (R := R) (c₀ := c₀) (A₀ := A₀) (σ := σ) (ξ₁ := ξ₁) (T₀ := T₀)
        hM_pos hF₂_pos hM₂_pos hKA (by positivity) (by positivity) (by positivity) hT₀_pos
        hc₀ hA₀_pos hR.2.2.1 hσ hA1_sm hA1_supp hA1_bd hΨj_sm hΨj_supp hΨj_bd
        hΦ2_sm hΦ2_supp' hΦ2_bd hW2_sm hW2_supp' hW2_bd
      have hα_eq : M * |ξ₁| / (R : ℝ) = α_R := by
        unfold ξ₁ α_R
        rw [abs_div, abs_mul, abs_mul, hσ1, one_mul,
          abs_of_pos (Nat.cast_pos.mpr hhg_pos), abs_of_pos hR_pos,
          abs_of_pos (by positivity : 0 < (c : ℝ) * Q')]
        field_simp [hR_pos.ne']
      rw [hα_eq] at htp_app
      have heq_inner :
          (∑ f₂'' ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂' ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            Φ_j j (((h_f * δ_f) * f₂'' : ℕ) : ℝ) * W_j j ((h_m * m₂' : ℕ) : ℝ) *
              ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
                Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
                ZMod.stdAddChar
                  (((((((((h_f * δ_f) * f₂'' * (h_m * m₂')) / h_g) * (f₁ / (g * a)) : ℕ) : ℤ) * σ : ZMod R) *
                    (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹))) =
          ∑ f₂'' ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂' ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            (if 0 < (f₂'' : ℝ) then Φ (((h_f * δ_f : ℕ) : ℝ) * (f₂'' : ℝ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (((h_f * δ_f : ℕ) : ℝ) * (f₂'' : ℝ) / F) : ℂ)) *
              (((((h_f * δ_f : ℕ) : ℝ) * (f₂'' : ℝ) / (2 * F) : ℝ) : ℂ) ^ j) else 0) *
            (if 0 < (m₂' : ℝ) then W ((h_m : ℝ) * (m₂' : ℝ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log ((h_m : ℝ) * (m₂' : ℝ) / M) : ℂ)) *
              ((((h_m : ℝ) * (m₂' : ℝ) / (2 * M) : ℝ) : ℂ) ^ j) else 0) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              Ψ_j j ((t : ℝ) / T₀) * 𝓕 (A₁ f₁) (ξ₁ / ((t : ℝ) / T₀)) *
              ZMod.stdAddChar
                (((((A₀ * f₂'' * m₂' : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹) := by
        refine Finset.sum_congr rfl fun f₂'' hf₂'' => Finset.sum_congr rfl fun m₂' hm₂' => ?_
        have hf''_pos : (0 : ℝ) < (f₂'' : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hf₂'').1
        have hm'_pos : (0 : ℝ) < (m₂' : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm₂').1
        have hdiv_eq : ((h_f * δ_f) * f₂'' * (h_m * m₂')) / h_g * (f₁ / (g * a)) = A₀ * f₂'' * m₂' := by
          have h1 : (h_f * δ_f) * f₂'' * (h_m * m₂') = h_g * (δ_f * f₂'' * m₂') := by
            rw [← hprod_hg]; ring
          rw [h1, Nat.mul_div_cancel_left _ hhg_pos]; unfold A₀; ring
        dsimp only [Φ_j, W_j]
        rw [ite_eq_left hf''_pos, ite_eq_left hm'_pos,
          ite_eq_left (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hhf_pos hδf_pos) (Finset.mem_Icc.mp hf₂'').1)),
          ite_eq_left (Nat.cast_pos.mpr (Nat.mul_pos hhm_pos (Finset.mem_Icc.mp hm₂').1)),
          hdiv_eq]
        simp only [Nat.cast_mul]
      rw [heq_inner]
      exact htp_app
    -- Step C: Sum over `j : ℕ` via `tsum_taylor_pow10_le`!
    rw [htaylor_pull]
    set S_R : ℝ := ∑ h_f ∈ h_g.divisors, let h_m := h_g / h_f
      ∑ δ_f ∈ h_m.divisors,
        r2RSummand T₀ α_R (F / ((h_f * δ_f : ℕ) : ℝ)) (M / (h_m : ℝ)) c₀ (δ_f * (f₁ / (g * a))) σ R
    have hS_nn : 0 ≤ S_R := Finset.sum_nonneg fun h_f _ => Finset.sum_nonneg fun δ_f _ =>
      r2RSummand_nonneg hT₀_pos.le (by positivity) (by positivity) (by positivity)
    set B_const : ℝ := C_tp * C_Ψ2 * C_mt ^ 2 * KΦ * KW * K_A * (1 + |t_M|) ^ 10 * M * S_R
    have hB_nn : 0 ≤ B_const := by positivity
    have hdom_j (j : ℕ) :
        ‖(z_R ^ j / (j.factorial : ℂ)) * (((f₁ : ℝ) / (2 * F) : ℝ) : ℂ) ^ j * InnerJ j‖ ≤
          B_const * ((8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 / (j.factorial : ℝ)) := by
      have hf1_div : (f₁ : ℝ) / (2 * F) ≤ 1 := (div_le_one (by positivity)).mpr hf1_le
      have hf1_pow : ((f₁ : ℝ) / (2 * F)) ^ j ≤ 1 := pow_le_one₀ (by positivity) hf1_div
      have hz_pow : ‖z_R‖ ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (norm_nonneg _) hz_le2 j
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc (‖z_R‖ ^ j / (j.factorial : ℝ)) * ((f₁ : ℝ) / (2 * F)) ^ j * ‖InnerJ j‖
          ≤ ((2 : ℝ) ^ j / (j.factorial : ℝ)) * 1 *
            (C_tp * (C_Ψ2 * (1 + |t_M|) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * (4 / 3 : ℝ) ^ j) * K_A *
              (C_mt * KΦ * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4) *
              (C_mt * KW * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4) * M * S_R) := by
            have hnn := hInner_bd j
            have h1 : (‖z_R‖ ^ j / (j.factorial : ℝ)) * ((f₁ : ℝ) / (2 * F)) ^ j ≤
                ((2 : ℝ) ^ j / (j.factorial : ℝ)) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hz_pow (by positivity)) hf1_pow (by positivity) (by positivity)
            exact mul_le_mul h1 hnn (norm_nonneg _) (by positivity)
        _ = B_const * ((8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 / (j.factorial : ℝ)) := by
            unfold B_const
            rw [show (8 / 3 : ℝ) ^ j = (2 : ℝ) ^ j * (4 / 3 : ℝ) ^ j by rw [← mul_pow]; norm_num]
            ring
    obtain ⟨hs_t10, hle_t10⟩ := tsum_taylor_pow10_le
    have hnorm_le := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom_j (hs_t10.mul_left B_const))
    refine hnorm_le.trans ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom_j (hs_t10.mul_left B_const)).tsum_le_tsum
      hdom_j (hs_t10.mul_left B_const) |>.trans ?_)
    rw [tsum_mul_left]
    calc B_const * (∑' j : ℕ, (8 / 3 : ℝ) ^ j * ((j + 1 : ℕ) : ℝ) ^ 10 / (j.factorial : ℝ))
        ≤ B_const * Real.exp (8192 / 3) := mul_le_mul_of_nonneg_left hle_t10 hB_nn
      _ = _ := by unfold B_const S_R; ring
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      r2RSummand_nonneg hT₀_pos.le (by positivity) (by positivity) (by positivity))

/-! ### 4. Combined Range 1 + Range 2 Bound on `∑ c, ‖innerModeSum‖` -/

private def r1CSum (d_s c K : ℕ) (F M Q' Q_lev C_K δ : ℝ) : ℝ :=
  ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ d_g ∈ g.divisors,
    let h_g := g / d_g
    let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
    ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
      let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
      ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then
            ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
              ∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
                ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) *
                  (10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
                   4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)))
          else 0

private def r2CSum (d_s c : ℕ) (F M Q' : ℝ) : ℝ :=
  ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ d_g ∈ g.divisors,
    let h_g := g / d_g
    let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
    ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
      let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
      let α_R := M * (h_g : ℝ) / ((c : ℝ) * Q')
      ∑ h_f ∈ h_g.divisors,
        let h_m := h_g / h_f
        ∑ δ_f ∈ h_m.divisors,
          let F₂ := F / ((h_f * δ_f : ℕ) : ℝ)
          let M₂ := M / (h_m : ℝ)
          ∑ _f₁'' ∈ Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊,
            ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
              ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
                (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2)

private theorem modeRTerm_f1_bound {d_s c K b g d_g L_c c₀ a f₁ : ℕ}
    {F M Q' Q_lev t_M KΦ KW C_c X η C_τ δ C_A1 C_K C_ΨK C_Ψ2 C_mt C_tp : ℝ}
    {Φ W : ℝ → ℂ} {A₁ : ℕ → ℝ → ℂ}
    (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hb_dvd : b ∣ d_s) (hg : 1 ≤ g) (hdg_dvd : d_g ∣ g)
    (hLc_eq : L_c = Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)) (hc₀_eq : c₀ = (c * L_c) / g)
    (hLc_pos : 1 ≤ L_c) (hLc_le : L_c ≤ b * g) (hc₀_pos : 1 ≤ c₀) (hc₀_le : c₀ ≤ b * c)
    (ha : 1 ≤ a) (hga_le : ((g * a : ℕ) : ℝ) ≤ 2 * F)
    (hf1_pos : 1 ≤ f₁) (hga_f1 : g * a ∣ f₁) (hf1_le : (f₁ : ℝ) ≤ 2 * F)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hQlev : Q_lev = (d_s : ℝ) * Q')
    (hFM : F * M ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hc_le : (c : ℝ) ≤ C_c * Q_lev) (hX_eq : X = max 2 (C_c * Q_lev))
    (hδ : 0 < δ) (hcube : ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ)) (hQbig : 65536 ≤ Q_lev ^ δ)
    (hη : 0 < η) (hη12 : 3 * η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η)
    (hKΦ : 0 ≤ KΦ) (hKW : 0 ≤ KW)
    (hCA1_pos : 0 < C_A1) (hCK_pos : 0 < C_K) (hCΨK_pos : 0 < C_ΨK)
    (hCΨ2_pos : 0 < C_Ψ2) (hCmt_pos : 0 < C_mt) (hCtp_pos : 0 < C_tp)
    (hΦ_sm : ContDiff ℝ 4 Φ) (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ)))
    (hW_sm : ContDiff ℝ 4 W) (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hW_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ)))
    (hA1_sm : ContDiff ℝ 4 (A₁ f₁)) (hA1_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ f₁ x = 0)
    (hA1_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (A₁ f₁) x‖ ≤ C_A1 * KW * M ^ (-(k : ℤ)))
    (hr1_t : ∀ {A₁ Ψ : ℝ → ℂ} {M K_A K_Ψ T₀ Φ_rec ξ₁ : ℝ} {R : ℕ} [NeZero R]
      {A_num : ℤ} {u_mod : (ZMod R)ˣ},
      0 < M → 0 ≤ K_A → 0 ≤ K_Ψ → 0 < T₀ → A_num ≠ 0 →
      Continuous A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) → (∀ x, ‖A₁ x‖ ≤ K_A) →
      ContDiff ℝ K Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
      (∀ j ≤ K, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
      4 * |Φ_rec| + 8 * M * |ξ₁| ≤ T₀ / (R : ℝ) → 1 ≤ T₀ / (R : ℝ) →
      ‖∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
          Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / ((t : ℝ) / T₀) : ℝ) : ℂ)) *
            ZMod.stdAddChar (((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * (t : ZMod R)⁻¹)‖ ≤
        10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) +
          4 * C_K * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)))
    (hΨK : ∀ (t_M : ℝ) (j : ℕ),
      let Ψ : ℝ → ℂ := fun τ =>
        if 0 < τ then (prodPsi τ : ℂ) *
          Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
        else 0
      ContDiff ℝ K Ψ ∧ (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) ∧
        (∀ m ≤ K, ∀ τ, ‖iteratedDeriv m Ψ τ‖ ≤ C_ΨK * (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j))
    (hΨ2 : ∀ (t_M : ℝ) (j : ℕ),
      let Ψ : ℝ → ℂ := fun τ =>
        if 0 < τ then (prodPsi τ : ℂ) *
          Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
        else 0
      ContDiff ℝ 2 Ψ ∧ (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) ∧
        (∀ m ≤ 2, ∀ τ, ‖iteratedDeriv m Ψ τ‖ ≤ C_Ψ2 * (1 + |t_M|) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * (4 / 3 : ℝ) ^ j))
    (hmt : ∀ {W : ℝ → ℂ} {L K h t_M : ℝ} (j : ℕ),
      0 < L → 0 ≤ K → 0 < h →
      ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (L / 2) (2 * L), W x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ K * L ^ (-(k : ℤ))) →
      let f : ℝ → ℂ := fun x =>
        if 0 < x then
          W (h * x) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (h * x / L) : ℂ)) *
            (((h * x / (2 * L) : ℝ) : ℂ) ^ j)
        else 0
      ContDiff ℝ 4 f ∧ (∀ x ∉ Set.Icc (L / (2 * h)) (2 * L / h), f x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k f x‖ ≤ C_mt * K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(k : ℤ))))
    (htp : ∀ {A₁ Ψ Φ₂ W₂ : ℝ → ℂ} {M F₂ M₂ K_A K_Ψ KΦ KW T₀ ξ₁ : ℝ}
      {R c₀ A₀ : ℕ} [NeZero R] {σ : ℤ},
      0 < M → 0 < F₂ → 0 < M₂ → 0 ≤ K_A → 0 ≤ K_Ψ → 0 ≤ KΦ → 0 ≤ KW → 0 < T₀ →
      1 ≤ c₀ → 1 ≤ A₀ → R.Coprime c₀ → |σ| = 1 →
      ContDiff ℝ 4 A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K_A * M ^ (-(k : ℤ))) →
      ContDiff ℝ 2 Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
      (∀ j ≤ 2, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
      ContDiff ℝ 4 Φ₂ → (∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ))) →
      ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (M₂ / 2) (2 * M₂), W₂ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ KW * M₂ ^ (-(k : ℤ))) →
      ‖∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
          Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
                ZMod.stdAddChar
                  ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * (t : ZMod R)⁻¹)‖ ≤
        C_tp * K_Ψ * K_A * KΦ * KW * M * r2RSummand T₀ (M * |ξ₁| / (R : ℝ)) F₂ M₂ c₀ A₀ σ R) :
    let h_g : ℕ := g / d_g
    let T₀ : ℝ := Q' / ((L_c * a : ℕ) : ℝ)
    let α_R : ℝ := M * (h_g : ℝ) / ((c : ℝ) * Q')
    ‖∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R‖ ≤
      (C_ΨK * C_A1 * KΦ * KW ^ 2 * (1 + |t_M|) ^ K) *
        (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then
            ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
              ∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
                (10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
                 4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)))
          else 0) +
      (C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * C_A1 * KΦ * KW ^ 2 * (1 + |t_M|) ^ 10 *
        (3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)))) *
        (∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∑ h_f ∈ h_g.divisors, let h_m := h_g / h_f;
            ∑ δ_f ∈ h_m.divisors,
              let F₂ := F / ((h_f * δ_f : ℕ) : ℝ)
              let M₂ := M / (h_m : ℝ)
              M * (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2)) := by
  intro h_g T₀ α_R
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ'_pos : 0 < Q' := by linarith
  have hQlev_ge1 : 1 ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
  have hQ'_le_Q : Q' ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
  have hds_le_Q : (d_s : ℝ) ≤ Q_lev := by rw [hQlev]; nlinarith
  have hX_ge2 : 2 ≤ X := by rw [hX_eq]; exact le_max_left _ _
  have hX_ge1 : 1 ≤ X := by linarith
  have hCcQ_le_X : C_c * Q_lev ≤ X := by rw [hX_eq]; exact le_max_right _ _
  have hQlev_le_X : Q_lev ≤ X := (le_mul_of_one_le_left (by linarith) hCc).trans hCcQ_le_X
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg hdg_dvd) (Nat.pos_of_dvd_of_pos hdg_dvd hg)
  have hT₀_pos : 0 < T₀ := div_pos hQ'_pos (Nat.cast_pos.mpr (Nat.mul_pos hLc_pos ha))
  have hα_pos : 0 < α_R := div_pos (mul_pos hM_pos (Nat.cast_pos.mpr hhg_pos)) (mul_pos (Nat.cast_pos.mpr hc) hQ'_pos)
  have hg_le : (g : ℝ) ≤ 2 * F := by
    have h1 : g ≤ g * a := Nat.le_mul_of_pos_right g ha
    exact (Nat.cast_le.mpr h1).trans hga_le
  have hΦ_b0 : ∀ x, ‖Φ x‖ ≤ KΦ := fun x => by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) x
  have hW_b0 : ∀ x, ‖W x‖ ≤ KW := fun x => by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) x
  have hA1_b0 : ∀ x, ‖A₁ f₁ x‖ ≤ C_A1 * KW := fun x => by
    have h := hA1_bd 0 (by omega) x; rw [iteratedDeriv_zero] at h; simpa using h
  set R₁ := ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊
  have hσ_split :
      ‖∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑' R : ℕ, modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R‖ ≤
        (∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ R ∈ Finset.Icc 1 R₁,
          ‖modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R‖) +
        (∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ‖∑' R : ℕ, if R₁ < R then modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R else 0‖) := by
    rw [← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ hσ => ?_)
    have hσ1 : |σ| = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> norm_num
    have hm0 : modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ 0 = 0 := by
      unfold modeRTerm; exact dite_eq_right (by omega)
    have hms := modeRTerm_summable (F := F) (t_M := t_M) (Φ := Φ) (W := W) (c₀ := c₀)
      hc hg hdg_dvd hLc_pos ha hσ1 hM_pos hQ'_pos (by positivity) hA1_sm hA1_supp hA1_bd
    exact norm_tsum_split_Icc hm0 hms R₁
  refine hσ_split.trans (add_le_add ?_ ?_)
  · obtain ⟨hΨK_sm, hΨK_supp, hΨK_bd⟩ := hΨK t_M 0
    have hΨK_eq : (fun τ : ℝ => if 0 < τ then (prodPsi τ : ℂ) *
        Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ)) else 0) =
        fun τ : ℝ => if 0 < τ then (prodPsi τ : ℂ) *
          Complex.exp ((-(1 : ℂ) - ((0 : ℕ) : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ)) else 0 := by
      funext τ; split_ifs <;> simp
    rw [← hΨK_eq] at hΨK_sm hΨK_supp hΨK_bd
    have hΨK_bd' : ∀ j ≤ K, ∀ τ, ‖iteratedDeriv j (fun τ : ℝ => if 0 < τ then (prodPsi τ : ℂ) *
        Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ)) else 0) τ‖ ≤
        C_ΨK * (1 + |t_M|) ^ K := fun j hj τ => by
      simpa using hΨK_bd j hj τ
    have hstep :
        (∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ R ∈ Finset.Icc 1 R₁,
          ‖modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R‖) ≤
        ∑ σ ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ R ∈ Finset.Icc 1 R₁,
          KΦ * KW * (C_ΨK * (1 + |t_M|) ^ K) * (C_A1 * KW) *
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              if h_g ∣ f₂ * m₂ then
                10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
                  4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ))
              else 0 := by
      refine Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun R hR => ?_
      have hσ1 : |σ| = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
        rcases hσ with rfl | rfl <;> norm_num
      have h_r1 := modeRTerm_range1_le hd_s hc hb_dvd hg hdg_dvd ha hga_le hf1_pos hga_f1 hf1_le hσ1
        hF hM hQ' hQlev hFM hδ hcube hQbig hR hKΦ hKW (by positivity) (by positivity) hCK_pos
        hΦ_b0 hW_b0 hA1_sm.continuous hA1_supp hA1_b0 hΨK_sm hΨK_supp hΨK_bd' hr1_t
      dsimp only [T₀]
      rw [hc₀_eq, hLc_eq]
      exact h_r1
    refine hstep.trans_eq ?_
    simp_rw [← Finset.mul_sum]
    rw [show KΦ * KW * (C_ΨK * (1 + |t_M|) ^ K) * (C_A1 * KW) =
      C_ΨK * C_A1 * KΦ * KW ^ 2 * (1 + |t_M|) ^ K by ring]
    congr 1
    have hswap_R (σ : ℤ) :
        (∑ R ∈ Finset.Icc 1 R₁, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then
            10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
              4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ))
          else 0) =
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then
            ∑ R ∈ Finset.Icc 1 R₁,
              (10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
                4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      by_cases hdvd : h_g ∣ f₂ * m₂ <;> simp [hdvd]
    rw [Finset.sum_congr rfl fun σ _ => hswap_R σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    by_cases hdvd : h_g ∣ f₂ * m₂ <;> simp [hdvd]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hσ1 : |σ| = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> norm_num
    set K2_c : ℝ := C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * KΦ * KW * (C_A1 * KW) * (1 + |t_M|) ^ 10 * M
    have hK2_nn : 0 ≤ K2_c := by
      unfold K2_c
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg hCtp_pos.le hCΨ2_pos.le) (sq_nonneg C_mt)) (Real.exp_pos _).le) hKΦ) hKW)
        (mul_nonneg hCA1_pos.le hKW)) (pow_nonneg (by linarith [abs_nonneg t_M]) _)) hM_pos.le
    have hR2_each (h_f : ℕ) (hhf : h_f ∈ h_g.divisors) (δ_f : ℕ) (hδf : δ_f ∈ (h_g / h_f).divisors) :
        let h_m := h_g / h_f
        let F₂ := F / ((h_f * δ_f : ℕ) : ℝ)
        let M₂ := M / (h_m : ℝ)
        let A₀ := δ_f * (f₁ / (g * a))
        Summable (r2RSummand T₀ α_R F₂ M₂ c₀ A₀ σ) ∧
          (∑' R : ℕ, r2RSummand T₀ α_R F₂ M₂ c₀ A₀ σ R) ≤
            3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) *
              (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) := by
      intro h_m F₂ M₂ A₀
      have hhf_dvd : h_f ∣ h_g := (Nat.mem_divisors.mp hhf).1
      have hhf_pos : 1 ≤ h_f := Nat.pos_of_mem_divisors hhf
      have hhm_pos : 1 ≤ h_m := Nat.div_pos (Nat.le_of_dvd hhg_pos hhf_dvd) hhf_pos
      have hδf_dvd : δ_f ∣ h_m := (Nat.mem_divisors.mp hδf).1
      have hδf_pos : 1 ≤ δ_f := Nat.pos_of_mem_divisors hδf
      have hF₂_pos : 0 < F₂ := div_pos hF_pos (Nat.cast_pos.mpr (Nat.mul_pos hhf_pos hδf_pos))
      have hM₂_pos : 0 < M₂ := div_pos hM_pos (Nat.cast_pos.mpr hhm_pos)
      have hA₀_pos : 1 ≤ A₀ := Nat.mul_pos hδf_pos (Nat.div_pos (Nat.le_of_dvd hf1_pos hga_f1) (Nat.mul_pos hg ha))
      have hhm_le_hg : h_m ≤ h_g := Nat.div_le_self h_g h_f
      have hhg_le_g : h_g ≤ g := Nat.div_le_self g d_g
      have hδf_le_g : δ_f ≤ g := (Nat.le_of_dvd hhm_pos hδf_dvd).trans (hhm_le_hg.trans hhg_le_g)
      have hA₀_X : (A₀ : ℝ) ≤ X := by
        have h1 : A₀ ≤ g * (f₁ / (g * a)) := Nat.mul_le_mul_right _ hδf_le_g
        have h2 : g * (f₁ / (g * a)) ≤ (g * a) * (f₁ / (g * a)) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right g ha)
        have h3 : (g * a) * (f₁ / (g * a)) = f₁ := Nat.mul_div_cancel' hga_f1
        have h4 : (A₀ : ℝ) ≤ (f₁ : ℝ) := by exact_mod_cast (h1.trans (h2.trans_eq h3))
        have h2FQ' : 2 * F ≤ Q' := by linarith only [hF, h4F]
        exact h4.trans (hf1_le.trans (h2FQ'.trans (hQ'_le_Q.trans hQlev_le_X)))
      have hF₂_X : F₂ ≤ X := by
        have h1 : F₂ ≤ F := div_le_self hF_pos.le (Nat.one_le_cast.mpr (Nat.mul_pos hhf_pos hδf_pos))
        have hFQ' : F ≤ Q' := by linarith only [hF, h4F]
        exact h1.trans (hFQ'.trans (hQ'_le_Q.trans hQlev_le_X))
      have hM₂_X : M₂ ≤ X := by
        have h1 : M₂ ≤ M := div_le_self hM_pos.le (Nat.one_le_cast.mpr hhm_pos)
        have h2 : M ≤ Q' := (le_mul_of_one_le_left hM_pos.le hF).trans hFM
        exact h1.trans (h2.trans (hQ'_le_Q.trans hQlev_le_X))
      have hc₀_X : (c₀ : ℝ) ≤ X ^ 2 := by
        have hb_le : (b : ℝ) ≤ (d_s : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hd_s hb_dvd)
        have h1 : (c₀ : ℝ) ≤ (b : ℝ) * (c : ℝ) := by exact_mod_cast hc₀_le
        calc (c₀ : ℝ) ≤ (b : ℝ) * (c : ℝ) := h1
          _ ≤ (d_s : ℝ) * (C_c * Q_lev) := mul_le_mul hb_le hc_le (Nat.cast_nonneg c) (Nat.cast_nonneg d_s)
          _ ≤ X * X := mul_le_mul (hds_le_Q.trans hQlev_le_X) hCcQ_le_X (by positivity) (by linarith only [hX_ge1])
          _ = X ^ 2 := (sq X).symm
      have hT₀_X : T₀⁻¹ ≤ X := by
        have hb_le : (b : ℝ) ≤ (d_s : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hd_s hb_dvd)
        have h1 : T₀⁻¹ = ((L_c * a : ℕ) : ℝ) / Q' := by unfold T₀; rw [inv_div]
        rw [h1]
        have h2 : ((L_c * a : ℕ) : ℝ) ≤ (d_s : ℝ) * (2 * F) := by
          have hLa : L_c * a ≤ b * (g * a) := by
            calc L_c * a ≤ (b * g) * a := Nat.mul_le_mul_right a hLc_le
              _ = b * (g * a) := by ring
          have hLaR : ((L_c * a : ℕ) : ℝ) ≤ (b : ℝ) * ((g * a : ℕ) : ℝ) := by exact_mod_cast hLa
          exact hLaR.trans (mul_le_mul hb_le hga_le (by positivity) (Nat.cast_nonneg d_s))
        have h2FQ' : 2 * F ≤ Q' := by linarith only [hF, h4F]
        calc ((L_c * a : ℕ) : ℝ) / Q' ≤ ((L_c * a : ℕ) : ℝ) := div_le_self (by positivity) hQ'
          _ ≤ (d_s : ℝ) * (2 * F) := h2
          _ ≤ (d_s : ℝ) * Q' := mul_le_mul_of_nonneg_left h2FQ' (Nat.cast_nonneg d_s)
          _ = Q_lev := hQlev.symm
          _ ≤ X := hQlev_le_X
      have hα_X : α_R⁻¹ ≤ X ^ 2 := by
        have h1 : α_R⁻¹ = ((c : ℝ) * Q') / (M * (h_g : ℝ)) := by unfold α_R; rw [inv_div]
        rw [h1]
        have hden : 1 ≤ M * (h_g : ℝ) := one_le_mul_of_one_le_of_one_le hM (Nat.one_le_cast.mpr hhg_pos)
        calc ((c : ℝ) * Q') / (M * (h_g : ℝ)) ≤ (c : ℝ) * Q' := div_le_self (by positivity) hden
          _ ≤ (C_c * Q_lev) * Q_lev := mul_le_mul hc_le hQ'_le_Q hQ'_pos.le (by positivity)
          _ ≤ X * X := mul_le_mul hCcQ_le_X hQlev_le_X (by linarith only [hQlev_ge1]) (by linarith only [hX_ge1])
          _ = X ^ 2 := (sq X).symm
      have hF₂inv_X : F₂⁻¹ ≤ X := by
        have h1 : F₂⁻¹ = ((h_f * δ_f : ℕ) : ℝ) / F := by unfold F₂; rw [inv_div]
        rw [h1]
        have hprod : h_f * δ_f ≤ g := by
          have := Nat.mul_le_mul_left h_f (Nat.le_of_dvd hhm_pos hδf_dvd)
          rw [Nat.mul_div_cancel' hhf_dvd] at this
          exact this.trans hhg_le_g
        have hprodR : ((h_f * δ_f : ℕ) : ℝ) ≤ 2 * F := (Nat.cast_le.mpr hprod).trans hg_le
        have hdiv : ((h_f * δ_f : ℕ) : ℝ) / F ≤ 2 := (div_le_iff₀ hF_pos).mpr hprodR
        exact hdiv.trans hX_ge2
      have hM₂inv_X : M₂⁻¹ ≤ X := by
        have h1 : M₂⁻¹ = (h_m : ℝ) / M := by unfold M₂; rw [inv_div]
        rw [h1]
        have hhmR : (h_m : ℝ) ≤ 2 * F := (Nat.cast_le.mpr (hhm_le_hg.trans hhg_le_g)).trans hg_le
        have h2FQ' : 2 * F ≤ Q' := by linarith only [hF, h4F]
        calc (h_m : ℝ) / M ≤ (h_m : ℝ) := div_le_self (Nat.cast_nonneg h_m) hM
          _ ≤ 2 * F := hhmR
          _ ≤ Q' := h2FQ'
          _ ≤ X := hQ'_le_Q.trans hQlev_le_X
      exact range2_single_f1_R_sum hT₀_pos hα_pos hF₂_pos hM₂_pos hc₀_pos hA₀_pos hσ1
        hX_ge1 hA₀_X hF₂_X hM₂_X hc₀_X hT₀_X hα_X hF₂inv_X hM₂inv_X hη hη12 hC_τ hτ
    have hdom_summ : Summable (fun R : ℕ => K2_c *
        ∑ h_f ∈ h_g.divisors, let h_m := h_g / h_f;
          ∑ δ_f ∈ h_m.divisors,
            r2RSummand T₀ α_R (F / ((h_f * δ_f : ℕ) : ℝ)) (M / (h_m : ℝ)) c₀ (δ_f * (f₁ / (g * a))) σ R) :=
      (summable_sum fun h_f hhf => summable_sum fun δ_f hδf => (hR2_each h_f hhf δ_f hδf).1).mul_left K2_c
    have hpt_R (R : ℕ) :
        ‖if R₁ < R then modeRTerm c F M Q' t_M Φ W A₁ g d_g L_c c₀ a f₁ σ R else 0‖ ≤
          K2_c * ∑ h_f ∈ h_g.divisors, let h_m := h_g / h_f;
            ∑ δ_f ∈ h_m.divisors,
              r2RSummand T₀ α_R (F / ((h_f * δ_f : ℕ) : ℝ)) (M / (h_m : ℝ)) c₀ (δ_f * (f₁ / (g * a))) σ R := by
      split_ifs with hRgt
      · exact modeRTerm_range2_single_R_bound hc hg hdg_dvd hLc_pos hc₀_pos ha hf1_pos hga_f1 hf1_le hσ1
          hF hM hQ' hRgt hKΦ hKW (by positivity) hCΨ2_pos hCmt_pos hCtp_pos
          hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hA1_sm hA1_supp hA1_bd hΨ2 hmt htp
      · rw [norm_zero]
        exact mul_nonneg hK2_nn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          r2RSummand_nonneg hT₀_pos.le hα_pos.le (by positivity) (by positivity))
    have hnorm_s := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_R hdom_summ)
    refine hnorm_s.trans (((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_R hdom_summ).tsum_le_tsum
      hpt_R hdom_summ).trans ?_)
    rw [tsum_mul_left, Summable.tsum_finsetSum fun h_f hhf =>
      summable_sum fun δ_f hδf => (hR2_each h_f hhf δ_f hδf).1]
    have hsum_step :
        K2_c * (∑ h_f ∈ h_g.divisors, ∑' R : ℕ, ∑ δ_f ∈ (h_g / h_f).divisors,
          r2RSummand T₀ α_R (F / ((h_f * δ_f : ℕ) : ℝ)) (M / ((h_g / h_f : ℕ) : ℝ)) c₀ (δ_f * (f₁ / (g * a))) σ R) ≤
        K2_c * ∑ h_f ∈ h_g.divisors, ∑ δ_f ∈ (h_g / h_f).divisors,
          3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) *
            (T₀ * (F / ((h_f * δ_f : ℕ) : ℝ)) * (M / ((h_g / h_f : ℕ) : ℝ)) +
              (F / ((h_f * δ_f : ℕ) : ℝ)) * (M / ((h_g / h_f : ℕ) : ℝ)) +
              (F / ((h_f * δ_f : ℕ) : ℝ)) / α_R +
              (F / ((h_f * δ_f : ℕ) : ℝ)) * (M / ((h_g / h_f : ℕ) : ℝ)) / α_R + 1 / α_R ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h_f hhf => ?_) hK2_nn
      rw [Summable.tsum_finsetSum fun δ_f hδf => (hR2_each h_f hhf δ_f hδf).1]
      exact Finset.sum_le_sum fun δ_f hδf => (hR2_each h_f hhf δ_f hδf).2
    refine hsum_step.trans_eq ?_
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h_f _ => Finset.sum_congr rfl fun δ_f _ => ?_
    unfold K2_c; ring

private theorem innerModeSum_single_c_le {d_s c K : ℕ} {ε : ℤ}
    {F M Q' Q_lev d u ξ t_M KΦ KW C_c X η C_τ δ C_A1 C_K C_ΨK C_Ψ2 C_mt C_tp : ℝ}
    {Φ W : ℝ → ℂ}
    (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (_hK : 2 ≤ K) (hε : |ε| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hQlev : Q_lev = (d_s : ℝ) * Q')
    (hFM : F * M ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hc_le : (c : ℝ) ≤ C_c * Q_lev) (hX_eq : X = max 2 (C_c * Q_lev))
    (hd : 0 < d) (hu_lo : d / 4 * Real.exp (-8) ≤ u) (hu_hi : u ≤ 4 * d * Real.exp 8)
    (hξ : |ξ| ≤ prodXiMax) (hδ : 0 < δ)
    (hcube : ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ)) (hQbig : 65536 ≤ Q_lev ^ δ)
    (hη : 0 < η) (hη12 : 3 * η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η)
    (hKΦ : 0 ≤ KΦ) (hKW : 0 ≤ KW)
    (hCA1_pos : 0 < C_A1) (hCK_pos : 0 < C_K) (hCΨK_pos : 0 < C_ΨK)
    (hCΨ2_pos : 0 < C_Ψ2) (hCmt_pos : 0 < C_mt) (hCtp_pos : 0 < C_tp)
    (hΦ_sm : ContDiff ℝ 4 Φ) (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ)))
    (hW_sm : ContDiff ℝ 4 W) (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hW_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ)))
    (hCA1 : ∀ {W : ℝ → ℂ} {M KW d u s₁ β₁ : ℝ},
      0 < M → 0 ≤ KW → 0 < d → d / 4 * Real.exp (-8) ≤ u → u ≤ 4 * d * Real.exp 8 →
      1 / 2 ≤ s₁ → s₁ ≤ 2 → |β₁| * M ≤ 12 * Real.exp 8 →
      ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
      let A₁ : ℝ → ℂ := fun x =>
        conj (W x) * R15Spec.profile 0 d (u * s₁ * (x / M)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * x : ℝ) : ℂ))
      ContDiff ℝ 4 A₁ ∧ (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ C_A1 * KW * M ^ (-(k : ℤ))))
    (hr1_t : ∀ {A₁ Ψ : ℝ → ℂ} {M K_A K_Ψ T₀ Φ_rec ξ₁ : ℝ} {R : ℕ} [NeZero R]
      {A_num : ℤ} {u_mod : (ZMod R)ˣ},
      0 < M → 0 ≤ K_A → 0 ≤ K_Ψ → 0 < T₀ → A_num ≠ 0 →
      Continuous A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) → (∀ x, ‖A₁ x‖ ≤ K_A) →
      ContDiff ℝ K Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
      (∀ j ≤ K, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
      4 * |Φ_rec| + 8 * M * |ξ₁| ≤ T₀ / (R : ℝ) → 1 ≤ T₀ / (R : ℝ) →
      ‖∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
          Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / ((t : ℝ) / T₀) : ℝ) : ℂ)) *
            ZMod.stdAddChar (((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * (t : ZMod R)⁻¹)‖ ≤
        10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) +
          4 * C_K * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)))
    (hΨK : ∀ (t_M : ℝ) (j : ℕ),
      let Ψ : ℝ → ℂ := fun τ =>
        if 0 < τ then (prodPsi τ : ℂ) *
          Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
        else 0
      ContDiff ℝ K Ψ ∧ (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) ∧
        (∀ m ≤ K, ∀ τ, ‖iteratedDeriv m Ψ τ‖ ≤ C_ΨK * (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j))
    (hΨ2 : ∀ (t_M : ℝ) (j : ℕ),
      let Ψ : ℝ → ℂ := fun τ =>
        if 0 < τ then (prodPsi τ : ℂ) *
          Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
        else 0
      ContDiff ℝ 2 Ψ ∧ (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) ∧
        (∀ m ≤ 2, ∀ τ, ‖iteratedDeriv m Ψ τ‖ ≤ C_Ψ2 * (1 + |t_M|) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * (4 / 3 : ℝ) ^ j))
    (hmt : ∀ {W : ℝ → ℂ} {L K h t_M : ℝ} (j : ℕ),
      0 < L → 0 ≤ K → 0 < h →
      ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (L / 2) (2 * L), W x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ K * L ^ (-(k : ℤ))) →
      let f : ℝ → ℂ := fun x =>
        if 0 < x then
          W (h * x) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (h * x / L) : ℂ)) *
            (((h * x / (2 * L) : ℝ) : ℂ) ^ j)
        else 0
      ContDiff ℝ 4 f ∧ (∀ x ∉ Set.Icc (L / (2 * h)) (2 * L / h), f x = 0) ∧
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k f x‖ ≤ C_mt * K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(k : ℤ))))
    (htp : ∀ {A₁ Ψ Φ₂ W₂ : ℝ → ℂ} {M F₂ M₂ K_A K_Ψ KΦ KW T₀ ξ₁ : ℝ}
      {R c₀ A₀ : ℕ} [NeZero R] {σ : ℤ},
      0 < M → 0 < F₂ → 0 < M₂ → 0 ≤ K_A → 0 ≤ K_Ψ → 0 ≤ KΦ → 0 ≤ KW → 0 < T₀ →
      1 ≤ c₀ → 1 ≤ A₀ → R.Coprime c₀ → |σ| = 1 →
      ContDiff ℝ 4 A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K_A * M ^ (-(k : ℤ))) →
      ContDiff ℝ 2 Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
      (∀ j ≤ 2, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
      ContDiff ℝ 4 Φ₂ → (∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ))) →
      ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (M₂ / 2) (2 * M₂), W₂ x = 0) →
      (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ KW * M₂ ^ (-(k : ℤ))) →
      ‖∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
          Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
            ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
              Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
                ZMod.stdAddChar
                  (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * (t : ZMod R)⁻¹)‖ ≤
        C_tp * K_Ψ * K_A * KΦ * KW * M * r2RSummand T₀ (M * |ξ₁| / (R : ℝ)) F₂ M₂ c₀ A₀ σ R) :
    let B1_coeff : ℝ := (d_s.divisors.card : ℝ) * C_ΨK * C_A1 * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ K
    let B2_coeff : ℝ := (d_s.divisors.card : ℝ) * C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * C_A1 *
      KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ 10 *
      (3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)))
    ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖ ≤
      B1_coeff * r1CSum d_s c K F M Q' Q_lev C_K δ + B2_coeff * r2CSum d_s c F M Q' := by
  intro B1_coeff B2_coeff
  have hQ'_pos : 0 < Q' := by linarith
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hQlev_ge1 : 1 ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
  have hds_le_Q : (d_s : ℝ) ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
  have hQ'_le_Q : Q' ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
  have hX_ge2 : 2 ≤ X := by rw [hX_eq]; exact le_max_left _ _
  have hX_ge1 : 1 ≤ X := by linarith
  have hCcQ_le_X : C_c * Q_lev ≤ X := by rw [hX_eq]; exact le_max_right _ _
  have hQlev_le_X : Q_lev ≤ X := (le_mul_of_one_le_left (by linarith) hCc).trans hCcQ_le_X
  have hΦ_b0 : ∀ x, ‖Φ x‖ ≤ KΦ := fun x => by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) x
  have hW_b0 : ∀ x, ‖W x‖ ≤ KW := fun x => by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) x
  have hQlev_nn : 0 ≤ Q_lev := by linarith
  rw [innerModeSum_reindex hd_s hc hε hF hM hQ' h4F hFM hd hu_lo hu_hi hξ hΦ_supp hW_sm hW_supp hKW hW_bd]
  let A₁ (f₁ : ℕ) : ℝ → ℂ := fun x =>
    conj (W x) * R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * (x / M)) *
      Complex.exp (2 * ↑Real.pi * Complex.I *
        ((((ε : ℝ) * ((f₁ : ℝ) / F) * (F / ((c : ℝ) * Q')) * ξ) * x : ℝ) : ℂ))
  unfold r1CSum r2CSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  have hb_dvd : b ∣ d_s := (Nat.mem_divisors.mp hb).1
  have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg_mem => ?_)
  have hg : 1 ≤ g := (Finset.mem_Icc.mp hg_mem).1
  have hg_le : (g : ℝ) ≤ 2 * F := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hg_mem).2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_g hdg => ?_)
  have hdg_dvd : d_g ∣ g := (Nat.mem_divisors.mp hdg).1
  have hdg_pos : 1 ≤ d_g := Nat.pos_of_mem_divisors hdg
  set h_g := g / d_g
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg hdg_dvd) hdg_pos
  set L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
  set c₀ := (c * L_c) / g
  have hspec := lcm_div_gcd_spec hb_pos hg hc (dvd_refl g) hdg_dvd
  have hLc_pos : 1 ≤ L_c := hspec.1
  have hc₀_pos : 1 ≤ c₀ := hspec.2.1
  have hLc_le : L_c ≤ b * g := hspec.2.2.2.2.1
  have hc₀_le : c₀ ≤ b * c := hspec.2.2.2.2.2.1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha_mem => ?_)
  have ha : 1 ≤ a := (Finset.mem_Icc.mp ha_mem).1
  have hga_le : ((g * a : ℕ) : ℝ) ≤ 2 * F := by
    have h1 : (a : ℝ) ≤ 2 * F / (g : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp ha_mem).2
    have h2 := (le_div_iff₀ (Nat.cast_pos.mpr hg)).mp h1
    rw [Nat.cast_mul]; linarith
  set T₀ := Q' / ((L_c * a : ℕ) : ℝ)
  set α_R := M * (h_g : ℝ) / ((c : ℝ) * Q')
  have hT₀_pos : 0 < T₀ := div_pos hQ'_pos (Nat.cast_pos.mpr (Nat.mul_pos hLc_pos ha))
  have hα_pos : 0 < α_R := by unfold α_R; positivity
  set S_f1 := (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)
  have hR2_f1_eq :
      (∑ h_f ∈ h_g.divisors, let h_m := h_g / h_f;
        ∑ δ_f ∈ h_m.divisors,
          let F₂ := F / ((h_f * δ_f : ℕ) : ℝ)
          let M₂ := M / (h_m : ℝ)
          ∑ _f₁'' ∈ Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊,
            ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
              ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
                (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2)) =
      ∑ _f₁ ∈ S_f1, ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
        ∑ h_f ∈ h_g.divisors, let h_m := h_g / h_f;
          ∑ δ_f ∈ h_m.divisors,
            let F₂ := F / ((h_f * δ_f : ℕ) : ℝ)
            let M₂ := M / (h_m : ℝ)
            ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
              (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) := by
    have hcard_eq : S_f1.card = (Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊).card := by
      refine Finset.card_bij (fun f₁ _ => f₁ / (g * a)) ?_ ?_ ?_
      · intro f₁ hf₁
        have hm := Finset.mem_filter.mp hf₁
        have hi := Finset.mem_Icc.mp hm.1
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi.1 hm.2) (Nat.mul_pos hg ha), Nat.le_floor ?_⟩
        have h1 : (f₁ : ℝ) ≤ 2 * F := (Nat.le_floor_iff (by positivity)).mp hi.2
        have h2 : ((f₁ / (g * a) : ℕ) : ℝ) * ((g * a : ℕ) : ℝ) = (f₁ : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hm.2)
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hg ha)), h2]; exact h1
      · intro f₁ hf₁ f₂ hf₂ heq
        have d1 := (Finset.mem_filter.mp hf₁).2
        have d2 := (Finset.mem_filter.mp hf₂).2
        rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, heq]
      · intro f₁'' hf₁''
        have hi := Finset.mem_Icc.mp hf₁''
        have hmem : (g * a) * f₁'' ∈ S_f1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hg ha) hi.1, Nat.le_floor ?_⟩,
            dvd_mul_right _ _⟩
          have h1 : (f₁'' : ℝ) ≤ 2 * F / ((g * a : ℕ) : ℝ) := (Nat.le_floor_iff (by positivity)).mp hi.2
          have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (g * a))
          have h3 : ((g * a : ℕ) : ℝ) * (2 * F / ((g * a : ℕ) : ℝ)) = 2 * F := by
            field_simp [(Nat.cast_pos.mpr (Nat.mul_pos hg ha)).ne']
          rw [Nat.cast_mul]; linarith
        exact ⟨(g * a) * f₁'', hmem, Nat.mul_div_cancel_left f₁'' (Nat.mul_pos hg ha)⟩
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard_eq]
  rw [hR2_f1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f₁ hf₁ => ?_)
  have hf1m := Finset.mem_filter.mp hf₁
  have hf1_pos : 1 ≤ f₁ := (Finset.mem_Icc.mp hf1m.1).1
  have hf1_le : (f₁ : ℝ) ≤ 2 * F := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf1m.1).2
  have hga_f1 : g * a ∣ f₁ := hf1m.2
  have hB1_nn : 0 ≤ B1_coeff := by
    unfold B1_coeff
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      hCΨK_pos.le) hCA1_pos.le) (sq_nonneg KΦ)) (sq_nonneg KW)) (pow_nonneg (by linarith [abs_nonneg t_M]) _)
  have hB2_nn : 0 ≤ B2_coeff := by
    have hlog_nn : 0 ≤ 3 + 2 * Real.log (2 * X) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)]
    have hX21_nn : 0 ≤ (2000 * X ^ 21) ^ η := Real.rpow_nonneg (by positivity) _
    unfold B2_coeff
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hCtp_pos.le) hCΨ2_pos.le) (sq_nonneg C_mt)) (Real.exp_pos _).le)
      hCA1_pos.le) (sq_nonneg KΦ)) (sq_nonneg KW)) (pow_nonneg (by linarith [abs_nonneg t_M]) _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC_τ.le _)) hX21_nn) hlog_nn)
  have hR1f_nn : 0 ≤ ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      if h_g ∣ f₂ * m₂ then
        ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
            ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) *
              (10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
               4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)))
      else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by positivity) (add_nonneg (by positivity)
            (mul_nonneg (by positivity) (zpow_nonneg (Real.rpow_nonneg hQlev_nn _) _)))
      · exact le_rfl
  by_cases hcop0 : (f₁ / g).Coprime c₀
  · rw [ite_eq_left hcop0]
    by_cases hf1_supp : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F)
    · obtain ⟨hA1_sm, hA1_supp, hA1_bd⟩ := A1_props_of_supp hc hε hF hM hQ' hFM hd hu_lo hu_hi hξ hKW
        hW_sm hW_supp hW_bd hCA1 hf1_supp
      have hpref_bd :
          ‖(totientRatioCoeff d_s b : ℂ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ : ℂ) *
            conj (Φ (f₁ : ℝ)) * ((ArithmeticFunction.moebius d_g : ℤ) : ℂ) * (h_g : ℂ) *
            ((ArithmeticFunction.moebius a : ℤ) : ℂ)‖ ≤
            (d_s.divisors.card : ℝ) * KΦ * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) := by
        simp_rw [norm_mul]
        rw [Complex.norm_real, Real.norm_eq_abs, norm_inv, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_natCast, Real.norm_natCast, Real.norm_of_nonneg hQ'_pos.le,
          starRingEnd_apply, norm_star, Complex.norm_natCast]
        have h1 := abs_totientRatioCoeff_le (d_s := d_s) hb_pos
        have h2 := hΦ_b0 (f₁ : ℝ)
        have h3 := norm_moebius_C_le_one d_g
        have h4 := norm_moebius_C_le_one a
        have hinv_nn : 0 ≤ ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ :=
          inv_nonneg.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d_s)) hQ'_pos.le)
        have h1_nn : 0 ≤ (d_s : ℝ) / (b : ℝ) * (d_s.divisors.card : ℝ) :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg d_s) (Nat.cast_nonneg b)) (Nat.cast_nonneg _)
        have hstep1 : |totientRatioCoeff d_s b| * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ ≤
            ((d_s : ℝ) / (b : ℝ) * (d_s.divisors.card : ℝ)) * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ :=
          mul_le_mul_of_nonneg_right h1 hinv_nn
        have hstep2 : |totientRatioCoeff d_s b| * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ‖Φ (f₁ : ℝ)‖ ≤
            ((d_s : ℝ) / (b : ℝ) * (d_s.divisors.card : ℝ)) * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * KΦ :=
          mul_le_mul hstep1 h2 (norm_nonneg _) (mul_nonneg h1_nn hinv_nn)
        have hstep3 : |totientRatioCoeff d_s b| * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ‖Φ (f₁ : ℝ)‖ *
            ‖((ArithmeticFunction.moebius d_g : ℤ) : ℂ)‖ ≤
            ((d_s : ℝ) / (b : ℝ) * (d_s.divisors.card : ℝ)) * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * KΦ * 1 :=
          mul_le_mul hstep2 h3 (norm_nonneg _) (mul_nonneg (mul_nonneg h1_nn hinv_nn) hKΦ)
        have hstep4 : |totientRatioCoeff d_s b| * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ‖Φ (f₁ : ℝ)‖ *
            ‖((ArithmeticFunction.moebius d_g : ℤ) : ℂ)‖ * (h_g : ℝ) ≤
            ((d_s : ℝ) / (b : ℝ) * (d_s.divisors.card : ℝ)) * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * KΦ * 1 * (h_g : ℝ) :=
          mul_le_mul_of_nonneg_right hstep3 (Nat.cast_nonneg h_g)
        have hstep5 := mul_le_mul hstep4 h4 (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1_nn hinv_nn) hKΦ) zero_le_one) (Nat.cast_nonneg h_g))
        refine hstep5.trans_eq ?_
        have hds_ne : (d_s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_s).ne'
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
        calc (d_s : ℝ) * (b : ℝ)⁻¹ * (d_s.divisors.card : ℝ) * ((c : ℝ)⁻¹ * (d_s : ℝ)⁻¹ * Q'⁻¹) * KΦ * 1 * (h_g : ℝ) * 1
            = (d_s.divisors.card : ℝ) * KΦ * ((h_g : ℝ) * ((b : ℝ)⁻¹ * (c : ℝ)⁻¹ * Q'⁻¹)) * ((d_s : ℝ) * (d_s : ℝ)⁻¹) := by ring
          _ = (d_s.divisors.card : ℝ) * KΦ * ((h_g : ℝ) * ((b : ℝ)⁻¹ * (c : ℝ)⁻¹ * Q'⁻¹)) := by rw [mul_inv_cancel₀ hds_ne, mul_one]
      rw [norm_mul]
      have hσ_bd := modeRTerm_f1_bound (A₁ := A₁) (t_M := t_M) hd_s hc hb_dvd hg hdg_dvd rfl rfl hLc_pos hLc_le hc₀_pos hc₀_le ha hga_le
        hf1_pos hga_f1 hf1_le hF hM hQ' hQlev hFM h4F hCc hc_le hX_eq hδ hcube hQbig hη hη12 hC_τ hτ
        hKΦ hKW hCA1_pos hCK_pos hCΨK_pos hCΨ2_pos hCmt_pos hCtp_pos
        hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hA1_sm hA1_supp hA1_bd hr1_t hΨK hΨ2 hmt htp
      have hpref_nn : 0 ≤ (d_s.divisors.card : ℝ) * KΦ * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKΦ)
          (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hQ'_pos.le))
      refine (mul_le_mul hpref_bd hσ_bd (norm_nonneg _) hpref_nn).trans_eq ?_
      rw [mul_add]
      congr 1
      · have hfac1 : (d_s.divisors.card : ℝ) * KΦ * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) *
            (C_ΨK * C_A1 * KΦ * KW ^ 2 * (1 + |t_M|) ^ K) =
            B1_coeff * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) := by unfold B1_coeff; ring
        rw [← mul_assoc, hfac1, mul_assoc]
        congr 1
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
        by_cases hdvd : h_g ∣ f₂ * m₂
        · rw [ite_eq_left hdvd, ite_eq_left hdvd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero]
      · have hfac2 : (d_s.divisors.card : ℝ) * KΦ * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) *
            (C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * C_A1 * KΦ * KW ^ 2 * (1 + |t_M|) ^ 10 *
              (3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)))) =
            B2_coeff * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) := by unfold B2_coeff; ring
        rw [← mul_assoc, hfac2, mul_assoc]
        congr 1
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · have h0 : Φ (f₁ : ℝ) = 0 := hΦ_supp _ hf1_supp
      simp only [h0, map_zero, mul_zero, zero_mul, norm_zero]
      exact add_nonneg (mul_nonneg hB1_nn hR1f_nn)
        (mul_nonneg hB2_nn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  · rw [ite_eq_right hcop0, norm_zero]
    exact add_nonneg (mul_nonneg hB1_nn hR1f_nn)
      (mul_nonneg hB2_nn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))

private theorem r1CSum_outer_bound {d_s C₀ K : ℕ} {F M Q' Q_lev C_c C_K δ η C_τ : ℝ}
    (hd_s : 1 ≤ d_s) (hK : 2 ≤ K) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q')
    (hQlev : Q_lev = (d_s : ℝ) * Q') (hFM : F * M ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hCK : 0 < C_K) (hC₀ : (C₀ : ℝ) ≤ C_c * Q_lev)
    (hδ : 0 < δ) (hKδ : 14 ≤ (K : ℝ) * (δ / 2)) (hQbig : 65536 ≤ Q_lev ^ δ)
    (hη : 0 < η) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    (∑ c ∈ Finset.Icc 1 C₀, r1CSum d_s c K F M Q' Q_lev C_K δ) ≤
      (2560 * C_τ ^ 5 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) *
        (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) +
        2000000 * C_K * C_c) * (Q' * F * M) := by
  unfold r1CSum
  exact range1_outer_sum_bound hd_s hK hF hM hQ' hQlev hFM h4F hCc hCK hC₀ hδ hKδ hQbig hη hC_τ hτ

private theorem r2CSum_outer_bound {d_s C₀ : ℕ} {F M Q' Y₁ Q_lev C_c η C_τ : ℝ}
    (hd_s : 1 ≤ d_s) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hY₁ : 1 ≤ Y₁)
    (hQlev : Q_lev = (d_s : ℝ) * Q') (hFM : F * M ≤ Q') (hFY₁ : F * Y₁ ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hC₀ : (C₀ : ℝ) ≤ C_c * F * M * Y₁ / Q')
    (hη : 0 < η) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    (∑ c ∈ Finset.Icc 1 C₀, r2CSum d_s c F M Q') ≤
      32 * C_c ^ 2 * C_τ ^ 4 * (2 * Q_lev) ^ (4 * η) *
        (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
  unfold r2CSum
  exact range2_outer_sum_bound hd_s hF hM hQ' hY₁ hQlev hFM hFY₁ h4F hCc hC₀ hη hC_τ hτ

private theorem r1CSum_nonneg (d_s c K : ℕ) {F M Q' Q_lev C_K δ : ℝ}
    (_hF : 0 ≤ F) (hM : 0 ≤ M) (hQ' : 0 ≤ Q') (hQlev : 0 ≤ Q_lev) (hCK : 0 ≤ C_K) :
    0 ≤ r1CSum d_s c K F M Q' Q_lev C_K δ := by
  unfold r1CSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (by positivity) (add_nonneg (by positivity)
              (mul_nonneg (by positivity) (zpow_nonneg (Real.rpow_nonneg hQlev _) _)))
        · exact le_rfl

private theorem r2CSum_nonneg (d_s c : ℕ) {F M Q' : ℝ}
    (_hF : 0 ≤ F) (hM : 0 ≤ M) (hQ' : 0 ≤ Q') :
    0 ≤ r2CSum d_s c F M Q' := by
  unfold r2CSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

set_option maxHeartbeats 600000 in
theorem sum_c_innerModeSum_bound (K : ℕ) (hK : 2 ≤ K) {C_c η C_τ δ : ℝ}
    (hCc : 1 ≤ C_c) (hδ : 0 < δ) (hKδ : 14 ≤ (K : ℝ) * (δ / 2))
    (hη : 0 < η) (hη12 : 3 * η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    ∃ C_in : ℝ, 0 < C_in ∧
      ∀ {d_s C₀ : ℕ} {ε : ℤ} {F M Q' Y₁ Q_lev d u ξ t_M KΦ KW : ℝ} {Φ W : ℝ → ℂ},
        1 ≤ d_s → |ε| = 1 →
        1 ≤ F → 1 ≤ M → 1 ≤ Q' → 1 ≤ Y₁ →
        Q_lev = (d_s : ℝ) * Q' → F * M ≤ Q' → F * Y₁ ≤ Q' → 4 * F ≤ Q' →
        (C₀ : ℝ) ≤ C_c * F * M * Y₁ / Q' →
        0 < d → d / 4 * Real.exp (-8) ≤ u → u ≤ 4 * d * Real.exp 8 → |ξ| ≤ prodXiMax →
        ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        65536 ≤ Q_lev ^ δ →
        0 ≤ KΦ → 0 ≤ KW →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        (∑ c ∈ Finset.Icc 1 C₀, ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) ≤
          C_in * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
            C_τ ^ 8 * (2000 * (max 2 (C_c * Q_lev)) ^ 21) ^ η *
            (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) * (d_s : ℝ) ^ η *
            (3 + 2 * Real.log (2 * max 2 (C_c * Q_lev))) ^ 4 * (Q' * F * M) := by
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := deriv_A1_c4_bound
  obtain ⟨C_K, hCK_pos, hr1_t⟩ := range1_t_sum_bound K hK
  obtain ⟨C_ΨK, hCΨK_pos, hΨK⟩ := deriv_Psi_mellin_taylor_cK K
  obtain ⟨C_Ψ2, hCΨ2_pos, hΨ2⟩ := deriv_Psi_mellin_taylor_cK 2
  obtain ⟨C_mt, hCmt_pos, hmt⟩ := deriv_mellin_taylor_c4
  obtain ⟨C_tp, hCtp_pos, htp⟩ := range2_t_poisson_r2
  let c1 : ℝ := C_ΨK * C_A1 * (2560 + 2000000 * C_K * C_c)
  let c2 : ℝ := C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * C_A1 * 3000000000000 * 32 * C_c ^ 2
  let C_in : ℝ := c1 + c2
  have hCin_pos : 0 < C_in := add_pos (by unfold c1; positivity) (by unfold c2; positivity)
  refine ⟨C_in, hCin_pos, fun {d_s C₀ ε F M Q' Y₁ Q_lev d u ξ t_M KΦ KW Φ W}
      hd_s hε hF hM hQ' hY₁ hQlev hFM hFY₁ h4F hC₀
      hd hu_lo hu_hi hξ hcube hQbig hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd => ?_⟩
  have hQ'_pos : 0 < Q' := by linarith only [hQ']
  have hQlev_ge1 : 1 ≤ Q_lev := by
    rw [hQlev]; exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd_s) hQ'
  have hC₀_Q : (C₀ : ℝ) ≤ C_c * Q_lev := by
    have h1 : F * M * Y₁ / Q' ≤ Y₁ := by
      rw [div_le_iff₀ hQ'_pos]
      exact (mul_le_mul_of_nonneg_right hFM (by linarith only [hY₁])).trans_eq (mul_comm _ _)
    have h2 : Y₁ ≤ Q_lev := by
      have hYQ' : Y₁ ≤ Q' := (le_mul_of_one_le_left (by linarith only [hY₁]) hF).trans hFY₁
      rw [hQlev]; exact hYQ'.trans (le_mul_of_one_le_left hQ'_pos.le (Nat.one_le_cast.mpr hd_s))
    calc (C₀ : ℝ) ≤ C_c * F * M * Y₁ / Q' := hC₀
      _ = C_c * (F * M * Y₁ / Q') := by ring
      _ ≤ C_c * Q_lev := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith only [hCc])
  set X : ℝ := max 2 (C_c * Q_lev)
  have hX_ge2 : 2 ≤ X := le_max_left _ _
  have hX_ge1 : 1 ≤ X := by linarith only [hX_ge2]
  have hCcQ_le_X : C_c * Q_lev ≤ X := le_max_right _ _
  have hQlev_le_X : Q_lev ≤ X := (le_mul_of_one_le_left (by linarith only [hQlev_ge1]) hCc).trans hCcQ_le_X
  have hC_τ_ge1 : 1 ≤ C_τ := by have h1 := hτ 1 le_rfl; simp at h1; exact h1
  have hd_s_div : (d_s.divisors.card : ℝ) ≤ C_τ * (d_s : ℝ) ^ η := hτ d_s hd_s
  have hpow_t_K : (1 + |t_M|) ^ K ≤ (1 + |t_M|) ^ (max K 10) :=
    pow_le_pow_right₀ (by linarith only [abs_nonneg t_M]) (le_max_left K 10)
  have hpow_t_10 : (1 + |t_M|) ^ 10 ≤ (1 + |t_M|) ^ (max K 10) :=
    pow_le_pow_right₀ (by linarith only [abs_nonneg t_M]) (le_max_right K 10)
  set L_lin : ℝ := 3 + 2 * Real.log (2 * X)
  set E1 : ℝ := (2000 * X ^ 21) ^ η
  set E2 : ℝ := (8 * Q_lev ^ 3) ^ η
  set E3 : ℝ := (2 * Q_lev) ^ (4 * η)
  set R1_sum : ℝ := ∑ c ∈ Finset.Icc 1 C₀, r1CSum d_s c K F M Q' Q_lev C_K δ
  set R2_sum : ℝ := ∑ c ∈ Finset.Icc 1 C₀, r2CSum d_s c F M Q'
  set B1_coeff : ℝ := (d_s.divisors.card : ℝ) * C_ΨK * C_A1 * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ K
  set B2_coeff : ℝ := (d_s.divisors.card : ℝ) * C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * C_A1 *
    KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ 10 * (3000000000000 * C_τ ^ 3 * E1 * L_lin)
  have hsum_c_split :
      (∑ c ∈ Finset.Icc 1 C₀, ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) ≤
        B1_coeff * R1_sum + B2_coeff * R2_sum := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc_mem => ?_
    have hc : 1 ≤ c := (Finset.mem_Icc.mp hc_mem).1
    have hc_le : (c : ℝ) ≤ C_c * Q_lev := (Nat.cast_le.mpr (Finset.mem_Icc.mp hc_mem).2).trans hC₀_Q
    exact innerModeSum_single_c_le hd_s hc hK hε hF hM hQ' hQlev hFM h4F hCc hc_le rfl
      hd hu_lo hu_hi hξ hδ hcube hQbig hη hη12 hC_τ hτ hKΦ hKW
      hCA1_pos hCK_pos hCΨK_pos hCΨ2_pos hCmt_pos hCtp_pos
      hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hCA1 hr1_t hΨK hΨ2 hmt htp
  have hR1_bd : R1_sum ≤ (2560 * C_τ ^ 5 * E2 * E3 *
      (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) +
      2000000 * C_K * C_c) * (Q' * F * M) :=
    r1CSum_outer_bound hd_s hK hF hM hQ' hQlev hFM h4F hCc hCK_pos hC₀_Q hδ hKδ hQbig hη hC_τ hτ
  have hR2_bd : R2_sum ≤ 32 * C_c ^ 2 * C_τ ^ 4 * E3 *
      (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) :=
    r2CSum_outer_bound hd_s hF hM hQ' hY₁ hQlev hFM hFY₁ h4F hCc hC₀ hη hC_τ hτ
  have hL_nn : 1 ≤ L_lin := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith only [hX_ge2])]
  have hL1 : 1 + Real.log (max 1 (32 * Q_lev)) ≤ L_lin := by
    have h1 : max 1 (32 * Q_lev) ≤ 16 * (2 * X) := max_le (by linarith only [hX_ge2]) (by linarith only [hQlev_le_X])
    have h2 : Real.log (max 1 (32 * Q_lev)) ≤ Real.log 16 + Real.log (2 * X) := by
      rw [← Real.log_mul (by norm_num) (by linarith only [hX_ge2])]
      exact Real.log_le_log (by positivity) h1
    have hlog2X_ge1 : 1 ≤ Real.log (2 * X) := by
      have he4 : Real.exp 1 ≤ 2 * X := by linarith only [Real.exp_one_lt_d9, hX_ge2]
      linarith only [Real.log_le_log (Real.exp_pos 1) he4, Real.log_exp 1]
    have he3 : (16 : ℝ) ≤ Real.exp 3 := by
      have h3 : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
      have hp3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h3 (by norm_num) (by omega)
      rw [← Real.exp_nat_mul] at hp3; norm_num at hp3; linarith only [hp3]
    have hlog16_le3 : Real.log 16 ≤ 3 := by linarith only [Real.log_le_log (by norm_num) he3, Real.log_exp 3]
    unfold L_lin; linarith only [h2, hlog2X_ge1, hlog16_le3]
  have hL2 : 1 + Real.log (max 1 (C₀ : ℝ)) ≤ L_lin := by
    have h1 : max 1 (C₀ : ℝ) ≤ 2 * X := max_le (by linarith only [hX_ge2]) (hC₀_Q.trans (by linarith only [hCcQ_le_X, hX_ge2]))
    unfold L_lin; linarith only [Real.log_le_log (by positivity) h1, Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith only [hX_ge2])]
  have hL3 : 1 + Real.log (max 1 (2 * Q_lev)) ≤ L_lin := by
    have h1 : max 1 (2 * Q_lev) ≤ 2 * X := max_le (by linarith only [hX_ge2]) (by linarith only [hQlev_le_X])
    unfold L_lin; linarith only [Real.log_le_log (by positivity) h1, Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith only [hX_ge2])]
  have hge1_E1 : 1 ≤ E1 := Real.one_le_rpow (le_trans (by norm_num : (1 : ℝ) ≤ 2000)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hX_ge1))) hη.le
  have hge1_E2 : 1 ≤ E2 := Real.one_le_rpow (le_trans (by norm_num : (1 : ℝ) ≤ 8)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hQlev_ge1))) hη.le
  have hge1_E3 : 1 ≤ E3 := Real.one_le_rpow (by linarith only [hQlev_ge1]) (by positivity)
  have hge1_Cτ : 1 ≤ C_τ ^ 7 := one_le_pow₀ hC_τ_ge1
  have hge1_Cτ5 : C_τ ^ 5 ≤ C_τ ^ 7 := pow_le_pow_right₀ hC_τ_ge1 (by omega)
  set F_com : ℝ := C_τ ^ 8 * E1 * E2 * E3 * (d_s : ℝ) ^ η * L_lin ^ 4
  set P_rest : ℝ := KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) * F_com * (Q' * F * M)
  have hL4_ge1 : 1 ≤ L_lin ^ 4 := one_le_pow₀ hL_nn
  have hlog_nn1 : 0 ≤ 1 + Real.log (max 1 (32 * Q_lev)) := by linarith only [Real.log_nonneg (le_max_left (1 : ℝ) (32 * Q_lev))]
  have hlog_nn2 : 0 ≤ 1 + Real.log (max 1 (C₀ : ℝ)) := by linarith only [Real.log_nonneg (le_max_left (1 : ℝ) (C₀ : ℝ))]
  have hPart1 : B1_coeff * R1_sum ≤ c1 * P_rest := by
    have hR1_simp :
        (2560 * C_τ ^ 5 * E2 * E3 *
          (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) +
          2000000 * C_K * C_c) ≤
        (2560 + 2000000 * C_K * C_c) * (C_τ ^ 7 * E1 * E2 * E3 * L_lin ^ 4) := by
      have hLsq : (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) ≤ L_lin ^ 4 := by
        calc (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ)))
            ≤ L_lin * L_lin := mul_le_mul hL1 hL2 hlog_nn2 (by linarith only [hL_nn])
          _ = L_lin ^ 2 := (sq _).symm
          _ ≤ L_lin ^ 4 := pow_le_pow_right₀ hL_nn (by omega)
      have h1 : 2560 * C_τ ^ 5 * E2 * E3 *
          (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) ≤
          2560 * (C_τ ^ 7 * E1 * E2 * E3 * L_lin ^ 4) := by
        have hLprod_nn : 0 ≤ (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) :=
          mul_nonneg hlog_nn1 hlog_nn2
        calc 2560 * C_τ ^ 5 * E2 * E3 *
              (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ)))
            = 2560 * (C_τ ^ 5 * 1 * E2 * E3 *
                ((1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))))) := by ring
          _ ≤ 2560 * (C_τ ^ 7 * E1 * E2 * E3 * L_lin ^ 4) := by gcongr
      have h2 : 2000000 * C_K * C_c ≤ (2000000 * C_K * C_c) * (C_τ ^ 7 * E1 * E2 * E3 * L_lin ^ 4) := by
        have hbig1 : 1 ≤ C_τ ^ 7 * E1 * E2 * E3 * L_lin ^ 4 :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hge1_Cτ hge1_E1) hge1_E2) hge1_E3) hL4_ge1
        exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hbig1 (by positivity))
      exact (add_le_add h1 h2).trans_eq (add_mul _ _ _).symm
    have hB1_le : B1_coeff ≤ (C_τ * (d_s : ℝ) ^ η) * C_ΨK * C_A1 * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) := by
      unfold B1_coeff; gcongr
    have hR1_nn : 0 ≤ R1_sum :=
      Finset.sum_nonneg fun c _ => r1CSum_nonneg d_s c K (by linarith only [hF]) (by linarith only [hM]) hQ'_pos.le (by linarith only [hQlev_ge1]) hCK_pos.le
    have hR1' : R1_sum ≤ (2560 + 2000000 * C_K * C_c) * (C_τ ^ 7 * E1 * E2 * E3 * L_lin ^ 4) * (Q' * F * M) :=
      hR1_bd.trans (mul_le_mul_of_nonneg_right hR1_simp (by positivity))
    calc B1_coeff * R1_sum
        ≤ ((C_τ * (d_s : ℝ) ^ η) * C_ΨK * C_A1 * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10)) *
            ((2560 + 2000000 * C_K * C_c) * (C_τ ^ 7 * E1 * E2 * E3 * L_lin ^ 4) * (Q' * F * M)) :=
          mul_le_mul hB1_le hR1' hR1_nn (by positivity)
      _ = c1 * P_rest := by unfold c1 P_rest F_com; ring
  have hPart2 : B2_coeff * R2_sum ≤ c2 * P_rest := by
    have hlog_nn3 : 0 ≤ 1 + Real.log (max 1 (2 * Q_lev)) := by linarith only [Real.log_nonneg (le_max_left (1 : ℝ) (2 * Q_lev))]
    have hR2' : R2_sum ≤ 32 * C_c ^ 2 * C_τ ^ 4 * E3 * L_lin ^ 3 * (Q' * F * M) := by
      refine hR2_bd.trans ?_
      have h1 : (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 ≤ L_lin ^ 2 := pow_le_pow_left₀ hlog_nn3 hL3 2
      calc 32 * C_c ^ 2 * C_τ ^ 4 * E3 *
            (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M)
          ≤ 32 * C_c ^ 2 * C_τ ^ 4 * E3 * L_lin ^ 2 * L_lin * (Q' * F * M) := by gcongr
        _ = _ := by ring
    have hB2_le : B2_coeff ≤ (C_τ * (d_s : ℝ) ^ η) * C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * C_A1 *
        KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) * (3000000000000 * C_τ ^ 3 * E1 * L_lin) := by
      unfold B2_coeff; gcongr
    have hR2_nn : 0 ≤ R2_sum :=
      Finset.sum_nonneg fun c _ => r2CSum_nonneg d_s c (by linarith only [hF]) (by linarith only [hM]) hQ'_pos.le
    calc B2_coeff * R2_sum
        ≤ ((C_τ * (d_s : ℝ) ^ η) * C_tp * C_Ψ2 * C_mt ^ 2 * Real.exp (8192 / 3) * C_A1 *
            KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) * (3000000000000 * C_τ ^ 3 * E1 * L_lin)) *
          (32 * C_c ^ 2 * C_τ ^ 4 * E3 * L_lin ^ 3 * (Q' * F * M)) :=
          mul_le_mul hB2_le hR2' hR2_nn (by positivity)
      _ = c2 * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
          (C_τ ^ 8 * E1 * 1 * E3 * (d_s : ℝ) ^ η * L_lin ^ 4) * (Q' * F * M) := by unfold c2; ring
      _ ≤ c2 * P_rest := by
          unfold P_rest F_com
          have h1 : C_τ ^ 8 * E1 * 1 * E3 * (d_s : ℝ) ^ η * L_lin ^ 4 ≤
              C_τ ^ 8 * E1 * E2 * E3 * (d_s : ℝ) ^ η * L_lin ^ 4 := by gcongr
          have hc2_nn : 0 ≤ c2 := by unfold c2; positivity
          calc c2 * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
                (C_τ ^ 8 * E1 * 1 * E3 * (d_s : ℝ) ^ η * L_lin ^ 4) * (Q' * F * M)
              ≤ c2 * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
                (C_τ ^ 8 * E1 * E2 * E3 * (d_s : ℝ) ^ η * L_lin ^ 4) * (Q' * F * M) := by gcongr
            _ = c2 * (KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
                (C_τ ^ 8 * E1 * E2 * E3 * (d_s : ℝ) ^ η * L_lin ^ 4) * (Q' * F * M)) := by ring
  calc (∑ c ∈ Finset.Icc 1 C₀, ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖)
      ≤ B1_coeff * R1_sum + B2_coeff * R2_sum := hsum_c_split
    _ ≤ c1 * P_rest + c2 * P_rest := add_le_add hPart1 hPart2
    _ = C_in * P_rest := (add_mul c1 c2 P_rest).symm
    _ = _ := by unfold P_rest F_com; simp only [mul_assoc]

end Bfi47Spec.Watt
end
