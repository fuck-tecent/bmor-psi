import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorFiber
import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.Size

/- Adapted from the corresponding KcTargetThm26BilinearV2 module at
ab23f51302aa74b43b4d5486768e6b49b2c6d06f. The first good-state cutoff is
the strengthened one in Karalis and Cleveland §17.1. -/

/-!
Block B-Min-7: Proposition 7.2 (averaging over the base points),
`KcThm26.sharpTransfer_of_fiber : FiberEquiStmt → MinTransferStmt`.

The assembly follows the verified module Conjectures.Goldbach.ChowlaHadicMomentTransfer
(origin/main 94ecfa98c, theorem ChowlaMT.main_def), except that the sum over the relative loops
runs only over the loops that can contribute, which are counted with one common `r`
(Transfer/Count), so that all sizes are `exp(O(L^(ϱ + θ₂)))` with `ϱ + θ₂ < 1`.
-/

namespace KcThm26.SharpMT

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts grid_transfer combine_bound kappa_bounds G18b_H_of_L)

/-! ## M1. Eventual inequalities -/

theorem ev_rpow (a p q : ℝ) (hpq : p < q) :
    ∀ᶠ u : ℝ in Filter.atTop, a * u ^ p ≤ u ^ q := by
  filter_upwards [Filter.eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < q - p)).eventually_ge_atTop a] with u hu ha
  have h : u ^ q = u ^ (q - p) * u ^ p := by rw [← Real.rpow_add hu]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hu.le _)

theorem final_core (c₀ C₀ E ϱ σ H u R : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hE : 0 < E)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (hH : 0 < H) (hHu : Real.log H = u) (hu1 : 1 ≤ u)
    (g4 : 64 * u ^ σ ≤ c₀ * u)
    (g5 : 2 * E * (2 / (1 - ϱ)) * u ^ (ϱ + (1 - ϱ) / 2) ≤ c₀ * u / 32)
    (g6 : Real.log (15 + 9 * C₀) ≤ c₀ * u / 32) (hR0 : 0 ≤ R) (hR : R ≤ u ^ ϱ) :
    Real.exp (u ^ σ) ≤ (⌈H ^ (c₀ / 4)⌉₊ : ℝ) ∧ Real.exp (u ^ σ) ≤ H ^ c₀ ∧
    Real.exp (u ^ σ) * Real.exp (u ^ σ) *
      (15 * Real.exp (u ^ σ) / (⌈H ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈H ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Real.exp (u ^ σ) ^ 5 * H ^ (-c₀))) ≤
      u ^ (-(2 * R) * E) := by
  have hu0 : 0 < u := by linarith
  have hσ0 : 0 ≤ u ^ σ := Real.rpow_nonneg hu0.le _
  have hT : H ^ (c₀ / 4) = Real.exp (u * (c₀ / 4)) := by rw [Real.rpow_def_of_pos hH, hHu]
  have hHc : H ^ (-c₀) = Real.exp (u * (-c₀)) := by rw [Real.rpow_def_of_pos hH, hHu]
  have hH1 : H ^ c₀ = Real.exp (u * c₀) := by rw [Real.rpow_def_of_pos hH, hHu]
  have hc0u : 0 ≤ c₀ * u := by positivity
  have hΛX : Real.exp (u ^ σ) ≤ H ^ (c₀ / 4) := by
    rw [hT]; apply Real.exp_le_exp.mpr; nlinarith
  refine ⟨hΛX.trans (Nat.le_ceil _), ?_, ?_⟩
  · rw [hH1]; apply Real.exp_le_exp.mpr; nlinarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.exp (u ^ σ) := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = H ^ (c₀ / 4) := ⟨_, rfl⟩
  rw [← hΛ, ← hXd]
  rw [← hΛ, ← hXd] at hΛX
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact Real.one_le_exp hσ0
  have hX1 : 1 ≤ X := hΛ1.trans hΛX
  have hX0 : 0 < X := by linarith
  have hHX : H ^ (-c₀) * X ^ 4 = 1 := by
    rw [hHc, hXd, hT, ← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
    ring_nf
  have hHc0 : 0 ≤ H ^ (-c₀) := by rw [hHc]; exact (Real.exp_pos _).le
  set Ng : ℝ := (⌈X⌉₊ : ℝ) with hNg
  have hNg1 : X ≤ Ng := Nat.le_ceil _
  have hNg2 : Ng < X + 1 := Nat.ceil_lt_add_one hX0.le
  have hNg0 : 0 < Ng := by linarith
  have ht1 : 15 * Λ / Ng ≤ 15 * Λ / X := by
    apply div_le_div_of_nonneg_left (by positivity) hX0 hNg1
  have hN3 : Ng ^ 3 + 1 ≤ 9 * X ^ 3 := by
    have h2 : Ng ≤ 2 * X := by linarith
    have h3 : Ng ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ hNg0.le h2 3
    have h4 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
    nlinarith
  have ht2 : (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀)) ≤ 9 * C₀ * Λ ^ 5 / X := by
    have hC5 : 0 ≤ C₀ * Λ ^ 5 * H ^ (-c₀) := by positivity
    calc (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀)) ≤ 9 * X ^ 3 * (C₀ * Λ ^ 5 * H ^ (-c₀)) :=
          mul_le_mul_of_nonneg_right hN3 hC5
      _ = 9 * C₀ * Λ ^ 5 / X := by
          field_simp
          linear_combination hHX
  have hsum : Λ * Λ * (15 * Λ / Ng + (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀))) ≤
      (15 + 9 * C₀) * Λ ^ 7 / X := by
    have hΛ3 : Λ ^ 3 ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ1 (by norm_num)
    calc Λ * Λ * (15 * Λ / Ng + (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀))) ≤
          Λ * Λ * (15 * Λ / X + 9 * C₀ * Λ ^ 5 / X) := by
          apply mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = (15 * Λ ^ 3 + 9 * C₀ * Λ ^ 7) / X := by field_simp
      _ ≤ (15 * Λ ^ 7 + 9 * C₀ * Λ ^ 7) / X := by gcongr
      _ = (15 + 9 * C₀) * Λ ^ 7 / X := by ring
  refine hsum.trans ?_
  rw [div_le_iff₀ hX0]
  -- exponents
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hε : 0 < (1 - ϱ) / 2 := by linarith
  have hlog := Real.log_le_rpow_div hu0.le hε
  have hRlog : 2 * R * E * Real.log u ≤ c₀ * u / 32 := by
    have h1 : 2 * R * E * Real.log u ≤ 2 * E * u ^ ϱ * (u ^ ((1 - ϱ) / 2) / ((1 - ϱ) / 2)) := by
      have := mul_le_mul hR hlog hlogu (Real.rpow_nonneg hu0.le _)
      nlinarith
    have h2 : 2 * E * u ^ ϱ * (u ^ ((1 - ϱ) / 2) / ((1 - ϱ) / 2)) =
        2 * E * (2 / (1 - ϱ)) * u ^ (ϱ + (1 - ϱ) / 2) := by
      rw [Real.rpow_add hu0]
      field_simp
    linarith
  have hlhs : (15 + 9 * C₀) * Λ ^ 7 = Real.exp (Real.log (15 + 9 * C₀) + 7 * u ^ σ) := by
    rw [Real.exp_add, Real.exp_log (by positivity), hΛ, ← Real.exp_nat_mul]
    norm_num
  have hrhs : u ^ (-(2 * R) * E) * X = Real.exp (Real.log u * (-(2 * R) * E) + u * (c₀ / 4)) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hu0, hXd, hT]
  rw [hlhs, hrhs]
  apply Real.exp_le_exp.mpr
  nlinarith

/-! ## M2. The main assembly -/

set_option maxHeartbeats 4000000 in
theorem main_def (hF : FiberEquiStmt) (θ₂ ι ϱ δ : ℝ) (k : ℕ) (E : ℝ)
    (hθ0 : 0 < θ₂) (hι : 0 < ι) (hϱι : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hk : 1 ≤ k) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ P : Prm, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ →
      P.k = k → Hyp P → H₀ ≤ P.H →
      ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
        C * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, Hc, hHc⟩ := cell_count_bound hF δ hδ0 hδ1
  set σ : ℝ := (1 + ϱ + θ₂) / 2 with hσ
  set A : ℝ := 2 ^ k + 300000 * (k : ℝ) with hA
  have hϱ1' : ϱ < 1 := by linarith
  have hev : ∀ᶠ u : ℝ in Filter.atTop, Real.exp 20 ≤ u ∧
      (4 / θ₂) * u ^ (θ₂ / 2) ≤ u ^ θ₂ ∧
      (6 * (k : ℝ) * A) * u ^ (ϱ + θ₂) ≤ u ^ σ ∧
      (64 / c₀) * u ^ σ ≤ u ^ (1 : ℝ) ∧
      (32 / c₀ * (2 * E * (2 / (1 - ϱ)))) * u ^ (ϱ + (1 - ϱ) / 2) ≤ u ^ (1 : ℝ) ∧
      32 / c₀ * Real.log (15 + 9 * C₀) ≤ u :=
    (Filter.eventually_ge_atTop _).and ((ev_rpow _ _ _ (by linarith)).and
      ((ev_rpow _ _ _ (by linarith)).and ((ev_rpow _ _ _ (by linarith)).and
        ((ev_rpow _ _ _ (by linarith)).and (Filter.eventually_ge_atTop _)))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Hl, hHl⟩ := G18b_H_of_L L₀
  refine ⟨1, one_pos, max 4 (max Hc Hl), le_max_left _ _, ?_⟩
  intro P hθ hιP hϱ hPδ hPk hP hHP
  obtain ⟨-, hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hHc', hHl'⟩ := max_le_iff.mp hHP
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hL₀ (Lg P) (hHl P.H hHl')
  set u := Lg P with hu
  rw [Real.rpow_one] at g4 g5
  have hu1 : 1 < u := Lg_pos P hP
  have hu0 : 0 < u := by linarith
  have hHpos : (0 : ℝ) < (P.H : ℝ) := by
    have h4 : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
    linarith
  -- sizes
  have hV := Vp_lower P hP g1
  have hsig : sig P = σ := by unfold sig; rw [hϱ, hθ]
  have hAb : Abig P = A := by unfold Abig; rw [hPk]
  have hbig : 6 * (P.k : ℝ) * Abig P * u ^ (P.ϱ + P.θ₂) ≤ u ^ (sig P) := by
    rw [hsig, hAb, hPk, hϱ, hθ]; exact g3
  have hLam := exp_le_Lam P hP hbig
  have hJT : (JJ P : ℝ) + 1 ≤ Real.exp (1 * Tsz P) := by
    have hJ := JJ_le P hP
    have hι1 : P.ι ≤ 1 := by linarith [hP.hθ0, hP.hϱι, hP.hϱ1]
    have hJu : (JJ P : ℝ) ≤ u := hJ.trans (by
      have := Real.rpow_le_rpow_of_exponent_le hu1.le hι1
      rwa [Real.rpow_one] at this)
    have hJ1 : 0 < (JJ P : ℝ) + 1 := by positivity
    have hlog := Real.log_le_rpow_div hJ1.le (by linarith : (0 : ℝ) < θ₂ / 2)
    have h2u : (JJ P : ℝ) + 1 ≤ 2 * u := by linarith
    have hp : ((JJ P : ℝ) + 1) ^ (θ₂ / 2) ≤ (2 * u) ^ (θ₂ / 2) :=
      Real.rpow_le_rpow hJ1.le h2u (by linarith)
    have h2 : (2 * u) ^ (θ₂ / 2) ≤ 2 * u ^ (θ₂ / 2) := by
      rw [Real.mul_rpow (by norm_num) hu0.le]
      have : (2 : ℝ) ^ (θ₂ / 2) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hP.hθ1, hθ])
      rw [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hu0.le _)
    have hT : u ^ θ₂ ≤ 1 * Tsz P := by
      have hk1 : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
      have h0 : 0 ≤ u ^ θ₂ := Real.rpow_nonneg hu0.le _
      unfold Tsz
      rw [hθ]
      nlinarith
    have hlogJ : Real.log ((JJ P : ℝ) + 1) ≤ 1 * Tsz P := by
      have e : ((JJ P : ℝ) + 1) ^ (θ₂ / 2) / (θ₂ / 2) ≤ (4 / θ₂) * u ^ (θ₂ / 2) := by
        rw [div_le_iff₀ (by linarith)]
        have : (4 / θ₂) * u ^ (θ₂ / 2) * (θ₂ / 2) = 2 * u ^ (θ₂ / 2) := by
          field_simp; ring
        rw [this]
        linarith
      linarith
    calc (JJ P : ℝ) + 1 = Real.exp (Real.log ((JJ P : ℝ) + 1)) := (Real.exp_log hJ1).symm
      _ ≤ Real.exp (1 * Tsz P) := Real.exp_le_exp.mpr hlogJ
  have hW : WtB P ≤ Lam P := (size_Wt P hP hJT).trans hLam
  have hX : XB P ≤ Lam P := (size_XB P hP).trans hLam
  have hNm : NminB P ≤ Lam P := (size_Nmin P hP).trans hLam
  have hG : ((GamNZ P).card : ℝ) ≤ Lam P := by
    have h1 : ((GamNZ P).card : ℝ) ≤
        (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) := by
      exact_mod_cast card_GamNZ_le P hP
    exact h1.trans ((size_Gam P hP).trans hLam)
  have hSB : ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) ≤ Lam P :=
    (size_Sg P hP).trans hLam
  -- the final numeric inequality
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hfin := final_core c₀ C₀ E ϱ σ (P.H : ℝ) u (RR P : ℝ) hc₀ hC₀ hE hϱ0 hϱ1' hHpos rfl
    hu1.le (by
      have := mul_le_mul_of_nonneg_left g4 hc₀.le
      have e : c₀ * (64 / c₀ * u ^ σ) = 64 * u ^ σ := by field_simp
      rw [e] at this
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left g5 (by positivity : (0 : ℝ) ≤ c₀ / 32)
      have e : c₀ / 32 * (32 / c₀ * (2 * E * (2 / (1 - ϱ))) * u ^ (ϱ + (1 - ϱ) / 2)) =
          2 * E * (2 / (1 - ϱ)) * u ^ (ϱ + (1 - ϱ) / 2) := by field_simp
      rw [e] at this
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left g6 (by positivity : (0 : ℝ) ≤ c₀ / 32)
      have e : c₀ / 32 * (32 / c₀ * Real.log (15 + 9 * C₀)) = Real.log (15 + 9 * C₀) := by
        field_simp
      rw [e] at this
      linarith)
    (Nat.cast_nonneg _) (by rw [← hϱ]; exact RR_le P hP)
  have hΛe : Lam P = Real.exp (u ^ σ) := by unfold Lam; rw [hsig]
  rw [← hΛe] at hfin
  obtain ⟨hΛN, hΛS, hfin⟩ := hfin
  have hΛ0 : 0 ≤ Lam P := (Real.exp_pos _).le
  have hN1 : 1 ≤ ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hHpos _)))
  have hErr0 : 0 ≤ 15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
      ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)) := by
    have h1 : 0 ≤ (P.H : ℝ) ^ (-c₀) := Real.rpow_nonneg hHpos.le _
    positivity
  have hterm : ∀ γ ∈ GamNZ P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
      6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| ≤
      Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) := by
    intro γ hγNZ
    have hγ : γ ∈ Gam P := by unfold GamNZ at hγNZ; exact (Finset.mem_filter.mp hγNZ).1
    have hwt : ‖wt P γ‖ ≤ Lam P := (norm_wt_le P hP hV hγ).trans hW
    have hSg : (Sg γ : ℝ) ≤ Lam P := by
      have := Sg_le_walk P hγ
      exact (by exact_mod_cast this : (Sg γ : ℝ) ≤ _).trans hSB
    have hκ := kappa_bounds γ
    have hHE : 0 ≤ (P.H : ℝ) ^ (-c₀) := Real.rpow_nonneg hHpos.le _
    have hgrid := grid_transfer (Xg P γ) (phi P) (Areal P * (P.N₀ : ℝ))
      (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      (C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀)) (Areal_N₀_pos P hP) hκ.1 (by positivity)
      (hHc P hP hPδ hHc' γ hγ (hSg.trans hΛS)) (Region P γ) (Region_measurable P γ)
      ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ hN1
    have hmix := mixed_Region_le P hP hγ ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ (hNm.trans hΛN)
    have hEE : C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀) ≤ C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀) := by
      have h5 : (Sg γ : ℝ) ^ 5 ≤ Lam P ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSg 5
      have := mul_le_mul_of_nonneg_left h5 hC₀.le
      exact mul_le_mul_of_nonneg_right this hHE
    have hcomb := combine_bound (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      ((mixedCells ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ (Region P γ)).card : ℝ) (XB P)
      (C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀)) (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)) (Lam P)
      ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ hN1 hκ.1 hκ.2 (Nat.cast_nonneg _) hmix hX (by positivity) hEE
    rw [cnt_eq_inter P hP γ]
    exact mul_le_mul hwt (hgrid.trans hcomb) (abs_nonneg _) hΛ0
  -- only the loops of GamNZ contribute
  have hzero : ∑ γ ∈ GamNZ P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
      6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| =
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
      6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| := by
    unfold GamNZ
    refine Finset.sum_filter_of_ne fun γ _ hne => ⟨?_, ?_⟩
    · intro h0
      apply hne
      rw [h0, norm_zero, zero_mul]
    · by_contra hemp
      apply hne
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hc : cnt P γ = 0 := by
        rw [cnt_eq_inter P hP γ]
        simp [hemp]
      rw [hc, hemp]
      simp
  refine (error_decomp P hP).trans ?_
  rw [← hzero]
  calc
    _ ≤ ∑ γ ∈ GamNZ P, Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) :=
        Finset.sum_le_sum hterm
    _ = ((GamNZ P).card : ℝ) * (Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Lam P * (Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)))) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg hΛ0 hErr0)
    _ = Lam P * Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) := by
        ring
    _ ≤ (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := hfin
    _ = 1 * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := (one_mul _).symm

end KcThm26.SharpMT

/-! ## M3. The block statement -/

theorem KcThm26.sharpTransfer_of_fiber : KcThm26.FiberEquiStmt → KcThm26.SharpMinTransferStmt := by
  intro hF
  unfold KcThm26.SharpMinTransferStmt
  intro θ₂ ζ ι ϱ hθ0 hθ1 _ _ hι hϱι hϱ1 A₀ hA₀ k hk E hE η ψ hη hψ
  intro B₀ hB₀ δ hδ0 hδ1
  obtain ⟨C, hC, H₀, hH₀, hmain⟩ :=
    KcThm26.SharpMT.main_def hF θ₂ ι ϱ δ k E hθ0 hι hϱι hϱ1 hδ0 hδ1 hk hE
  refine ⟨C, hC, H₀, hH₀, ?_⟩
  intro N hN lam hfam L J R P V_i V isProdCard M₁ M₂ Y D hM hN' hMN hY1 hHYMN hAY hD1 _ hDhi
  have hN4 : 4 ≤ N := le_trans hH₀ hN
  have hlam1 : 2 * Real.log (Real.log (N : ℝ)) ≤ lam 1 := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hll : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
    have := hfam.1
    nlinarith
  exact hmain ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, N, lam, M₁, M₂, Y, D⟩ rfl rfl rfl rfl rfl
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, hδ1, hA₀, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hN4, hlam1,
      hfam.2.1, hfam.2.2, hM, hN', hMN, hY1, hHYMN, hAY, hD1, hDhi⟩ hN

theorem KcThm26.sharpTransfer : KcThm26.SharpMinTransferStmt :=
  KcThm26.sharpTransfer_of_fiber KcThm26.fiberEqui
