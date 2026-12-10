import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P087
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.UniformArith
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P088

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Transfer.Main.
Source SHA256 5b895d591886fccd1be8c4a0685b13df5850de467a73cc57208ce743ca66d0da; Git blob f00ab13f57fd5d23525b054225267b72a11edf80.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
Block H-C2: Proposition 5.4 of the fixed-shift paper (averaging over the base points),
`KcShiftTII.minTransferShift : KcShiftTII.MinTransferShiftStmt`.

The assembly follows KcTargetThm26BilinearV2/Minor/Transfer (theorem KcThm26.MT.main_def),
itself following the verified module Conjectures.Goldbach.ChowlaHadicMomentTransfer: the sum
over the relative loops runs over the loops that can contribute, counted with one common `r`,
so that all sizes are `exp(O(L^(ϱ + θ₂)))`; the cells are counted with FiberEquiShiftStmt,
whose error `min(U, M₂)^(-1/8) ≤ x^(-δ/8)` is a power saving in `x`.  The frozen statement is
the upper-bound form: `‖T_R / (D Y M₁ M₂)‖ ≤ ‖avgM‖ + error` and `‖avgM‖ ≤ 15 sup ‖M_R‖`.
-/

namespace KcShiftMTS

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree grid_transfer combine_bound kappa_bounds)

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

theorem rpow_mono_aux {x m a : ℝ} (hx : 1 ≤ x) (hm : 0 < m) (h : x ^ a ≤ m) (b : ℝ) (hb : 0 ≤ b) :
    x ^ (a * b) ≤ m ^ b := by
  rw [Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h hb


/- Uniform logarithmic budget for the determinant divisor factor. -/
theorem log_divisor_budget (H C₀ c₀ : ℝ) (hH : 0 ≤ H) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∀ᶠ u : ℝ in Filter.atTop,
      32 / c₀ * Real.log (15 + 9 * C₀ * (u ^ (3 * H) + 1)) ≤ u := by
  let A := 15 + 18 * C₀
  have hA : 0 < A := by dsimp only [A]; positivity
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos).const_mul_left (3 * H)).bound
    (by positivity : (0 : ℝ) < c₀ / 64)
  have hconst : ∀ᶠ u : ℝ in Filter.atTop, Real.log A ≤ c₀ / 64 * u :=
    (Filter.tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < c₀ / 64)).eventually_ge_atTop _
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hsmall, hconst] with u hu hs hb
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hs' : 3 * H * Real.log u ≤ c₀ / 64 * u := by
    simpa only [Real.rpow_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ 3 * H * Real.log u),
      Real.norm_of_nonneg hu0.le] using hs
  have hpow : 1 ≤ u ^ (3 * H) := Real.one_le_rpow hu (by positivity)
  have harg : 15 + 9 * C₀ * (u ^ (3 * H) + 1) ≤ A * u ^ (3 * H) := by
    dsimp only [A]
    nlinarith
  have hlog : Real.log (15 + 9 * C₀ * (u ^ (3 * H) + 1)) ≤ Real.log A + 3 * H * Real.log u := by
    calc
      _ ≤ Real.log (A * u ^ (3 * H)) := Real.log_le_log (by positivity) harg
      _ = _ := by
        rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hu0 _).ne', Real.log_rpow hu0]
  have hbound : Real.log (15 + 9 * C₀ * (u ^ (3 * H) + 1)) ≤ c₀ / 32 * u := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 32 / c₀)
  have he : 32 / c₀ * (c₀ / 32 * u) = u := by field_simp
  exact hm.trans_eq he

set_option maxHeartbeats 4000000 in
theorem main_def (θ₂ ι ϱ δ : ℝ) (k : ℕ) (E : ℝ) (N : ℤ)
    (hθ0 : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hι : 0 < ι) (hϱι : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hδ0 : 0 < δ) (hk : 1 ≤ k) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₁ : ℝ, ∀ P : Prm, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ →
      P.k = k → P.N = N → Hyp P → L₁ ≤ Lg P →
      ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
        C * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := by
  obtain ⟨C₀, hC₀, hcell⟩ := cell_count_bound
  set τ3 : ℝ := ((N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 with hτ3
  have hτ0 : 0 ≤ τ3 := by positivity
  set C₁ : ℝ := C₀ * (τ3 + 1) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set c₀ : ℝ := δ / 64 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set σ : ℝ := (1 + ϱ + θ₂) / 2 with hσ
  set A : ℝ := 2 ^ k + 300000 * (k : ℝ) with hA
  have hϱ1' : ϱ < 1 := by linarith
  have hev : ∀ᶠ u : ℝ in Filter.atTop, Real.exp 20 ≤ u ∧
      (4 / θ₂) * u ^ (θ₂ / 2) ≤ u ^ θ₂ ∧
      (6 * (k : ℝ) * A) * u ^ (ϱ + θ₂) ≤ u ^ σ ∧
      (64 / c₀) * u ^ σ ≤ u ^ (1 : ℝ) ∧
      (32 / c₀ * (2 * E * (2 / (1 - ϱ)))) * u ^ (ϱ + (1 - ϱ) / 2) ≤ u ^ (1 : ℝ) ∧
      32 / c₀ * Real.log (15 + 9 * C₁) ≤ u ∧
      2 * u ^ θ₂ ≤ u ^ (1 : ℝ) :=
    (Filter.eventually_ge_atTop _).and ((ev_rpow _ _ _ (by linarith)).and
      ((ev_rpow _ _ _ (by linarith)).and ((ev_rpow _ _ _ (by linarith)).and
        ((ev_rpow _ _ _ (by linarith)).and ((Filter.eventually_ge_atTop _).and
          (ev_rpow _ _ _ (by linarith)))))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, L₀, ?_⟩
  intro P hθ hιP hϱ hPδ hPk hPN hP hLP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hL₀ (Lg P) hLP
  set u := Lg P with hu
  rw [Real.rpow_one] at g4 g5 g7
  have hu1 : 1 < u := Lg_pos P hP
  have hu0 : 0 < u := by linarith
  have hxpos : (0 : ℝ) < P.x := by linarith [hP.hx]
  have hx1 : (1 : ℝ) ≤ P.x := by linarith [hP.hx]
  have hxu : Real.exp u = P.x := by rw [hu]; exact Real.exp_log hxpos
  -- the lower bound for `V`
  have h40 : 40 ≤ P.lam 1 := by
    have hl : 20 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]; exact g1
    have := hP.hlam1
    change 2 * Real.log u ≤ P.lam 1 at this
    linarith
  have hk5 : Real.exp (2 * P.lam P.k) ≤ 5 * P.x := by
    have h1 : 2 * P.lam P.k ≤ 2 * u ^ P.θ₂ := by
      have := hP.hlamk; change P.lam P.k ≤ u ^ P.θ₂ at this; linarith
    rw [hθ] at h1
    calc Real.exp (2 * P.lam P.k) ≤ Real.exp u := Real.exp_le_exp.mpr (h1.trans g7)
      _ = P.x := hxu
      _ ≤ 5 * P.x := by linarith
  have hV := Vp_lower P hP h40 hk5
  -- sizes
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
      rw [hθ, ← hu]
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
  have hfin := final_core c₀ C₁ E ϱ σ P.x u (RR P : ℝ) hc₀0 hC₁0 hE hϱ0 hϱ1' hxpos
    (by rw [hu]; rfl) hu1.le (by
      have := mul_le_mul_of_nonneg_left g4 hc₀0.le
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
      have e : c₀ / 32 * (32 / c₀ * Real.log (15 + 9 * C₁)) = Real.log (15 + 9 * C₁) := by
        field_simp
      rw [e] at this
      linarith)
    (Nat.cast_nonneg _) (by rw [← hϱ]; exact RR_le P hP)
  have hΛe : Lam P = Real.exp (u ^ σ) := by unfold Lam; rw [hsig]
  rw [← hΛe] at hfin
  obtain ⟨hΛN, hΛS, hfin⟩ := hfin
  have hΛ0 : 0 ≤ Lam P := (Real.exp_pos _).le
  have hΛ1 : 1 ≤ Lam P := by rw [hΛe]; exact Real.one_le_exp (Real.rpow_nonneg hu0.le _)
  have hN1 : 1 ≤ ⌈P.x ^ (c₀ / 4)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr
      (Real.rpow_pos_of_pos hxpos _)))
  have hxc : 0 ≤ P.x ^ (-c₀) := Real.rpow_nonneg hxpos.le _
  have hErr0 : 0 ≤ 15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
      ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)) := by
    positivity
  -- the scale `min(U, M₂)`
  obtain ⟨hApos, hNpos, hAx, hNAB, -⟩ := G11_pos P hP
  set m : ℝ := min (Areal P) (P.N₀ : ℝ) with hm
  have hm0 : 0 < m := lt_min hApos hNpos
  have hmx : P.x ^ δ ≤ m := by rw [← hPδ]; exact le_min hAx hP.hN
  have hS64 : Lam P ≤ m ^ (1 / 64 : ℝ) := by
    have h := rpow_mono_aux hx1 hm0 hmx (1 / 64) (by norm_num)
    have e : δ * (1 / 64) = c₀ := by rw [hc₀]; ring
    rw [e] at h
    exact hΛS.trans h
  have hm8 : m ^ (-1 / 8 : ℝ) ≤ P.x ^ (-c₀) := by
    have h1 : m ^ (-1 / 8 : ℝ) ≤ (P.x ^ δ) ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxpos _) hmx (by norm_num)
    rw [← Real.rpow_mul hxpos.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    rw [hc₀]; linarith
  have hNb : |(P.N : ℝ)| ≤ bden P := by
    have e : bden P = Areal P * (P.N₀ : ℝ) := by unfold bden Areal; push_cast; ring
    have hc : ((P.N.natAbs : ℕ) : ℝ) = |(P.N : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e, ← hc]
    exact hNAB
  have hterm : ∀ γ ∈ GamNZ P, ‖wt P γ‖ *
      |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| ≤
      Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) := by
    intro γ hγNZ
    have hγ : γ ∈ Gam P := by unfold GamNZ at hγNZ; exact (Finset.mem_filter.mp hγNZ).1
    have hwt : ‖wt P γ‖ ≤ Lam P := (norm_wt_le P hP hV hγ).trans hW
    have hSg : (Sg γ : ℝ) ≤ Lam P := by
      have := Sg_le_walk P hγ
      exact (by exact_mod_cast this : (Sg γ : ℝ) ≤ _).trans hSB
    have hκ := kappa_bounds γ
    have hτN : ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 = τ3 := by rw [hPN]
    have hEE : C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 *
        m ^ (-1 / 8 : ℝ) ≤ C₁ * Lam P ^ 5 * P.x ^ (-c₀) := by
      rw [hτN]
      have h4 : (Sg γ : ℝ) ^ 4 ≤ Lam P ^ 5 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hSg 4).trans (pow_le_pow_right₀ hΛ1 (by norm_num))
      have hm80 : 0 ≤ m ^ (-1 / 8 : ℝ) := Real.rpow_nonneg hm0.le _
      have hS4 : 0 ≤ (Sg γ : ℝ) ^ 4 := by positivity
      calc C₀ * (Sg γ : ℝ) ^ 4 * τ3 * m ^ (-1 / 8 : ℝ) ≤
          C₀ * Lam P ^ 5 * (τ3 + 1) * P.x ^ (-c₀) := by gcongr; linarith
        _ = C₁ * Lam P ^ 5 * P.x ^ (-c₀) := by rw [hC₁]; ring
    have hgrid := grid_transfer (Xg P γ) (phi P) (Areal P * (P.N₀ : ℝ))
      (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      (C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ))
      (mul_pos hApos hNpos) hκ.1 (by positivity)
      (hcell P hP γ hγ (hSg.trans hS64)) (Region P (P.N : ℝ) γ) (Region_measurable P _ γ)
      ⌈P.x ^ (c₀ / 4)⌉₊ hN1
    have hmix := mixed_Region_le P hP (P.N : ℝ) hNb hγ ⌈P.x ^ (c₀ / 4)⌉₊ (hNm.trans hΛN)
    have hcomb := combine_bound (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      ((mixedCells ⌈P.x ^ (c₀ / 4)⌉₊ (Region P (P.N : ℝ) γ)).card : ℝ) (XB P)
      (C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ))
      (C₁ * Lam P ^ 5 * P.x ^ (-c₀)) (Lam P)
      ⌈P.x ^ (c₀ / 4)⌉₊ hN1 hκ.1 hκ.2 (Nat.cast_nonneg _) hmix hX (by positivity) hEE
    rw [cnt_eq_inter P hP γ]
    exact mul_le_mul hwt (hgrid.trans hcomb) (abs_nonneg _) hΛ0
  -- only the loops of GamNZ contribute
  have hzero : ∑ γ ∈ GamNZ P, ‖wt P γ‖ *
      |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| =
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| := by
    unfold GamNZ
    refine Finset.sum_filter_of_ne fun γ _ hne => ⟨?_, ?_⟩
    · intro h0
      apply hne
      rw [h0, norm_zero, zero_mul]
    · by_contra hemp
      apply hne
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hc : cnt P (P.N : ℝ) γ = 0 := by
        rw [cnt_eq_inter P hP γ]
        simp [hemp]
      rw [hc, hemp]
      simp
  refine (error_decomp P hP).trans ?_
  rw [← hzero]
  calc
    _ ≤ ∑ γ ∈ GamNZ P, Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) :=
        Finset.sum_le_sum hterm
    _ = ((GamNZ P).card : ℝ) * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Lam P * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)))) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg hΛ0 hErr0)
    _ = Lam P * Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) := by
        ring
    _ ≤ u ^ (-(2 * (RR P : ℝ)) * E) := hfin
    _ = 1 * u ^ (-(2 * (RR P : ℝ)) * E) := (one_mul _).symm

/- Uniform determinant-transfer estimate, keeping the original result above. -/
set_option maxHeartbeats 4000000 in
theorem main_def_uniformN (θ₂ ι ϱ δ : ℝ) (k : ℕ) (E H : ℝ) (hH : 0 ≤ H)
    (hθ0 : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hι : 0 < ι) (hϱι : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hδ0 : 0 < δ) (hk : 1 ≤ k) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₁ : ℝ, ∀ N : ℤ, ∀ P : Prm, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ →
      P.k = k → P.N = N → Hyp P → L₁ ≤ Lg P → (N.natAbs : ℝ) ≤ Lg P ^ H →
      ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
        C * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := by
  obtain ⟨C₀, hC₀, hcell⟩ := cell_count_bound
  set c₀ : ℝ := δ / 64 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set σ : ℝ := (1 + ϱ + θ₂) / 2 with hσ
  set A : ℝ := 2 ^ k + 300000 * (k : ℝ) with hA
  have hϱ1' : ϱ < 1 := by linarith
  have hev : ∀ᶠ u : ℝ in Filter.atTop, Real.exp 20 ≤ u ∧
      (4 / θ₂) * u ^ (θ₂ / 2) ≤ u ^ θ₂ ∧
      (6 * (k : ℝ) * A) * u ^ (ϱ + θ₂) ≤ u ^ σ ∧
      (64 / c₀) * u ^ σ ≤ u ^ (1 : ℝ) ∧
      (32 / c₀ * (2 * E * (2 / (1 - ϱ)))) * u ^ (ϱ + (1 - ϱ) / 2) ≤ u ^ (1 : ℝ) ∧
      32 / c₀ * Real.log (15 + 9 * C₀ * (u ^ (3 * H) + 1)) ≤ u ∧
      2 * u ^ θ₂ ≤ u ^ (1 : ℝ) :=
    (Filter.eventually_ge_atTop _).and ((ev_rpow _ _ _ (by linarith)).and
      ((ev_rpow _ _ _ (by linarith)).and ((ev_rpow _ _ _ (by linarith)).and
        ((ev_rpow _ _ _ (by linarith)).and ((log_divisor_budget H C₀ c₀ hH hC₀ hc₀0).and
          (ev_rpow _ _ _ (by linarith)))))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, L₀, ?_⟩
  intro N P hθ hιP hϱ hPδ hPk hPN hP hLP hNpower
  obtain ⟨g1, g2, g3, g4, g5, g6bar, g7⟩ := hL₀ (Lg P) hLP
  set u := Lg P with hu
  set τ3 : ℝ := ((N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 with hτ3
  have hτ0 : 0 ≤ τ3 := by positivity
  set C₁ : ℝ := C₀ * (τ3 + 1) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hτbound : τ3 ≤ u ^ (3 * H) := by
    have hu1 : 1 ≤ u := by
      have := Real.add_one_le_exp (20 : ℝ)
      linarith
    exact KcCor82Uniform.divisor_cube_le hu1 hNpower
  have hCbound : C₁ ≤ C₀ * (u ^ (3 * H) + 1) := by
    dsimp only [C₁]
    exact mul_le_mul_of_nonneg_left (add_le_add hτbound le_rfl) hC₀.le
  have g6 : 32 / c₀ * Real.log (15 + 9 * C₁) ≤ u := by
    have hl : Real.log (15 + 9 * C₁) ≤ Real.log (15 + 9 * C₀ * (u ^ (3 * H) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 32 / c₀)).trans g6bar
  rw [Real.rpow_one] at g4 g5 g7
  have hu1 : 1 < u := Lg_pos P hP
  have hu0 : 0 < u := by linarith
  have hxpos : (0 : ℝ) < P.x := by linarith [hP.hx]
  have hx1 : (1 : ℝ) ≤ P.x := by linarith [hP.hx]
  have hxu : Real.exp u = P.x := by rw [hu]; exact Real.exp_log hxpos
  -- the lower bound for `V`
  have h40 : 40 ≤ P.lam 1 := by
    have hl : 20 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]; exact g1
    have := hP.hlam1
    change 2 * Real.log u ≤ P.lam 1 at this
    linarith
  have hk5 : Real.exp (2 * P.lam P.k) ≤ 5 * P.x := by
    have h1 : 2 * P.lam P.k ≤ 2 * u ^ P.θ₂ := by
      have := hP.hlamk; change P.lam P.k ≤ u ^ P.θ₂ at this; linarith
    rw [hθ] at h1
    calc Real.exp (2 * P.lam P.k) ≤ Real.exp u := Real.exp_le_exp.mpr (h1.trans g7)
      _ = P.x := hxu
      _ ≤ 5 * P.x := by linarith
  have hV := Vp_lower P hP h40 hk5
  -- sizes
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
      rw [hθ, ← hu]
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
  have hfin := final_core c₀ C₁ E ϱ σ P.x u (RR P : ℝ) hc₀0 hC₁0 hE hϱ0 hϱ1' hxpos
    (by rw [hu]; rfl) hu1.le (by
      have := mul_le_mul_of_nonneg_left g4 hc₀0.le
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
      have e : c₀ / 32 * (32 / c₀ * Real.log (15 + 9 * C₁)) = Real.log (15 + 9 * C₁) := by
        field_simp
      rw [e] at this
      linarith)
    (Nat.cast_nonneg _) (by rw [← hϱ]; exact RR_le P hP)
  have hΛe : Lam P = Real.exp (u ^ σ) := by unfold Lam; rw [hsig]
  rw [← hΛe] at hfin
  obtain ⟨hΛN, hΛS, hfin⟩ := hfin
  have hΛ0 : 0 ≤ Lam P := (Real.exp_pos _).le
  have hΛ1 : 1 ≤ Lam P := by rw [hΛe]; exact Real.one_le_exp (Real.rpow_nonneg hu0.le _)
  have hN1 : 1 ≤ ⌈P.x ^ (c₀ / 4)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr
      (Real.rpow_pos_of_pos hxpos _)))
  have hxc : 0 ≤ P.x ^ (-c₀) := Real.rpow_nonneg hxpos.le _
  have hErr0 : 0 ≤ 15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
      ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)) := by
    positivity
  -- the scale `min(U, M₂)`
  obtain ⟨hApos, hNpos, hAx, hNAB, -⟩ := G11_pos P hP
  set m : ℝ := min (Areal P) (P.N₀ : ℝ) with hm
  have hm0 : 0 < m := lt_min hApos hNpos
  have hmx : P.x ^ δ ≤ m := by rw [← hPδ]; exact le_min hAx hP.hN
  have hS64 : Lam P ≤ m ^ (1 / 64 : ℝ) := by
    have h := rpow_mono_aux hx1 hm0 hmx (1 / 64) (by norm_num)
    have e : δ * (1 / 64) = c₀ := by rw [hc₀]; ring
    rw [e] at h
    exact hΛS.trans h
  have hm8 : m ^ (-1 / 8 : ℝ) ≤ P.x ^ (-c₀) := by
    have h1 : m ^ (-1 / 8 : ℝ) ≤ (P.x ^ δ) ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxpos _) hmx (by norm_num)
    rw [← Real.rpow_mul hxpos.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    rw [hc₀]; linarith
  have hNb : |(P.N : ℝ)| ≤ bden P := by
    have e : bden P = Areal P * (P.N₀ : ℝ) := by unfold bden Areal; push_cast; ring
    have hc : ((P.N.natAbs : ℕ) : ℝ) = |(P.N : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e, ← hc]
    exact hNAB
  have hterm : ∀ γ ∈ GamNZ P, ‖wt P γ‖ *
      |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| ≤
      Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) := by
    intro γ hγNZ
    have hγ : γ ∈ Gam P := by unfold GamNZ at hγNZ; exact (Finset.mem_filter.mp hγNZ).1
    have hwt : ‖wt P γ‖ ≤ Lam P := (norm_wt_le P hP hV hγ).trans hW
    have hSg : (Sg γ : ℝ) ≤ Lam P := by
      have := Sg_le_walk P hγ
      exact (by exact_mod_cast this : (Sg γ : ℝ) ≤ _).trans hSB
    have hκ := kappa_bounds γ
    have hτN : ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 = τ3 := by rw [hPN]
    have hEE : C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 *
        m ^ (-1 / 8 : ℝ) ≤ C₁ * Lam P ^ 5 * P.x ^ (-c₀) := by
      rw [hτN]
      have h4 : (Sg γ : ℝ) ^ 4 ≤ Lam P ^ 5 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hSg 4).trans (pow_le_pow_right₀ hΛ1 (by norm_num))
      have hm80 : 0 ≤ m ^ (-1 / 8 : ℝ) := Real.rpow_nonneg hm0.le _
      have hS4 : 0 ≤ (Sg γ : ℝ) ^ 4 := by positivity
      calc C₀ * (Sg γ : ℝ) ^ 4 * τ3 * m ^ (-1 / 8 : ℝ) ≤
          C₀ * Lam P ^ 5 * (τ3 + 1) * P.x ^ (-c₀) := by gcongr; linarith
        _ = C₁ * Lam P ^ 5 * P.x ^ (-c₀) := by rw [hC₁]; ring
    have hgrid := grid_transfer (Xg P γ) (phi P) (Areal P * (P.N₀ : ℝ))
      (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      (C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ))
      (mul_pos hApos hNpos) hκ.1 (by positivity)
      (hcell P hP γ hγ (hSg.trans hS64)) (Region P (P.N : ℝ) γ) (Region_measurable P _ γ)
      ⌈P.x ^ (c₀ / 4)⌉₊ hN1
    have hmix := mixed_Region_le P hP (P.N : ℝ) hNb hγ ⌈P.x ^ (c₀ / 4)⌉₊ (hNm.trans hΛN)
    have hcomb := combine_bound (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      ((mixedCells ⌈P.x ^ (c₀ / 4)⌉₊ (Region P (P.N : ℝ) γ)).card : ℝ) (XB P)
      (C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ))
      (C₁ * Lam P ^ 5 * P.x ^ (-c₀)) (Lam P)
      ⌈P.x ^ (c₀ / 4)⌉₊ hN1 hκ.1 hκ.2 (Nat.cast_nonneg _) hmix hX (by positivity) hEE
    rw [cnt_eq_inter P hP γ]
    exact mul_le_mul hwt (hgrid.trans hcomb) (abs_nonneg _) hΛ0
  -- only the loops of GamNZ contribute
  have hzero : ∑ γ ∈ GamNZ P, ‖wt P γ‖ *
      |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| =
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| := by
    unfold GamNZ
    refine Finset.sum_filter_of_ne fun γ _ hne => ⟨?_, ?_⟩
    · intro h0
      apply hne
      rw [h0, norm_zero, zero_mul]
    · by_contra hemp
      apply hne
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hc : cnt P (P.N : ℝ) γ = 0 := by
        rw [cnt_eq_inter P hP γ]
        simp [hemp]
      rw [hc, hemp]
      simp
  refine (error_decomp P hP).trans ?_
  rw [← hzero]
  calc
    _ ≤ ∑ γ ∈ GamNZ P, Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) :=
        Finset.sum_le_sum hterm
    _ = ((GamNZ P).card : ℝ) * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Lam P * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)))) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg hΛ0 hErr0)
    _ = Lam P * Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) := by
        ring
    _ ≤ u ^ (-(2 * (RR P : ℝ)) * E) := hfin
    _ = 1 * u ^ (-(2 * (RR P : ℝ)) * E) := (one_mul _).symm

/-! ## M3. The bound for the average of the model -/

variable (P : Prm)

theorem integral_Icc_le {f : ℝ → ℂ} {a b K : ℝ} (hab : a ≤ b) (hK : ∀ y ∈ Set.Icc a b, ‖f y‖ ≤ K) :
    ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc a b)) f‖ ≤ K * (b - a) := by
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc a b)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have h := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict (Set.Icc a b)) (C := K)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (MeasureTheory.ae_of_all _ hK))
  rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h
  exact h

theorem norm_avgM_le (Ms : ℝ) (hMs : 0 ≤ Ms)
    (hb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_R P s t₀ r‖ ≤ Ms) :
    ‖avgM P‖ ≤ 15 * Ms := by
  unfold avgM
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hπ : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h3 := integral_Icc_le (by norm_num : (1 : ℝ) ≤ 16) (K := Ms * 1 * 1) fun s hs => by
    have h2 := integral_Icc_le (by norm_num : (1 : ℝ) ≤ 2) (K := Ms * 1) fun t₀ ht => by
      have h1 := integral_Icc_le (by norm_num : (0 : ℝ) ≤ 1) (K := Ms) fun r hr => hb s hs t₀ ht r hr
      linarith
    linarith
  rw [abs_of_nonneg (by positivity)]
  have h0 : 0 ≤ ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s : ℝ => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
        (fun t₀ : ℝ => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun r : ℝ => M_R P s t₀ r)))‖ := norm_nonneg _
  calc 6 / Real.pi ^ 2 * _ ≤ 1 * (Ms * 1 * 1 * (16 - 1)) :=
        mul_le_mul hπ h3 h0 zero_le_one
    _ = 15 * Ms := by ring

end KcShiftMTS

/-! ## M4. The block statement -/

open KcShiftTII in
theorem KcShiftTII.minTransferShift : KcShiftTII.MinTransferShiftStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hPar η ψ hη hψ N hN0
  obtain ⟨hθ0, hθ1, -, -, -, hι, hϱι, hϱ1, hδ0, hδ1, hC, hE, -, hF, hk, hιk⟩ := hPar
  obtain ⟨Cm, hCm, L₁, hmain⟩ := KcShiftMTS.main_def θ₂ ι ϱ δ k (Fpar C E ζ ζβ) N hθ0 hθ1 hι
    hϱι hϱ1 hδ0 hk hF
  set L₂ : ℝ := max L₁ (4 * ((N.natAbs : ℝ) + 1)) with hL₂
  refine ⟨15 + Cm, by positivity, max 3 (Real.exp L₂), le_max_left _ _, ?_⟩
  intro x hx A₀ Eacc lam hfam M₁ M₂ Y D hMR h hh J R Msup hMs0 hbound
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : L₂ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact (le_max_right _ _).trans hx
  have hL1 : L₁ ≤ Real.log x := (le_max_left _ _).trans hlogx
  have hLN : 4 * ((N.natAbs : ℝ) + 1) ≤ Real.log x := (le_max_right _ _).trans hlogx
  have hlog1 : 1 ≤ Real.log x := by
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  -- the parameters
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by nlinarith)
  have hA0 : 0 < A₀ := by
    show 0 < A0par C E ζ ζβ ι ϱ k
    unfold A0par tpar
    linarith
  have hB0 : 2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _)
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    have : 0 < A0par C E ζ ζβ ι ϱ k := hA0
    nlinarith
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hlam1 : 2 * Real.log (Real.log x) ≤ lam 1 := by
    have := hfam.1
    nlinarith
  have hNmark : (N.natAbs : ℝ) < Real.exp (lam 1) := by
    have h1 : Real.log (Real.log x) ≤ lam 1 := by linarith
    have h2 : Real.log x ≤ Real.exp (lam 1) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < Real.log x)]
      exact Real.exp_le_exp.mpr h1
    linarith
  obtain ⟨hM1, hM2, hX34, -, hY1, hAY, hD1, -, hDhi⟩ := hMR
  have hNMN : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have e : x ^ (3 / 4 : ℝ) = Real.exp (Real.log x * (3 / 4)) := Real.rpow_def_of_pos hxpos _
    have h1 := Real.add_one_le_exp (Real.log x * (3 / 4))
    rw [← e] at h1
    linarith
  set P : KcShiftMTS.Prm := ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, x, N, lam, M₁, M₂, Y, D, h⟩ with hPdef
  have hP : KcShiftMTS.Hyp P :=
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, hδ1, hA0, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hh, hx3, hN0,
      hNmark, hlam1, hfam.2.1, hfam.2.2, hM1, hM2, hNMN, hY1, hAY, hD1, hDhi⟩
  have hT := hmain P rfl rfl rfl rfl rfl rfl hP hL1
  have hMb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖KcShiftMTS.M_R P s t₀ r‖ ≤ Msup := hbound
  have hA := KcShiftMTS.norm_avgM_le P Msup hMs0 hMb
  have hL0 : 0 ≤ Real.log x ^ (-(2 * (R : ℝ)) * Eacc) :=
    Real.rpow_nonneg (by linarith) _
  have key : ‖KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ)‖ ≤
      (15 + Cm) * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc)) := by
    have h1 := norm_sub_norm_le (KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) *
      (P.N₀ : ℝ)) : ℂ)) (KcShiftMTS.avgM P)
    have hT' : ‖KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) -
        KcShiftMTS.avgM P‖ ≤ Cm * Real.log x ^ (-(2 * (R : ℝ)) * Eacc) := hT
    nlinarith
  rw [← KcShiftMTS.T_R_eq P] at key
  exact key

/- Uniform outer transfer adapter. -/
open KcShiftTII in
theorem KcShiftTII.minTransferShift_uniformN : (∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ H : ℝ, 0 ≤ H → ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B0par δ C E ζ ζβ ι ϱ k ≤ B₂ ∧
  ∀ B : ℝ, B₂ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H →
  let A₀ := A0par C E ζ ζβ ι ϱ k
  let Eacc := Fpar C E ζ ζβ
  ∀ lam : ℕ → ℝ, Family x k lam B θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    ∀ Msup : ℝ, 0 ≤ Msup →
      (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ r‖ ≤ Msup) →
      ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂ / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        C' * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc))) := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hPar H hH η ψ hη hψ
  obtain ⟨hθ0, hθ1, hθζ, hζ1, -, hι, hϱι, hϱ1, hδ0, hδ1, hC, hE, -, hF, hk, hιk⟩ := hPar
  obtain ⟨Cm, hCm, L₁, hmain⟩ := KcShiftMTS.main_def_uniformN θ₂ ι ϱ δ k
    (Fpar C E ζ ζβ) H hH hθ0 hθ1 hι hϱι hϱ1 hδ0 hk hF
  let B₂ := max (max 2 (B0par δ C E ζ ζβ ι ϱ k)) (H + 1)
  have hbase : B0par δ C E ζ ζβ ι ϱ k ≤ B₂ :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B₂, (le_max_left _ _).trans (le_max_left _ _), hbase, ?_⟩
  intro B hB₂
  have hBH : H < B := by
    have h := (le_max_right (max 2 (B0par δ C E ζ ζβ ι ϱ k)) (H + 1)).trans hB₂
    linarith
  obtain ⟨xr, hxr3, hranges⟩ := KcCor82Uniform.uniform_shift_ranges H ζ B hH
    (lt_trans hθ0 hθζ) hBH
  set L₂ : ℝ := max L₁ 2 with hL₂
  refine ⟨15 + Cm, by positivity, max (max 3 (Real.exp L₂)) xr,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro x hx N hN0 hNlog A₀ Eacc lam hfamStrong M₁ M₂ Y D hMR h hh J R Msup hMs0 hbound
  have hxr : xr ≤ x := (le_max_right _ _).trans hx
  have hxbase : max 3 (Real.exp L₂) ≤ x := (le_max_left _ _).trans hx
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hxbase
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : L₂ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact (le_max_right _ _).trans hxbase
  have hL1 : L₁ ≤ Real.log x := (le_max_left _ _).trans hlogx
  have hlog2 : 2 ≤ Real.log x := (le_max_right _ _).trans hlogx
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hll0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hfam : Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ :=
    ⟨(mul_le_mul_of_nonneg_right (hbase.trans hB₂) hll0).trans hfamStrong.1, hfamStrong.2⟩
  have hshift := hranges x hxr N hNlog (lam 1) hfamStrong.1
  -- the parameters
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by nlinarith)
  have hA0 : 0 < A₀ := by
    show 0 < A0par C E ζ ζβ ι ϱ k
    unfold A0par tpar
    linarith
  have hB0 : 2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _)
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    have : 0 < A0par C E ζ ζβ ι ϱ k := hA0
    nlinarith
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hlam1 : 2 * Real.log (Real.log x) ≤ lam 1 := by
    have := hfam.1
    nlinarith
  have hNmark : (N.natAbs : ℝ) < Real.exp (lam 1) := hshift.1
  obtain ⟨hM1, hM2, hX34, -, hY1, hAY, hD1, -, hDhi⟩ := hMR
  have hNMN : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) :=
    (hshift.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (by norm_num : (1 / 10 : ℝ) ≤ 3 / 4))).trans hX34
  set P : KcShiftMTS.Prm := ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, x, N, lam, M₁, M₂, Y, D, h⟩ with hPdef
  have hP : KcShiftMTS.Hyp P :=
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, hδ1, hA0, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hh, hx3, hN0,
      hNmark, hlam1, hfam.2.1, hfam.2.2, hM1, hM2, hNMN, hY1, hAY, hD1, hDhi⟩
  have hT := hmain N P rfl rfl rfl rfl rfl rfl hP hL1 hNlog
  have hMb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖KcShiftMTS.M_R P s t₀ r‖ ≤ Msup := hbound
  have hA := KcShiftMTS.norm_avgM_le P Msup hMs0 hMb
  have hL0 : 0 ≤ Real.log x ^ (-(2 * (R : ℝ)) * Eacc) :=
    Real.rpow_nonneg (by linarith) _
  have key : ‖KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ)‖ ≤
      (15 + Cm) * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc)) := by
    have h1 := norm_sub_norm_le (KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) *
      (P.N₀ : ℝ)) : ℂ)) (KcShiftMTS.avgM P)
    have hT' : ‖KcShiftMTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) -
        KcShiftMTS.avgM P‖ ≤ Cm * Real.log x ^ (-(2 * (R : ℝ)) * Eacc) := hT
    linarith only [h1, hT', hA, hL0, mul_nonneg hCm.le hMs0]
  rw [← KcShiftMTS.T_R_eq P] at key
  exact key

end SourcePart001

