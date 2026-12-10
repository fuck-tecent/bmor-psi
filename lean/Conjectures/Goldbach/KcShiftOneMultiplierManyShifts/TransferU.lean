import Mathlib
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.DefsS
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.WalkS
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.CellsS
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.CountS
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.SizeS
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.MainS

/-!
Uniform-in-shift (`0 < |N| ≤ (log x)^β`) base-point transfer `(G1#)`,
`KcShiftUnif.minTransferShiftU : KcShiftUnif.MinTransferShiftUStmt`.

Adapts `KcShiftSharp.MTS.main_def` and `KcShiftSharp.MTS.minTransferShiftS` so that both the
multiplicative constant and the threshold `x₀` are completely independent of `N`:
the divisor factor `τ(|N|)^3 ≤ |N|^3 ≤ (log x)^3` is absorbed into the spare power `x^(-c₀)`
from `min(U, M₂)^(-1/8) ≤ x^(-2 c₀)` (`c₀ = δ / 64`), and `4 (|N| + 1) ≤ log x` holds uniformly
via `KcShiftUnif.ev_mul_rpow_beta_add_one_le`.
-/

namespace KcShiftUnif.TransferU

open scoped BigOperators
open Classical
open KcShiftSharp.MTS
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree grid_transfer combine_bound kappa_bounds)

set_option maxHeartbeats 4000000 in
theorem main_defU (θ₂ ι ϱ δ : ℝ) (k : ℕ) (E : ℝ)
    (hθ0 : 0 < θ₂) (_hθ1 : θ₂ < 1 / 2) (hι : 0 < ι) (hϱι : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hδ0 : 0 < δ) (_hk : 1 ≤ k) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₁ : ℝ, ∀ P : Prm, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ →
      P.k = k → (P.N.natAbs : ℝ) ≤ Lg P → Hyp P → L₁ ≤ Lg P →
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
      32 / c₀ * Real.log (15 + 9 * C₀) ≤ u ∧
      2 * u ^ θ₂ ≤ u ^ (1 : ℝ) ∧
      (6 / c₀) * u ^ ((1 : ℝ) / 2) ≤ u ^ (1 : ℝ) :=
    (Filter.eventually_ge_atTop _).and ((ev_rpow _ _ _ (by linarith)).and
      ((ev_rpow _ _ _ (by linarith)).and ((ev_rpow _ _ _ (by linarith)).and
        ((ev_rpow _ _ _ (by linarith)).and ((Filter.eventually_ge_atTop _).and
          ((ev_rpow _ _ _ (by linarith)).and (ev_rpow _ _ _ (by norm_num))))))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, L₀, ?_⟩
  intro P hθ hιP hϱ hPδ hPk hNle hP hLP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hL₀ (Lg P) hLP
  set u := Lg P with hu
  rw [Real.rpow_one] at g4 g5 g7 g8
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
  -- the final numeric inequality (with `C₀`, independent of `N`)
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hfin := final_core c₀ C₀ E ϱ σ P.x u (RR P : ℝ) hc₀0 hC₀ hE hϱ0 hϱ1' hxpos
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
      have e : c₀ / 32 * (32 / c₀ * Real.log (15 + 9 * C₀)) = Real.log (15 + 9 * C₀) := by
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
      ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * P.x ^ (-c₀)) := by
    positivity
  -- the scale `min(U, M₂)` and uniform absorption of `τ(|N|)^3`
  obtain ⟨hApos, hNpos, hAx, hNAB, -⟩ := G11_pos P hP
  set m : ℝ := min (Areal P) (P.N₀ : ℝ) with hm
  have hm0 : 0 < m := lt_min hApos hNpos
  have hmx : P.x ^ δ ≤ m := by rw [← hPδ]; exact le_min hAx hP.hN
  have hS64 : Lam P ≤ m ^ (1 / 64 : ℝ) := by
    have h := rpow_mono_aux hx1 hm0 hmx (1 / 64) (by norm_num)
    have e : δ * (1 / 64) = c₀ := by rw [hc₀]; ring
    rw [e] at h
    exact hΛS.trans h
  have hm8 : m ^ (-1 / 8 : ℝ) ≤ P.x ^ (-2 * c₀) := by
    have h1 : m ^ (-1 / 8 : ℝ) ≤ (P.x ^ δ) ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxpos _) hmx (by norm_num)
    rw [← Real.rpow_mul hxpos.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    rw [hc₀]; linarith
  have hu3_exp : u ^ 3 ≤ P.x ^ c₀ := by
    have hg8' : 6 * u ^ ((1 : ℝ) / 2) ≤ c₀ * u := by
      have := mul_le_mul_of_nonneg_left g8 hc₀0.le
      have e : c₀ * (6 / c₀ * u ^ ((1 : ℝ) / 2)) = 6 * u ^ ((1 : ℝ) / 2) := by field_simp
      rw [e] at this
      exact this
    have hlogu := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    have hdiv2 : u ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * u ^ ((1 : ℝ) / 2) := by ring
    have h3log : 3 * Real.log u ≤ c₀ * u := by linarith
    have hlogx_eq : Real.log P.x = u := hu.symm
    rw [Real.rpow_def_of_pos hxpos, hlogx_eq, mul_comm u c₀]
    calc u ^ 3 = (Real.exp (Real.log u)) ^ 3 := by rw [Real.exp_log hu0]
      _ = Real.exp (((3 : ℕ) : ℝ) * Real.log u) := (Real.exp_nat_mul (Real.log u) 3).symm
      _ ≤ Real.exp (c₀ * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hdiv_le : ((P.N.natAbs.divisors.card : ℕ) : ℝ) ≤ (P.N.natAbs : ℝ) := by
    exact_mod_cast Nat.card_divisors_le_self P.N.natAbs
  have hτ3_le : ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 ≤ P.x ^ c₀ := by
    have hNle' : (P.N.natAbs : ℝ) ≤ u := hNle
    calc ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3
        ≤ u ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le.trans hNle') 3
      _ ≤ P.x ^ c₀ := hu3_exp
  have hτm : ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ) ≤ P.x ^ (-c₀) := by
    calc ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ)
        ≤ P.x ^ c₀ * P.x ^ (-2 * c₀) :=
          mul_le_mul hτ3_le hm8 (Real.rpow_nonneg hm0.le _) (Real.rpow_nonneg hxpos.le _)
      _ = P.x ^ (c₀ + (-2 * c₀)) := (Real.rpow_add hxpos _ _).symm
      _ = P.x ^ (-c₀) := by congr 1; ring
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
        ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * P.x ^ (-c₀))) := by
    intro γ hγNZ
    have hγ : γ ∈ Gam P := by unfold GamNZ at hγNZ; exact (Finset.mem_filter.mp hγNZ).1
    have hwt : ‖wt P γ‖ ≤ Lam P := (norm_wt_le P hP hV hγ).trans hW
    have hSg : (Sg γ : ℝ) ≤ Lam P := by
      have := Sg_le_walk P hγ
      exact (by exact_mod_cast this : (Sg γ : ℝ) ≤ _).trans hSB
    have hκ := kappa_bounds γ
    have hEE : C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 *
        m ^ (-1 / 8 : ℝ) ≤ C₀ * Lam P ^ 5 * P.x ^ (-c₀) := by
      have h4 : (Sg γ : ℝ) ^ 4 ≤ Lam P ^ 5 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hSg 4).trans (pow_le_pow_right₀ hΛ1 (by norm_num))
      calc C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ)
          = (C₀ * (Sg γ : ℝ) ^ 4) * (((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ)) := by
            ring
        _ ≤ (C₀ * Lam P ^ 5) * P.x ^ (-c₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4 hC₀.le) hτm (by positivity) (by positivity)
        _ = C₀ * Lam P ^ 5 * P.x ^ (-c₀) := by ring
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
      (C₀ * Lam P ^ 5 * P.x ^ (-c₀)) (Lam P)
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
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * P.x ^ (-c₀))) :=
        Finset.sum_le_sum hterm
    _ = ((GamNZ P).card : ℝ) * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * P.x ^ (-c₀)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Lam P * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * P.x ^ (-c₀)))) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg hΛ0 hErr0)
    _ = Lam P * Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * P.x ^ (-c₀))) := by
        ring
    _ ≤ u ^ (-(2 * (RR P : ℝ)) * E) := hfin
    _ = 1 * u ^ (-(2 * (RR P : ℝ)) * E) := (one_mul _).symm

end KcShiftUnif.TransferU

open KcShiftTII KcShiftSharp in
theorem KcShiftUnif.minTransferShiftU : KcShiftUnif.MinTransferShiftUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hParU η ψ hη hψ
  obtain ⟨hPar, hβ0, hβ1, _, _⟩ := hParU
  have hPF := paramHypS_facts hPar
  obtain ⟨hθ0, hθ1, -, -, -, hι, hϱι, hϱ1, hδ0, hδ1, hC, hE, -, hF, hk, _, _⟩ := hPar
  obtain ⟨Cm, hCm, L₁, hmain⟩ := KcShiftUnif.TransferU.main_defU θ₂ ι ϱ δ k (Fpar C E ζ ζβ) hθ0 hθ1 hι
    hϱι hϱ1 hδ0 hk hF
  obtain ⟨L_β, hL_β⟩ := Filter.eventually_atTop.mp
    (KcShiftUnif.ev_mul_rpow_beta_add_one_le (α := 1) (c := 4) hβ0 hβ1 (by norm_num))
  set L₂ : ℝ := max L₁ L_β with hL₂
  refine ⟨15 + Cm, by positivity, max 3 (Real.exp L₂), le_max_left _ _, ?_⟩
  intro x hx N hN0 hNβ A₀ Eacc lam hfam M₁ M₂ Y D hMR h hh J R Msup hMs0 hbound
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : L₂ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact (le_max_right _ _).trans hx
  have hL1 : L₁ ≤ Real.log x := (le_max_left _ _).trans hlogx
  have hLβ : L_β ≤ Real.log x := (le_max_right _ _).trans hlogx
  have h4β : 4 * (Real.log x ^ β + 1) ≤ Real.log x := by
    simpa [Real.rpow_one] using hL_β (Real.log x) hLβ
  have hLN : 4 * ((N.natAbs : ℝ) + 1) ≤ Real.log x := by linarith
  have hNle : (N.natAbs : ℝ) ≤ Real.log x := by
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog1 : 1 ≤ Real.log x := by
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have hA0 : 0 < A₀ := hPF.2.2.2.2.1
  have hB0 : 2 ≤ B0parS δ C E ζ ζβ ι ϱ k := hPF.2.2.2.2.2.2.2.2.2.2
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
  set P : KcShiftSharp.MTS.Prm := ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, x, N, lam, M₁, M₂, Y, D, h⟩ with hPdef
  have hP : KcShiftSharp.MTS.Hyp P :=
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, hδ1, hA0, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hh, hx3, hN0,
      hNmark, hlam1, hfam.2.1, hfam.2.2, hM1, hM2, hNMN, hY1, hAY, hD1, hDhi⟩
  have hT := hmain P rfl rfl rfl rfl rfl hNle hP hL1
  have hMb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖KcShiftSharp.MTS.M_R P s t₀ r‖ ≤ Msup := hbound
  have hA := KcShiftSharp.MTS.norm_avgM_le P Msup hMs0 hMb
  have hL0 : 0 ≤ Real.log x ^ (-(2 * (R : ℝ)) * Eacc) :=
    Real.rpow_nonneg (by linarith) _
  have key : ‖KcShiftSharp.MTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ)‖ ≤
      (15 + Cm) * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc)) := by
    have h1 := norm_sub_norm_le (KcShiftSharp.MTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) *
      (P.N₀ : ℝ)) : ℂ)) (KcShiftSharp.MTS.avgM P)
    have hT' : ‖KcShiftSharp.MTS.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) -
        KcShiftSharp.MTS.avgM P‖ ≤ Cm * Real.log x ^ (-(2 * (R : ℝ)) * Eacc) := hT
    nlinarith
  rw [← KcShiftSharp.MTS.T_R_eq P] at key
  exact key
