import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.RowExcision
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Model
namespace KcShift95.Transfer
open scoped BigOperators
open Finset Classical
noncomputable section

lemma sqrthyp (L d v : ℝ) (hL : 0 < L) (hv : L^(-(2*d)) ≤ v) :
    0 < Real.sqrt v ∧ L^(-d) ≤ Real.sqrt v := by
  have hpos := (Real.rpow_pos_of_pos hL (-(2*d))).trans_le hv
  refine ⟨Real.sqrt_pos.mpr hpos,?_⟩
  have he : L^(-(2*d)) = (L^(-d))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hh := Real.sqrt_le_sqrt hv
  rwa [he,Real.sqrt_sq (Real.rpow_nonneg hL.le _)] at hh

theorem scale_actual (P : PrmW) (hP : HypW P)
    {C E ζ ζβ B₀ d₁ u C₂ C₄ : ℝ} {a b c d : ℕ} {α β : ℕ → ℂ}
    (hζ : 0 < ζ) (hζ1 : ζ < 1) (hζβ : ζβ = 0 ∨ ζβ = ζ)
    (hψ : ∀ r, P.ψ (-r) = P.ψ r)
    (hB0 : 0 < B₀) (hF : KcThm26.Family P.H P.k P.lam B₀ P.θ₂)
    (hθζ : 2*(Lg P)^P.θ₂ < (Lg P)^ζ)
    (hL26 : 26*(Lg P)^ζ ≤ P.δ*Lg P)
    (hNz : (P.N.natAbs : ℝ) < Real.exp ((Lg P)^ζ))
    (hMa : P.M ≤ a) (hb : b ≤ 2*P.M) (hMc : P.N₀ ≤ c) (hd : d ≤ 2*P.N₀)
    (hCo : KcShiftTII.Coeffs (P.H:ℝ) P.N C ζ ζβ a b c d α β)
    (hlog4Y : Real.log ((4*P.Y : ℕ) : ℝ) ≤ 3*(P.k : ℝ)*(Lg P)^P.θ₂)
    (h2Rθ : (Lg P)^(P.θ₂+P.ι) ≤ 2*(RR P:ℝ))
    (h2Rϱ : (Lg P)^P.ϱ ≤ 2*(RR P:ℝ))
    (hu : 0 < u) (hud : (Lg P)^(-d₁) ≤ u) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (htrans : ‖T_RW P / (((P.D : ℝ) * P.Y * P.M * P.N₀) : ℂ) - avgMW P‖ ≤
      C₂ * (Lg P) ^ (-(2 * (RR P : ℝ)) * ((E + 4 * C - ζ - ζβ) + d₁)))
    (hmodel : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_RW P s t r‖ ≤ C₄ * ((Lg P) ^ (-(E + 4 * C - ζ - ζβ)) * u) ^ (2 * RR P)) :
    ‖((Vp P ^ 2 / (P.D : ℝ) : ℝ) : ℂ) *
      pairing P (KcShiftTII.fD (P.H : ℝ) ζ a b c d (fun m => star (α m)) β)‖ ≤
      (9 * (2 ^ 23 * 2 * Real.exp (9 * (P.k : ℝ)) * ((C₂ + 15 * C₄) + 1) * Real.exp (2 / P.ϱ))) *
        Vp P ^ 2 * ((P.M : ℝ) * P.N₀) * (P.Y : ℝ) * ((Lg P) ^ (-E) * u) *
        scaleMass P b ^ (1 - 1 / (2 * (RR P : ℝ))) := by
  have hH3 : 3 ≤ P.H := by have := hP.hH; omega
  have hH1 : (1:ℝ) ≤ P.H := by exact_mod_cast (by omega : 1 ≤ P.H)
  have hLd : 1 ≤ Lg P := (Lg_pos P hP).le
  have hM : 1 ≤ P.M := by exact_mod_cast (Real.one_le_rpow hH1 hP.hδ0.le).trans hP.hM
  have hN : 1 ≤ P.N₀ := by exact_mod_cast (Real.one_le_rpow hH1 hP.hδ0.le).trans hP.hN
  have hJ : 1 ≤ JJ P := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hLd hP.hι.le)
  have hdisj : ∀ i j : Fin P.k, i ≠ j → Disjoint (KcThm26.markSet P.H P.k P.lam i)
      (KcThm26.markSet P.H P.k P.lam j) :=
    fun i j hij => KcThm26.MinRed.markSet_disjoint hF hB0 hH3 hij
  have hlam : 0 < P.lam 1 := (mul_pos hB0 (Real.log_pos (Lg_pos P hP))).trans_le hF.1
  have hle : ∀ i : Fin P.k, P.lam 1 ≤ P.lam ((i:ℕ)+1) :=
    fun i => KcThm26.MinRed.lam_one_le hF hB0 hH3 _ (by omega) (by omega)
  have hz : ∀ i : Fin P.k, ∀ p ∈ KcThm26.markSet P.H P.k P.lam i, (p:ℝ) < Real.exp ((Lg P)^ζ) := by
    intro i p hp
    have hp' := (Finset.mem_filter.mp hp).2.2.2.2
    have hli := KcThm26.MinRed.lam_mono hF hB0 hH3 ((i:ℕ)+1) P.k (by omega) (by omega) le_rfl
    have hkθ : P.lam P.k ≤ (Lg P)^P.θ₂ := hF.2.1
    exact hp'.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  let f := KcShiftTII.fD (P.H : ℝ) ζ a b c d (fun m => star (α m)) β
  have huq : ∀ g, ∀ v ∈ S_fiber P g, f v ≠ 0 → ∀ v' ∈ S_fiber P g, v'.1 = v.1 → v' = v :=
    fun g v hv hf v' hv' he => state_unique hP.hk hdisj hlam hle hz hv hf hv' he
  exact scale_localized P hP f hζ hζ1 hζβ hψ (endpoint_bound P hP hCo) huq hM hN hJ
    (scaleMass_nonneg P b) hlog4Y h2Rθ h2Rϱ
    (endpoint_mass P hP hζ hζβ hL26 hMa hb hMc hd hCo hdisj hlam hle hNz)
    hu hud hC₂ hC₄ htrans hmodel

end
end KcShift95.Transfer
