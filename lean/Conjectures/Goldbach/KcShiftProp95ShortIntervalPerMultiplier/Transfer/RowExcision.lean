import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.GoodBridge
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Scale
namespace KcShift95.Transfer
open scoped BigOperators
open Finset Classical
noncomputable section

lemma endpoint_bound (P : PrmW) (hP : HypW P) {C ζ ζβ : ℝ} {a b c d : ℕ} {α β : ℕ → ℂ}
    (hCo : KcShiftTII.Coeffs (P.H : ℝ) P.N C ζ ζβ a b c d α β) (u : (ℕ × ℕ) × ℕ) :
    ‖KcShiftTII.fD (P.H : ℝ) ζ a b c d (fun m => star (α m)) β u‖ ≤ (Lg P)^(2*C) := by
  have hL : 0 < Lg P := zero_lt_one.trans (Lg_pos P hP)
  unfold KcShiftTII.fD
  split_ifs
  · rw [norm_mul,norm_star]
    calc ‖α (u.1.1/u.2)‖*‖β u.1.2‖ ≤ (Lg P)^C*(Lg P)^C :=
          mul_le_mul (hCo.1 _) (hCo.2.1 _) (norm_nonneg _) (by positivity)
        _ = (Lg P)^(2*C) := by rw [← Real.rpow_add hL]; congr 1; ring
  · rw [norm_zero]; positivity

theorem excision_rows (P : PrmW) (hP : HypW P) (h : SameMarks P)
    (hprod : ∀ I : Finset (Fin P.k), ∀ n : ℕ, isProdOn P I n → n ≤ P.H)
    (hg1 : P.g₁ = 1/5) (hg2 : P.g₂ = 7/10)
    (hψ : ∀ r, P.ψ (-r) = P.ψ r)
    {C ζ ζβ : ℝ} {a b c d : ℕ} {α β : ℕ → ℂ}
    (hCo : KcShiftTII.Coeffs (P.H : ℝ) P.N C ζ ζβ a b c d α β) {Bg Be : ℝ}
    (hG : KcShift95.Reduction.badRowSum (P.H : ℝ) P.N P.k P.lam P.η P.ψ P.A₀ ζ P.ι C
      P.M P.N₀ a b c d P.Y P.D ≤ Bg)
    (hE : 2*((Lg P)^C*(Lg P)^C)^2 * rowMass P (eWeight P) ≤ Be) :
    ‖KcShift95.Reduction.pairTDw (P.H : ℝ) P.N P.k P.lam P.η P.ψ P.A₀ ζ P.ι
      (KcSec10.W.cellTW P.U P.T) P.M P.N₀ a b c d P.Y α β P.D -
      pairing P (KcShiftTII.fD (P.H : ℝ) ζ a b c d (fun m => star (α m)) β)‖ ≤ Bg+Be := by
  let f := KcShiftTII.fD (P.H : ℝ) ζ a b c d (fun m => star (α m)) β
  have hL : 0 < Lg P := zero_lt_one.trans (Lg_pos P hP)
  have hF : 0 ≤ (Lg P)^(2*C) := Real.rpow_nonneg hL.le _
  have hrr : (Lg P)^(2*C) = (Lg P)^C*(Lg P)^C := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have hc : ∀ g u, f u ≠ 0 →
      ¬ (goodState P u.2 (r_fib P g u.1) ∧ P.ext u.2 (r2_fib P g u.1)) →
      1 ≤ gWeight P ζ a b c d g u + eWeight P g u := by
    intro g u hne hc
    have hs : (u.1.1/u.2) ∈ (Ioc a b).filter (fun m => m=1 ∨ Real.exp ((Lg P)^ζ) < (m.minFac : ℝ)) ∧
        u.1.2 ∈ Ioc c d := by
      unfold f KcShiftTII.fD at hne
      split_ifs at hne with hs
      · exact hs
      · exact absurd rfl hne
    push Not at hc
    by_cases he : P.ext u.2 (r2_fib P g u.1)
    · have hg : ¬goodState P u.2 (r_fib P g u.1) := fun hg => hc hg he
      rw [gWeight,eWeight,if_pos (And.intro hs hg),if_neg (not_not.mpr he),add_zero]
    · have hn : 0 ≤ gWeight P ζ a b c d g u := by unfold gWeight; split_ifs <;> norm_num
      rw [eWeight,if_pos he]
      linarith
  have hh := weighted_excision P hψ f _ hF (endpoint_bound P hP hCo) (gWeight P ζ a b c d) (eWeight P)
    (fun g u => by unfold gWeight; split_ifs <;> norm_num)
    (fun g u => by unfold eWeight; split_ifs <;> norm_num) hc
  rw [hrr,rowG_eq P h (by have := hP.hH; omega) hprod hg1 hg2] at hh
  rw [← fD_pair_eq P h]
  exact hh.trans (add_le_add hG hE)

end
end KcShift95.Transfer
