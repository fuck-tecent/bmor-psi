import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.FixedBridge
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.BadFixed
namespace KcShift95.Transfer
open scoped BigOperators
open Classical Finset
noncomputable section

lemma products_fit (P : PrmW)
    (hLam0 : ∀ i : Fin P.k, 0 ≤ P.lam ((i : ℕ)+1))
    (hLam : ∑ i : Fin P.k, 2*P.lam ((i : ℕ)+1) ≤ Lg P)
    (hH : 0 < P.H) (I : Finset (Fin P.k)) (n : ℕ)
    (h : isProdOn P I n) : n ≤ P.H := by
  obtain ⟨f,hf,rfl⟩ := h
  have ht : Real.exp (Lg P) = (P.H : ℝ) := Real.exp_log (by exact_mod_cast hH)
  have hprod : ((∏ i ∈ I, f i : ℕ) : ℝ) ≤ (P.H : ℝ) := by
    push_cast
    calc ∏ i ∈ I, (f i : ℝ) ≤ ∏ i ∈ I, Real.exp (2 * P.lam ((i : ℕ) + 1)) := by
            apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
            intro i hi
            have hh := (mem_filter.mp (hf i hi)).2
            exact hh.2.2.2
      _ = Real.exp (∑ i ∈ I, 2 * P.lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ i : Fin P.k, 2 * P.lam ((i : ℕ) + 1)) := by
            apply Real.exp_le_exp.mpr
            exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => by linarith [hLam0 i])
      _ ≤ Real.exp (Lg P) := Real.exp_le_exp.mpr hLam
      _ = _ := ht
  exact_mod_cast hprod

lemma good_iff_fixed (P : PrmW) (h : SameMarks P) (hH : 1 ≤ P.H)
    (hprod : ∀ I : Finset (Fin P.k), ∀ n : ℕ, isProdOn P I n → n ≤ P.H)
    (hg1 : P.g₁ = 1/5) (hg2 : P.g₂ = 7/10) (c : ℕ) (r : ℝ) :
    goodState P c r ↔ KcShiftTII.goodState (P.H : ℝ) P.N P.k P.lam P.D P.Y c r := by
  simp only [goodState,KcShiftTII.goodState,hg1,hg2,population_eq P h,
    prodwindow_eq P h hH hprod,V_i,marks_fun P h,ChowlaMT.distInt,KcShiftTII.distInt,neg_div]
  apply Iff.of_eq
  congr 35

def gWeight (P : PrmW) (ζ : ℝ) (a b c d g : ℕ) (u : (ℕ × ℕ) × ℕ) : ℝ :=
  if ((u.1.1/u.2) ∈ (Ioc a b).filter (fun m => m=1 ∨ Real.exp ((Lg P)^ζ) < (m.minFac : ℝ)) ∧
      u.1.2 ∈ Ioc c d) ∧ ¬ goodState P u.2 (r_fib P g u.1) then 1 else 0

def eWeight (P : PrmW) (g : ℕ) (u : (ℕ × ℕ) × ℕ) : ℝ :=
  if ¬ P.ext u.2 (r2_fib P g u.1) then 1 else 0

lemma rowG_eq (P : PrmW) (h : SameMarks P) (hH : 1 ≤ P.H)
    (hprod : ∀ I : Finset (Fin P.k), ∀ n : ℕ, isProdOn P I n → n ≤ P.H)
    (hg1 : P.g₁ = 1/5) (hg2 : P.g₂ = 7/10) (ζ C : ℝ) (a b c d : ℕ) :
    2*((Lg P)^C*(Lg P)^C)^2 * rowMass P (gWeight P ζ a b c d) =
    KcShift95.Reduction.badRowSum (P.H : ℝ) P.N P.k P.lam P.η P.ψ P.A₀ ζ P.ι C
      P.M P.N₀ a b c d P.Y P.D := by
  have hr : r_fib P = KcShiftTII.rFib P.N := rfl
  simp only [rowMass,gWeight,KcShift95.Reduction.badRowSum,KcShift95.Reduction.badRowWeight,
    kappa_eq P h,state_eq P h,KT0_eq P h,good_iff_fixed P h hH hprod hg1 hg2,hr,Lg]
  congr 2

lemma labelWindow_eq (P : PrmW) (h : SameMarks P) (b : ℕ) :
    labelWindow P b =
    KcShiftTII.C2Red.CsetD (P.H : ℝ) P.N P.k P.lam (KcShiftTII.Jpar (P.H : ℝ) P.ι) P.D P.Y P.M b := by
  unfold labelWindow KcShiftTII.C2Red.CsetD
  exact filter_congr (fun _ _ => and_congr (prodcard_iff P h _ _) Iff.rfl)

lemma scaleMass_eq (P : PrmW) (h : SameMarks P) (b : ℕ) :
    scaleMass P b =
    KcShiftTII.kappaJ (P.H : ℝ) P.N P.k P.lam (KcShiftTII.Jpar (P.H : ℝ) P.ι) *
      ((KcShiftTII.C2Red.CsetD (P.H : ℝ) P.N P.k P.lam (KcShiftTII.Jpar (P.H : ℝ) P.ι) P.D P.Y P.M b).card : ℝ) /
      ((P.D : ℝ)*(P.Y : ℝ)) := by
  simp only [scaleMass,kappa_eq P h,labelWindow_eq P h]

end
end KcShift95.Transfer
