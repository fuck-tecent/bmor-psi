import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Localized
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Twist
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical KcSec10 KcSec10.Bil KcShiftTII KcShift95.Transfer
noncomputable section
set_option maxHeartbeats 2200000 in

theorem mark_setup (H : ℕ) (N : ℤ) (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ) (B θ : ℝ)
    (hH : 4 ≤ H) (hB : 2 ≤ B) (hθ : θ < 1/2) (h20 : Real.exp 20 ≤ Real.log (H:ℝ))
    (hF : KcThm26.Family H k lam B θ) (hNlog : (N.natAbs:ℝ) < Real.log (H:ℝ))
    (hPow : ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ H)
    (hsmall : 2*(k:ℝ)*Real.log (H:ℝ)^θ ≤ (Real.log (H:ℝ))/4) :
    KcSec10.Bil.Adm k lam ∧ KcShiftTII.F.Adm k lam ∧
    (∀ i : Fin k, 0 < ∑ p ∈ KcThm26.markSet H k lam i, (1:ℝ)/p) ∧
    (∀ a : ℕ, KcThm26.InA H k lam a → (a:ℝ) ≤ (H:ℝ)^((1:ℝ)/4)) ∧
    (∀ a : ℕ, KcThm26.InA H k lam a → a ≤ H) ∧
    (∀ Y : ℕ, KcShiftTII.AY (H:ℝ) N k lam Y = KcThm26.AY H k lam Y) ∧
    KcShiftTII.Aset (H:ℝ) N k lam = KcThm114.Aset H k lam ∧
    KcShiftTII.Vmass (H:ℝ) N k lam = KcThm26.Vmass H k lam := by
  obtain ⟨hMarks,_,_,hHi⟩ := mark_legacy H N k lam B θ hN hH h20 hB hθ hF hPow hNlog
  have hB0 : 0 < B := by linarith
  obtain ⟨h40,hk1,hSub⟩ := KcThm26.MinRed.family_large hF hB hθ h20
  obtain ⟨hVi,_,_⟩ := KcThm26.MinRed.Vi_bounds hF hB0 hH h40 hk1 hSub
  have hadm : KcSec10.Bil.Adm k lam := ⟨by linarith,hF.2.2⟩
  have hadm' : KcShiftTII.F.Adm k lam := ⟨by linarith,hF.2.2⟩
  have hV : ∀ i : Fin k, 0 < ∑ p ∈ KcThm26.markSet H k lam i, (1:ℝ)/p :=
    fun i => (by norm_num : (0:ℝ)<1/30).trans_le (hVi i).1
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hH0 : (0:ℝ) < H := zero_lt_one.trans_le hH1
  have hSm : ∀ a : ℕ, KcThm26.InA H k lam a → (a:ℝ) ≤ (H:ℝ)^((1:ℝ)/4) := by
    intro a ha
    apply (KcSec10.Bil.le_exp_Lam hadm ha).trans
    rw [Real.rpow_def_of_pos hH0]
    apply Real.exp_le_exp.mpr
    have he : ∑ i : Fin k, lam ((i:ℕ)+1) ≤ (k:ℝ)*Real.log (H:ℝ)^θ := by
      calc ∑ i : Fin k, lam ((i:ℕ)+1) ≤ ∑ _i : Fin k, Real.log (H:ℝ)^θ :=
            sum_le_sum (fun i _ => hHi i)
        _ = _ := by simp
    linarith
  have hcap : ∀ a : ℕ, KcThm26.InA H k lam a → a ≤ H := by
    intro a ha
    have he := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1:ℝ)/4 ≤ 1)
    rw [Real.rpow_one] at he
    exact_mod_cast (hSm a ha).trans he
  have hIn : KcShiftTII.InA (H:ℝ) N k lam = KcThm26.InA H k lam := by
    funext a
    unfold KcShiftTII.InA KcThm26.InA
    rw [funext hMarks]
  have hBd : H ≤ ⌊5*(H:ℝ)⌋₊+N.natAbs := by
    have h : H ≤ ⌊5*(H:ℝ)⌋₊ := Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) H])
    omega
  refine ⟨hadm,hadm',hV,hSm,hcap,?_,?_,?_⟩
  · intro Y
    unfold KcShiftTII.AY KcThm26.AY
    rw [hIn]
  · ext a
    simp only [KcShiftTII.Aset,KcThm114.Aset,Finset.mem_filter,Finset.mem_Icc,hIn]
    exact ⟨fun ⟨⟨ha,_⟩,hi⟩ => ⟨⟨ha,hcap a hi⟩,hi⟩,
      fun ⟨⟨ha,hcap⟩,hi⟩ => ⟨⟨ha,hcap.trans hBd⟩,hi⟩⟩
  · unfold KcShiftTII.Vmass KcThm26.Vmass
    rw [funext hMarks]

end
end KcShift95.Bilinear
