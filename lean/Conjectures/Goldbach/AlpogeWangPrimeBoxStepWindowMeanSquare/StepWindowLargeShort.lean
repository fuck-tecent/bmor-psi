import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowResidualData
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowActualBV
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowActualCharacters
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowActualRough
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowFinalShort
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowNumericalBudget

open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace StepWindowLargeShort

open StepWindowResidualData StepWindowRawData StepWindowModelProfile StepWindowActualBV StepWindowActualCharacters
  StepWindowActualRough StepWindowFinalShort StepWindowNumericalBudget
  StepWindowWindowTiling StepWindowSparseMasks
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem model_control (k X Z : ℕ) (l u : Fin (k+1) → ℝ)
    (w : ℝ → ℝ) (hX : 64 ≤ X) (hZ : 2 ≤ Z) (hzx : (Z : ℝ) ≤ (X : ℝ)/8)
    (hbox : ∀ i, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 2)
    (h1 : k=0 → ∀ i, l i=0 ∧ u i=2)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X)
    (hLip : ∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|) :
    let lp := fun i => Real.exp (l i*Real.log (X : ℝ))
    let up := fun i => Real.exp (u i*Real.log (X : ℝ))
    let ρ := modelR (k+1) X Z (by omega) lp up w hsup
    (∀ n : ℤ, |ρ n| ≤ modelBud1 k*(ell X)^(k+1)) ∧
    (∑' n : ℤ, |ρ (n+1)-ρ n|) ≤ modelBud2 k*(ell X)^(k+1) := by
  intro lp up ρ
  obtain ⟨f,hc,hb,hs,hm⟩ := density_profile k X Z l u hX hZ hzx hbox h1
  let B := valBudget k X
  let D := stepBudget k X
  let κ := normalizer (k+1) X
  let L := ell X
  have hx : 2≤X := by omega
  have hL : 0 ≤ L := (zero_le_one : (0:ℝ)≤1).trans (ell_one X hx)
  have hLog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hκ : 0 ≤ κ := div_nonneg hLog (Nat.cast_nonneg _)
  have hκ' : κ ≤ L := (div_le_self hLog (by exact_mod_cast Nat.factorial_pos (k+1))).trans (log_le_ell X hx)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hsize : 0 ≤ logSize X := (zero_le_one : (0:ℝ)≤1).trans (le_max_left ..)
  have hB : 0 ≤ B := by dsimp [B,valBudget]; positivity
  have hD : 0 ≤ D := by dsimp [D,stepBudget]; positivity
  have hCoef := locally_smooth_weighted_model Z X lp up w f hX hw hsup hLip B D hB hD hc hb hs hm
  obtain ⟨hp1,hp2⟩ := profile_le k X hx
  refine ⟨fun n => (hCoef.1 n).trans ?_,hCoef.2.trans ?_⟩
  · calc
      κ*B ≤ L*(modelBud1 k*L^k) := mul_le_mul hκ' hp1 hB hL
      _ = _ := by rw [pow_succ]; ring
  · calc
      κ*(2*D+2000*B) ≤ L*(modelBud2 k*L^k) := mul_le_mul hκ' hp2 (by positivity) hL
      _ = _ := by rw [pow_succ]; ring

set_option maxHeartbeats 4000000 in
theorem large_short (hGRH : StepWindowPrimeBlock.GRH) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (X d H : ℕ) (t : ℝ) (l u : Fin (k+1) → ℝ) (w : ℝ → ℝ)
        (hX : 64 ≤ X), 0<d → 0<H → d*H≤X/32 →
        1/15 < t → t < 1/6 →
        (∀ i, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 2) →
        (k=0 → ∀ i, l i=0 ∧ u i=2) →
        (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
        ∀ (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X),
        (∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|) →
        let Z := cutoff X t
        let lp := fun i => Real.exp (l i*Real.log (X : ℝ))
        let up := fun i => Real.exp (u i*Real.log (X : ℝ))
        energy (residual (k+1) X Z d (by omega) lp up w hsup) d H ≤
          C*(X : ℝ)*(ell X)^(8*(k+1)+3)*((H : ℝ)+(H : ℝ)^2/(Z : ℝ)) := by
  classical
  intro k
  obtain ⟨C,hC,hChars⟩ := characters hGRH k
  let r := totientBudget
  let T := modelBud2 k
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hr : 0 ≤ r := by dsimp [r,totientBudget]; positivity
  have hT : 0 ≤ T := by dsimp [T,modelBud2]; positivity
  refine ⟨8*C*(1+r)+8*r*T^2+38, by positivity,?_⟩
  intro X d H t l u w hX hd hH hdH ht ht' hbox h1 hw hsup hLip Z lp up
  letI : NeZero d := ⟨hd.ne'⟩
  have hx : 2≤X := by omega
  have hxR : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have hXR : (64 : ℝ) ≤ X := by exact_mod_cast hX
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have ht0 : 0<t := by linarith
  obtain ⟨hZ,hpow⟩ := cutoff_lower X t hx ht0
  have hZr : (2 : ℝ)≤Z := by exact_mod_cast hZ
  have hZr0 : (0 : ℝ)< Z := by linarith
  have hzX := cutoff_upper X t hX ht'.le
  have hdH' : d*H ≤ X := hdH.trans (Nat.div_le_self X _)
  have hdX : d ≤ X := le_trans (Nat.le_mul_of_pos_right d hH) hdH'
  have hZX : Z ≤ X := by exact_mod_cast (show (Z : ℝ) ≤ (X : ℝ) from by linarith)
  let ρ := modelR (k+1) X Z hx lp up w hsup
  let v := rawV (k+1) X Z hx lp up w hsup
  let L := ell X
  let A := C*(X : ℝ)*L^(8*(k+1)+2)
  let V := ∑' n : ℤ, |ρ (n+1)-ρ n|
  let E₁ := A*((d*H : ℕ) : ℝ)
  let E₂ := A*((d*H : ℕ) : ℝ)^2/(Z : ℝ)
  have hv (χ : DirichletCharacter ℂ d) :
      (∑' s : ℤ,
      ‖(∑ j ∈ Finset.range (d*H), χ ((s+(j : ℤ) : ℤ) : ZMod d)*(v (s+(j : ℤ)) : ℂ)) -
        (if χ = 1 then (∑ j ∈ Finset.range (d*H), (ρ (s+(j : ℤ)) : ℂ)) else 0)‖^2) ≤
      E₁+(if χ=1 then E₂ else 0) := by
    have hh := hChars d X Z (d*H) χ lp up w hX hZ hZX hdX hdH hw hsup hLip
    by_cases hc : χ=1
    · simp only [ite_eq_left hc] at hh ⊢
      refine hh.trans_eq ?_
      dsimp only [E₁,E₂,A,L,ell]
      ring
    · simp only [ite_eq_right hc] at hh ⊢
      refine hh.trans_eq ?_
      dsimp only [E₁,E₂,A,L,ell]
      ring
  have hModel := model_control k X Z l u w hX hZ hzX hbox h1 hw hsup hLip
  obtain ⟨hbv,hsq,hnu,hS₁,hS₂⟩ := masks_data Z X d lp up t w hx hZ hd hdX ht0 hpow hw hsup
  have hvR (n : ℤ) : |v n| ≤ L := by
    have h := hbv n
    have h' : |v n| ≤ Real.log (X : ℝ) := by
      simpa only [v,rawV,castComplex_apply,Complex.norm_real,Real.norm_eq_abs] using h
    exact h'.trans (log_le_ell X hx)
  have huv :=
    principal_gain d H v ρ (squares X Z) (nonunits X Z d) L E₁ E₂
      ((zero_le_one : (0 : ℝ)≤1).trans (ell_one X hx)) hvR
      (fun n h hn=> hsq n h (Complex.ofReal_ne_zero.mpr hn))
      (fun n h hn=> hnu n h (Complex.ofReal_ne_zero.mpr hn)) (by
        intro χ
        have hh := hv χ
        by_cases hc : χ=1
        · simpa only [ite_eq_left hc] using hh
        · simpa only [ite_eq_right hc] using hh)
  have hS₁' : ((squares X Z).card : ℝ) ≤ 2*(X : ℝ)/(Z : ℝ) := hS₁.trans (by
    apply (div_le_div_iff₀ (by linarith) hZr0).mpr
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ X by linarith) (show 0≤(Z:ℝ)-2 by linarith)])
  have hS₂' : ((nonunits X Z d).card : ℝ) ≤ 15*(X : ℝ)/(Z : ℝ) := hS₂.trans (by
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ hZr0.le
    apply (div_le_iff₀ ht0).mpr
    nlinarith only [mul_nonneg (show (0:ℝ)≤X by linarith) (show 0≤15*t-1 by linarith)])
  refine huv.trans ?_
  dsimp only [E₁,E₂,A]
  push_cast
  exact absorb_short k X Z d H d.totient C T r L (squares X Z).card (nonunits X Z d).card V
    (by linarith) hZr0 d0 hH1 hφ hC.le hT hr (ell_one X hx)
    (tsum_nonneg fun _ => abs_nonneg _)
    (by exact_mod_cast hdH') (totient_le d X hx hd hdX)
    hModel.2 hS₁' hS₂'

end StepWindowLargeShort
end
