import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.AllScales
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Prop92
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical KcSec10 KcSec10.Bil KcShift95.Reduction
noncomputable section

set_option maxHeartbeats 3000000 in
theorem localized_bilinear (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (hh : ∀ a, ‖h a‖ ≤ 1)
    (hadm : Adm k lam) (hk : 1 ≤ k)
    (hV : ∀ i : Fin k, 0 < ∑ p ∈ KcThm26.markSet H k lam i, (1:ℝ)/p)
    (hcap : ∀ a, KcThm26.InA H k lam a → a ≤ H)
    (hsmall : ∀ a, KcThm26.InA H k lam a → (a:ℝ) ≤ (H:ℝ)^((1:ℝ)/4))
    (hAY : ∀ Y, KcShiftTII.AY (H:ℝ) N k lam Y = KcThm26.AY H k lam Y)
    (hprod : ∀ m ∈ I₁, ∀ n ∈ I₂, m*n ≤ 4*H) (hNH : N.natAbs ≤ H)
    (x l X E d Cq : ℝ) (hl : 0 < l) (hlx : l ≤ x) (hN : |(N:ℝ)| ≤ x)
    (hlH : (H:ℝ)^((3:ℝ)/4) ≤ l) (hX : 0 < X) (hCq : 0 < Cq)
    (hL : 0 < Real.log (H:ℝ)) (hd : Real.log (H:ℝ)^(-(2*d))*x ≤ min 1 (l/X)*l)
    (hT : ∀ Y, ∀ a ∈ KcThm26.AY H k lam Y, (N:ℝ) ≤ (T a).1 ∧ (T a).2 ≤ x ∧ (T a).2-(T a).1=l)
    (sc : ℝ) (hsc : SigmaStarBd ⌊5*(H:ℝ)⌋₊ c sc)
    (hSq : ∀ Y, 1 ≤ Y → (KcThm26.AY H k lam Y).Nonempty → ∀ v : ℝ, 0 < v → v ≤ 1 →
      Real.log (H:ℝ)^(-(2*d)) ≤ v*min 1 (l/X) →
      ∀ U : Finset ℕ, (∀ a ∈ U, a ∈ KcThm26.AY H k lam Y → Wide.Born.nuY H (N:ℝ) k lam T Y a ≤ v) →
      QYc (H:ℝ) N k lam KcThm26.bump0
        (fun a n => ((KcSec10.W.setInd U a*KcSec10.W.cellInd T a n:ℝ):ℂ)) I₁ I₂ α β Y ≤
        Cq*KcThm26.Vmass H k lam^2*X*(Y:ℝ)*Real.log (H:ℝ)^(-E)*Real.sqrt (v*min 1 (l/X))) :
    ‖(1/(KcThm26.Vmass H k lam:ℂ))*cellBilinear H N k lam I₁ I₂ α β h c T‖ ≤
      (nScales H k lam:ℝ) * (432*Real.sqrt Cq*(x*l)^((1:ℝ)/4)*Real.sqrt X*
        (min 1 (l/X))^((1:ℝ)/4)*Real.log (H:ℝ)^(-E/2)*sc) := by
  let V := KcThm26.Vmass H k lam
  have hV0 : 0 < V := by unfold V KcThm26.Vmass; exact prod_pos fun i _ => hV i
  have hH : (0:ℝ) < H := by
    by_contra! hh
    have h0 : H=0 := by exact_mod_cast (Nat.cast_nonneg (α := ℝ) H).antisymm' hh
    simp [h0] at hL
  let Csq := 16*Cq*V^2
  let R := 108*Real.sqrt Csq*(x*l)^((1:ℝ)/4)*Real.sqrt X*
    (min 1 (l/X))^((1:ℝ)/4)*Real.log (H:ℝ)^(-E/2)*sc
  have hx : 0 ≤ x := hl.le.trans hlx
  have hR : 0 ≤ R := by have := hsc.1; unfold R; positivity
  have hbound : ∀ Y, 1 ≤ Y → (KcThm26.AY H k lam Y).Nonempty →
      ‖∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊, c q*SYc (H:ℝ) N k lam KcThm26.bump0
        (cellWeight h T) I₁ I₂ α β Y q‖ ≤ R := by
    intro Y hY hYA
    obtain ⟨a,ha⟩ := hYA
    have hYa : (Y:ℝ) ≤ (a:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp ha).1).1
    have hy := hYa.trans (hsmall a (mem_filter.mp ha).2)
    have hY0 : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hsr : Real.sqrt ((⌊5*(H:ℝ)⌋₊:ℕ):ℝ) ≤ 3*l/(Y:ℝ) := by
      apply (le_div_iff₀ hY0).mpr
      have ht : Real.sqrt ((⌊5*(H:ℝ)⌋₊:ℕ):ℝ) ≤ 3*Real.sqrt (H:ℝ) := by
        refine (Real.sqrt_le_sqrt (Nat.floor_le (by positivity))).trans ?_
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (5:ℝ))]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        simpa using (Real.sqrt_le_sqrt (show (5:ℝ) ≤ 3^2 by norm_num))
      calc _ ≤ (3*Real.sqrt (H:ℝ))*((H:ℝ)^((1:ℝ)/4)) :=
              mul_le_mul ht hy (Nat.cast_nonneg _) (by positivity)
        _ = 3*((H:ℝ)^((3:ℝ)/4)) := by
            rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hH]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlH (by norm_num)
    refine scale_bound_of_square H N k lam KcThm26.bump0 hadm hV I₁ I₂ α β h c hh x l X E d Csq
      hl hlx hN hX (by unfold Csq; positivity) hL hd T Y hY (hT Y) (hAY Y) hsr sc hsc ?_
    intro v hv hv1 hdv g hg hsup
    let U₀ := (KcThm26.AY H k lam Y).filter (fun a => Wide.Born.nuY H (N:ℝ) k lam T Y a ≤ v)
    let g' := fun a => if a ∈ KcThm26.AY H k lam Y then g a else 0
    have hgg : QYc (H:ℝ) N k lam KcThm26.bump0 (cellWeight g T) I₁ I₂ α β Y =
        QYc (H:ℝ) N k lam KcThm26.bump0 (cellWeight g' T) I₁ I₂ α β Y := by
      unfold QYc
      refine sum_congr rfl fun q _ => ?_
      apply congrArg (fun z : ℂ => ‖z‖^2)
      unfold SYc
      rw [hAY]
      refine sum_congr rfl fun a ha => ?_
      simp only [cellWeight,g',if_pos ha]
    have hg' : ∀ a, ‖g' a‖ ≤ 1 := by intro a; unfold g'; split_ifs <;> simp_all
    have hs' : ∀ a, a ∉ U₀ → g' a=0 := by
      intro a hu
      unfold g'
      by_cases ha : a ∈ KcThm26.AY H k lam Y
      · rw [if_pos ha]
        exact hsup a ha (lt_of_not_ge (fun hv => hu (mem_filter.mpr ⟨ha,hv⟩)))
      · rw [if_neg ha]
    have hBd := weighted_square (H:ℝ) N k lam KcThm26.bump0 I₁ I₂ α β g' T Y U₀ _
      hg' hs' (fun U hsub => hSq Y hY ⟨a,ha⟩ v hv hv1 hdv U
        (fun a ha _ => (mem_filter.mp (hsub ha)).2))
    rw [hgg]
    exact hBd.trans_eq (by unfold Csq V; ring)
  have h := all_scales_cell_bound H N k lam I₁ I₂ α β h c T hadm hk hcap hAY hprod hNH R hR hbound
  have hVc : ‖(1:ℂ)/(V:ℂ)‖ = 1/V := by rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV0]
  change ‖(1/(V:ℂ))*_‖ ≤ _
  rw [norm_mul,hVc]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  have hCs : Real.sqrt Csq = 4*Real.sqrt Cq*V := by
    unfold Csq
    rw [Real.sqrt_mul (by positivity : 0 ≤ 16*Cq), Real.sqrt_sq hV0.le, Real.sqrt_mul (by norm_num : 0 ≤ (16:ℝ))]
    norm_num
  unfold R
  rw [hCs]
  field_simp [hV0.ne']
  ring
end
end KcShift95.Bilinear
