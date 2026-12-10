import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertCrossRectangle
import Mathlib.MeasureTheory.Integral.Prod

namespace RivatSargos2001

open MeasureTheory Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section

private theorem continuous_rectangle_swap (G : ℝ × ℝ → ℝ) (hG : Continuous G)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x : ℝ in a..b, ∫ y : ℝ in c..d, G (x,y)) =
      ∫ y : ℝ in c..d, ∫ x : ℝ in a..b, G (x,y) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have hc : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  exact (hG.continuousOn.integrableOn_compact (μ := volume.prod volume) hc).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Cover by at most Q squared rectangles. The final x interval can protrude
    to the right. Every y centre stays inside the original closed interval. -/
theorem rs_rectangle_mesh (G : ℝ × ℝ → ℝ) (hG : Continuous G) (hpos : ∀ p, 0 ≤ G p)
    {a span Y L B : ℝ} {Q : ℕ} (hQ : 0 < Q) (hs : 0 ≤ span)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hx : span ≤ Q) (hy : 2*Y ≤ (Q:ℝ)*L)
    (hbox : ∀ c ≥ a, ∀ d : ℝ, |d| ≤ Y →
      (∫ y : ℝ in d-L..d+L, ∫ u : ℝ in 0..1, G (c+u,y)) ≤ B) :
    (∫ x : ℝ in a..a+span, ∫ y : ℝ in -Y..Y, G (x,y)) ≤ (Q:ℝ)^2*B := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  let Ynode (j : ℕ) := -Y+(j:ℝ)*(2*Y/(Q:ℝ))
  have step0 : 0 ≤ 2*Y/(Q:ℝ) := by positivity
  have steple : 2*Y/(Q:ℝ) ≤ L := (div_le_iff₀ hQr).mpr (by simpa only [mul_comm L] using hy)
  have endY : Ynode Q=Y := by dsimp [Ynode]; field_simp; ring
  have yp (j : ℕ) : Ynode (j+1)=Ynode j+2*Y/(Q:ℝ) := by dsimp [Ynode]; push_cast; ring
  have hF := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun x y : ℝ => G (x,y)) hG (-Y) Y
  let F (x : ℝ) := ∫ y : ℝ in -Y..Y, G (x,y)
  have hFpos : ∀ x, 0 ≤ F x := fun _ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => hpos _)
  have col (c : ℝ) (hc : a ≤ c) : (∫ x : ℝ in c..c+1, F x) ≤ Q*B := by
    change (∫ x : ℝ in c..c+1, ∫ y : ℝ in -Y..Y, G (x,y)) ≤ _
    rw [continuous_rectangle_swap G hG (by linarith) (by linarith)]
    let V (y : ℝ) := ∫ x : ℝ in c..c+1, G (x,y)
    have hV : Continuous V := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun y x : ℝ => G (x,y)) (hG.comp continuous_swap) _ _
    have hVp : ∀ y, 0 ≤ V y := fun y => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => hpos _)
    have partition := intervalIntegral.sum_integral_adjacent_intervals (n := Q) (a := Ynode)
      (fun j _ => hV.intervalIntegrable (μ := volume) (Ynode j) (Ynode (j+1)))
    have yzero : Ynode 0 = -Y := by simp [Ynode]
    rw [yzero,endY] at partition
    change (∫ y : ℝ in -Y..Y, V y) ≤ _
    rw [← partition]
    calc
      _ ≤ ∑ _j ∈ range Q, B := by
        apply sum_le_sum
        intro j hj
        let d := Ynode j
        have hjQ : (j:ℝ) ≤ Q := by exact_mod_cast (mem_range.mp hj).le
        have hd : |d| ≤ Y := by
          dsimp only [d,Ynode]
          apply abs_le.mpr
          have htop := mul_le_mul_of_nonneg_right hjQ step0
          have he : (Q:ℝ)*(2*Y/(Q:ℝ))=2*Y := by field_simp
          rw [he] at htop
          constructor <;> linarith only [htop,mul_nonneg (Nat.cast_nonneg j) step0]
        calc
          _ ≤ ∫ y : ℝ in d-L..d+L, V y := by
            rw [yp]
            apply intervalIntegral.integral_mono_interval (by dsimp [d]; linarith)
              (by linarith) (by dsimp [d]; linarith) (Filter.Eventually.of_forall hVp) (hV.intervalIntegrable _ _)
          _ ≤ B := by
            have he (y : ℝ) : (∫ u : ℝ in 0..1, G (c+u,y)) = V y := by
              simpa only [V,add_zero] using
                (intervalIntegral.integral_comp_add_left (fun x : ℝ => G (x,y)) c (a := 0) (b := 1))
            have hh := hbox c hc d hd
            simp_rw [he] at hh
            exact hh
      _ = _ := by simp
  have xp := intervalIntegral.sum_integral_adjacent_intervals (n := Q) (a := fun i : ℕ => a+i)
    (fun i _ => hF.intervalIntegrable (μ := volume) (a+i) (a+(i+1:ℕ)))
  have xzero : a+(0:ℕ)=a := by simp
  rw [xzero] at xp
  change (∫ x : ℝ in a..a+span, F x) ≤ _
  calc
    _ ≤ ∫ x : ℝ in a..a+Q, F x := intervalIntegral.integral_mono_interval le_rfl
      (by linarith) (by linarith) (Filter.Eventually.of_forall hFpos) (hF.intervalIntegrable _ _)
    _ = ∑ i ∈ range Q, ∫ x : ℝ in a+i..a+(i+1:ℕ), F x := xp.symm
    _ ≤ ∑ _i ∈ range Q, (Q:ℝ)*B := by
      apply sum_le_sum
      intro i _
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using col (a+i) (by linarith only [Nat.cast_nonneg (α := ℝ) i])
    _ = _ := by simp [pow_two,mul_assoc]

/-- The whole reciprocal image of the critical dyadic block. The mesh uses
    at most 4/Δ² unit-by-2M⁻³ rectangles. -/
theorem rs_cross_full_rectangle (S : Finset ℕ) (K : ℕ) {Δ M A : ℝ} (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1/2) (hM : 0 < M) (hK : ((2^K:ℕ):ℝ) ≤ A*M) :
    (∫ x : ℝ in 1/(8*Δ)..1/(4*Δ), ∫ y : ℝ in -(1/(2*Δ*M^3))..1/(2*Δ*M^3),
      rsCrossMax S K x y) ≤ (4/Δ^2) * ((1+2*Real.pi*(384*A^6))^6*(8*(K:ℝ)^6*
      (∫ y : ℝ in -(1/M^3)..1/M^3, rsProfile S (fun _ => 1) y))) := by
  let a := 1/(8*Δ)
  let Y := 1/(2*Δ*M^3)
  let L := 1/M^3
  let Q := ⌈1/Δ⌉₊
  let B := (1+2*Real.pi*(384*A^6))^6*(8*(K:ℝ)^6*
    (∫ y : ℝ in -(1/M^3)..1/M^3, rsProfile S (fun _ => 1) y))
  let G (p : ℝ × ℝ) := rsCrossMax S K (max a p.1) p.2
  have ha : 0 < a := by dsimp [a]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hG : Continuous G := by
    dsimp only [G,rsCrossMax]
    apply Continuous.finset_sup'_apply
    intro q _
    unfold rsPrefix eK
    have hnf : ∀ p : ℝ × ℝ, max a p.1 ≠ 0 := fun p => (ha.trans_le (le_max_left _ _)).ne'
    fun_prop
  have hn (x y : ℝ) : 0 ≤ rsCrossMax S K x y := by
    unfold rsCrossMax
    have hq : 0 ∈ range (2^K) := mem_range.mpr (by positivity)
    apply le_trans _ (le_sup' _ hq)
    positivity
  have hB : 0 ≤ B := by
    have hI := intervalIntegral.integral_nonneg (μ := volume) (show -(1/M^3) ≤ 1/M^3 by dsimp [L] at hL; linarith)
      (fun y _ => rs_profile_nonneg S (fun _ => 1) y)
    dsimp [B]; positivity
  have hceil : 1/Δ ≤ (Q:ℝ) := Nat.le_ceil _
  have hQ : 0 < Q := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 1/Δ) hceil)
  have htop : (Q:ℝ) ≤ 2/Δ := by
    have h := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1/Δ)
    change (⌈1/Δ⌉₊:ℝ) ≤ 2/Δ
    apply le_of_lt
    apply h.trans_le
    apply (le_div_iff₀ hΔ).mpr
    field_simp
    linarith
  have hx : a ≤ (Q:ℝ) := (one_div_le_one_div_of_le hΔ (by linarith : Δ ≤ 8*Δ)).trans hceil
  have hy : 2*Y ≤ (Q:ℝ)*L := by
    calc
      _ = (1/Δ)*L := by dsimp [Y,L]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hceil hL
  have hbox (c : ℝ) (hc : a ≤ c) (d : ℝ) (hd : |d| ≤ Y) :
      (∫ y : ℝ in d-L..d+L, ∫ u : ℝ in 0..1, G (c+u,y)) ≤ B := by
    have he (y : ℝ) : (∫ u : ℝ in 0..1, G (c+u,y)) = ∫ u : ℝ in 0..1, rsCrossMax S K (c+u) y := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hu
      change rsCrossMax S K (max a (c+u)) y = _
      rw [max_eq_right (by linarith only [hc,hu.1])]
    simp_rw [he]
    exact rs_cross_rectangle S K hΔ hΔ1 hM hK hc hd
  have mesh := rs_rectangle_mesh G hG (fun p => hn _ _) hQ ha.le hY hL hx hy hbox
  have heq : a+a=1/(4*Δ) := by dsimp [a]; field_simp; ring
  rw [heq] at mesh
  calc
    _ = ∫ x : ℝ in a..1/(4*Δ), ∫ y : ℝ in -Y..Y, G (x,y) := by
      apply intervalIntegral.integral_congr
      intro x hx'
      rw [Set.uIcc_of_le (show a≤1/(4*Δ) by rw [← heq]; linarith)] at hx'
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [G]
      rw [max_eq_right hx'.1]
    _ ≤ (Q:ℝ)^2*B := mesh
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      calc
        _ ≤ (2/Δ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) htop 2
        _ = _ := by ring

end
end RivatSargos2001
