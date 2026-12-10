import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertCentralNatural
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertOriginalSixth

namespace RivatSargos2001
open Finset MeasureTheory
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)
noncomputable section

private theorem real_band_pointwise {X : ℝ} (hX : 0 ≤ X) (x y : ℝ) :
    rsOriginalSixth X x y ≤ 64*((rsCN ⌊X⌋₊ x y)^6+1) := by
  let n := ⌊X⌋₊
  let S := Ioc n (2*n)
  let T := rsBand X
  let f (k : ℕ) := eK (rsQuartic x y k)
  have h0 : (n:ℝ) ≤ X := Nat.floor_le hX
  have h1 : X < (n:ℝ)+1 := Nat.lt_floor_add_one X
  have h2 : 2*n ≤ ⌊2*X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by push_cast; linarith)
  have h3 : ⌊2*X⌋₊ ≤ 2*n+1 := by
    have hf := Nat.floor_le (show 0 ≤ 2*X by linarith)
    by_contra! hb
    have hcast : 2*(n:ℝ)+2 ≤ (⌊2*X⌋₊:ℝ) := by exact_mod_cast hb
    linarith
  have hsub : S ⊆ T := fun k hk => mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans h2⟩
  have hedge : T \ S ⊆ {2*n+1} := by
    intro k hk
    obtain ⟨hkt,hks⟩ := mem_sdiff.mp hk
    have hm := mem_Ioc.mp hkt
    change k ∉ Ioc n (2*n) at hks
    simp only [mem_Ioc,not_and] at hks
    have hlo : n < k := hm.1
    have hhi : k ≤ ⌊2*X⌋₊ := hm.2
    have hh := hks hlo
    exact mem_singleton.mpr (by omega)
  have hmain : ‖∑ k ∈ S, f k‖ = rsCN n x y := by
    dsimp [S,f,rsQuartic,rsCN]; simp only [mul_comm x,mul_comm y]; rfl
  have ht : ‖∑ k ∈ T, f k‖ ≤ rsCN n x y + 1 := by
    rw [← sum_sdiff hsub]
    have hn := norm_add_le (∑ k ∈ T \ S, f k) (∑ k ∈ S, f k)
    rw [hmain] at hn
    have hcard := card_le_card hedge
    have he : ‖∑ k ∈ T \ S, f k‖ ≤ 1 := by
      apply (norm_sum_le _ _).trans
      simp only [f,eK_norm,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (by simpa using hcard : #(T \ S) ≤ 1)
    linarith only [hn,he]
  change ‖∑ k ∈ T, f k‖^6 ≤ _
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 6).trans
  rcases le_total (rsCN n x y) 1 with hh | hh
  · have hn := pow_le_pow_left₀ (show 0 ≤ rsCN n x y+1 by unfold rsCN; positivity)
      (show rsCN n x y+1 ≤ 2 by linarith) 6
    nlinarith only [hn,show 0 ≤ (rsCN n x y)^6 by positivity]
  · have hn := pow_le_pow_left₀ (show 0 ≤ rsCN n x y+1 by unfold rsCN; positivity)
      (show rsCN n x y+1 ≤ 2*rsCN n x y by linarith) 6
    nlinarith only [hn]

/-- Rounding a real dyadic scale introduces at most one boundary term.
    The frequency rectangle is contained in the one for the rounded scale. -/
theorem rs_central_real {X : ℝ} (hX : 16 ≤ X) :
    (∫ x : ℝ in 0..1/Real.sqrt X, ∫ y : ℝ in -(1/X^3)..1/X^3, rsOriginalSixth X x y) ≤
      64*(230000000*rsCLog ⌊X⌋₊ + 2) := by
  let n := ⌊X⌋₊
  let D := 1/Real.sqrt X
  let L := 1/X^3
  let d := 1/Real.sqrt n
  let l := 1/(n:ℝ)^3
  have hX0 : 0 < X := by linarith
  have hnr : (n:ℝ) ≤ X := Nat.floor_le hX0.le
  have hn : 0 < n := Nat.floor_pos.mpr (by linarith)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : L ≤ l := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn0.le hnr 3)
  have hd : D ≤ d := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn0) (Real.sqrt_le_sqrt hnr)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let F (x y : ℝ) := (rsCN n x y)^6
  have cf : Continuous F.uncurry := by dsimp [F,rsCN,typeIPhase,Function.uncurry]; fun_prop
  have cg : Continuous (rsOriginalSixth X).uncurry := by unfold rsOriginalSixth rsQuartic eK Function.uncurry; fun_prop
  have hinner (v : ℝ) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cf (-v) v
  have hg := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cg (-L) L
  let G (x : ℝ) := ∫ y : ℝ in -l..l,F x y
  have hp (x y : ℝ) : 0 ≤ F x y := by dsimp only [F]; positivity
  have hGp (x : ℝ) : 0 ≤ G x := intervalIntegral.integral_nonneg (neg_le_self (hL.trans hl)) (fun _ _ => hp _ _)
  have hb (x : ℝ) : (∫ y : ℝ in -L..L, rsOriginalSixth X x y) ≤ 64*(G x+2*L) := by
    calc
      _ ≤ ∫ y : ℝ in -L..L, 64*(F x y+1) := intervalIntegral.integral_mono_on (neg_le_self hL)
        ((cg.uncurry_left x).intervalIntegrable _ _) ((continuous_const.mul ((cf.uncurry_left x).add continuous_const)).intervalIntegrable _ _)
        fun y _ => real_band_pointwise hX0.le x y
      _ = 64*((∫ y : ℝ in -L..L, F x y)+2*L) := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((cf.uncurry_left x).intervalIntegrable _ _) intervalIntegrable_const]
        simp [smul_eq_mul]; ring
      _ ≤ _ := by
        have hh : (∫ y : ℝ in -L..L, F x y) ≤ G x := intervalIntegral.integral_mono_interval (by linarith) (neg_le_self hL) hl (Filter.Eventually.of_forall (hp x)) ((cf.uncurry_left x).intervalIntegrable _ _)
        linarith only [hh]
  have hmain : (∫ x : ℝ in 0..D,G x) ≤ 230000000*rsCLog n := (intervalIntegral.integral_mono_interval
    le_rfl hD hd (Filter.Eventually.of_forall hGp) ((hinner l).intervalIntegrable 0 d)).trans (rs_central_nat hn)
  have hDu : D ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hX0)).mpr ((Real.one_le_sqrt).mpr (by linarith))
  have hLu : L ≤ 1 := (div_le_one (pow_pos hX0 3)).mpr (one_le_pow₀ (by linarith) : 1 ≤ X^3)
  calc
    _ ≤ ∫ x : ℝ in 0..D,64*(G x+2*L) := intervalIntegral.integral_mono_on hD (hg.intervalIntegrable _ _)
      ((continuous_const.mul ((hinner l).add continuous_const)).intervalIntegrable _ _) (fun x _ => hb x)
    _ = 64*((∫ x : ℝ in 0..D,G x)+D*(2*L)) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((hinner l).intervalIntegrable _ _) intervalIntegrable_const]
      simp [smul_eq_mul,G]; ring
    _ ≤ _ := by
      have hh := mul_le_mul hDu hLu hL zero_le_one
      linarith only [hmain,hh]

end
end RivatSargos2001

