import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertOriginalSixth

/-! The original large-α sixth moment is reduced to the two smaller dyadic
frequency bands, with the full power gain in Δ. -/
namespace RivatSargos2001
open Finset MeasureTheory
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section

def rsWideMoment (S : Finset ℕ) (L : ℝ) := ∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y
def rsI (N : ℝ) := rsWideMoment (rsBand N) (1/N^3)
def rsR (Δ N : ℝ) := ∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -(1/N^3)..1/N^3, rsOriginalSixth N a g

private theorem rs_rectangle_linear (F P Q : ℝ → ℝ → ℝ) {a b c d E C : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hF : Continuous F.uncurry) (hP : Continuous P.uncurry)
    (hQ : Continuous Q.uncurry)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, F x y ≤ E+C*(P x y+Q x y)) :
    (∫ x : ℝ in a..b, ∫ y : ℝ in c..d, F x y) ≤ (b-a)*(d-c)*E+C*
      ((∫ x : ℝ in a..b, ∫ y : ℝ in c..d, P x y)+(∫ x : ℝ in a..b, ∫ y : ℝ in c..d, Q x y)) := by
  let U := fun x y => E+C*(P x y+Q x y)
  have hU : Continuous U.uncurry := continuous_const.add (continuous_const.mul (hP.add hQ))
  have hfi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF c d
  have hui := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hU c d
  have hpi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hP c d
  have hqi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hQ c d
  have he (x : ℝ) : (∫ y : ℝ in c..d, U x y) = (d-c)*E+C*((∫ y : ℝ in c..d, P x y)+(∫ y : ℝ in c..d, Q x y)) := by
    dsimp [U]
    rw [intervalIntegral.integral_add (f := fun _ => E) (g := fun y => C*(P x y+Q x y)) intervalIntegrable_const
      ((continuous_const.mul ((hP.uncurry_left x).add (hQ.uncurry_left x))).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hP.uncurry_left x).intervalIntegrable _ _)
        ((hQ.uncurry_left x).intervalIntegrable _ _)]
  calc
    _ ≤ ∫ x : ℝ in a..b, ∫ y : ℝ in c..d, U x y := by
      apply intervalIntegral.integral_mono_on hab (hfi.intervalIntegrable _ _) (hui.intervalIntegrable _ _)
      intro x hx
      exact intervalIntegral.integral_mono_on hcd ((hF.uncurry_left x).intervalIntegrable _ _)
        ((hU.uncurry_left x).intervalIntegrable _ _) (h x hx)
    _ = _ := by
      simp_rw [he]
      rw [intervalIntegral.integral_add (f := fun _ => (d-c)*E)
          (g := fun x => C*((∫ y : ℝ in c..d, P x y)+(∫ y : ℝ in c..d, Q x y))) intervalIntegrable_const
          ((continuous_const.mul (hpi.add hqi)).intervalIntegrable _ _),
        intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hpi.intervalIntegrable _ _) (hqi.intervalIntegrable _ _)]
      ring

private theorem rs_clipped_cross_continuous (S : Finset ℕ) (K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Continuous (fun p : ℝ × ℝ => rsCrossMax S K (rsDualX (max Δ p.1)) (rsDualY (max Δ p.1) p.2)) := by
  let w := fun p : ℝ × ℝ => max Δ p.1
  have hw : Continuous w := continuous_const.max continuous_fst
  have hw0 (p) : 0 < w p := hΔ.trans_le (le_max_left _ _)
  have hx : Continuous (fun p => rsDualX (w p)) := continuous_const.div (continuous_const.mul hw)
    (fun p => by change (4:ℝ)*w p ≠ 0; exact mul_ne_zero (by norm_num) (hw0 p).ne')
  have hx0 (p : ℝ × ℝ) : rsDualX (w p) ≠ 0 := by unfold rsDualX; have := hw0 p; positivity
  have hy : Continuous (fun p => rsDualY (w p) p.2) := continuous_snd.neg.div
    (continuous_const.mul (hw.pow 4)) (fun p => by
      change (16:ℝ)*(w p)^4 ≠ 0
      exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (hw0 p).ne'))
  unfold rsCrossMax
  apply Continuous.finset_sup'_apply
  intro q _
  unfold rsPrefix eK
  change Continuous (fun p : ℝ × ℝ => ‖∑ n ∈ S.filter (· < q), Complex.exp
    (((2*Real.pi*(rsDualX (w p)*(n:ℝ)^2+rsDualY (w p) p.2*(n:ℝ)^4+
      4*(rsDualY (w p) p.2)^2/rsDualX (w p)*(n:ℝ)^6):ℝ):ℂ)*Complex.I)‖^6)
  fun_prop

theorem rs_original_large_alpha {Δ N A : ℝ} (hN : 48^2 ≤ N) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1/2)
    (hscale : 1 ≤ N*Δ^2) (hM : 5 ≤ 2*Δ*N) (K : ℕ)
    (hK : 4*(2*Δ*N)+34 ≤ ((2^K:ℕ):ℝ)) (hKA : ((2^K:ℕ):ℝ) ≤ A*(2*Δ*N)) :
    rsR Δ N ≤ 1458*rsOriginalErrorConstant^6*Δ +
      (729*16384)*rsOriginalMainConstant^6*Δ*(1+2*Real.pi*(384*A^6))^6*(8*(K:ℝ)^6)*
        (rsWideMoment (rsBand (2*Δ*N)) (1/(2*Δ*N)^3)+
          rsWideMoment (rsBand (2*(2*Δ*N))) (1/(2*Δ*N)^3)) := by
  let M := 2*Δ*N
  let L := 1/N^3
  let U := N^((1:ℝ)/4)
  let E := 729*rsOriginalErrorConstant^6*U^6
  let C := 729*rsOriginalMainConstant^6/Δ^3
  let T := fun S a g => rsCrossMax S K (rsDualX (max Δ a)) (rsDualY (max Δ a) g)
  have hN0 : 0 < N := by linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hab : Δ ≤ 2*Δ := by linarith
  have hF : Continuous (rsOriginalSixth N).uncurry := by
    unfold rsOriginalSixth Function.uncurry rsQuartic eK
    fun_prop
  have hT (S : Finset ℕ) : Continuous (T S).uncurry := rs_clipped_cross_continuous S K hΔ
  have hp (a : ℝ) (ha : a ∈ Set.Icc Δ (2*Δ)) (g : ℝ) (hg : g ∈ Set.Icc (-L) L) :
      rsOriginalSixth N a g ≤ E+C*(T (rsBand M) a g + T (rsBand (2*M)) a g) := by
    have hga : |g| * N^3 ≤ 1 := (le_div_iff₀ (by positivity : 0 < N^3)).mp (abs_le.mpr hg)
    have hsa : 1 ≤ N*a^2 := hscale.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ.le ha.1 2) hN0.le)
    dsimp only [T]
    rw [max_eq_right ha.1]
    exact rs_original_pointwise_sixth hN hΔ hΔ1 hM ha hga hsa K hK
  have hlin := rs_rectangle_linear (rsOriginalSixth N) (T (rsBand M)) (T (rsBand (2*M)))
    hab (neg_le_self hL) hF (hT _) (hT _) hp
  have hscaleT (S : Finset ℕ) :
      (∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -L..L, T S a g) ≤
        16384*Δ^4*((1+2*Real.pi*(384*A^6))^6*(8*(K:ℝ)^6*rsWideMoment S (1/M^3))) := by
    apply le_trans (le_of_eq ?_) (rs_dual_cross_scale S K hΔ hΔ1 hN0 hKA)
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le hab] at ha
    dsimp only [T]
    rw [max_eq_right ha.1]
  have hU6 : U^6 ≤ N^3 := by
    have hN1 : 1 ≤ N := by linarith
    dsimp [U]
    rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hE : (2*Δ-Δ)*(L-(-L))*E ≤ 1458*rsOriginalErrorConstant^6*Δ := by
    dsimp [L,E]
    field_simp
    have hh := mul_le_mul_of_nonneg_left hU6 (show 0 ≤ 1458*rsOriginalErrorConstant^6 by positivity)
    linarith only [hh]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht := mul_le_mul_of_nonneg_left (add_le_add (hscaleT (rsBand M)) (hscaleT (rsBand (2*M)))) hC
  apply hlin.trans
  refine (add_le_add hE ht).trans_eq ?_
  dsimp only [C,M]
  field_simp

end
end RivatSargos2001
