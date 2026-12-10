import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerContinuation
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ZetaCrude
open scoped Topology
open Complex Set Filter
open GouEulerKernel GouEulerContinuation GouReciprocalKernel
namespace GouEulerGlobalBound
noncomputable section

def productConstant (δ:ℝ) : ℝ := Real.exp (∑' p:ℕ,4*((p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ)))

theorem FP_bound {δ:ℝ} (hδ:0<δ) (q:ℕ) {z:ℂ} (hz:δ ≤ z.re) : ‖FP q z‖ ≤ productConstant δ := by
  let B:ℕ→ℝ:=fun p=>4*((p:ℝ)^(-1-δ)+(p:ℝ)^(-2:ℝ))
  have hs:Summable B:=((Real.summable_nat_rpow.mpr (by linarith : -1-δ< -1)).add
    (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))).mul_left 4
  have hn:Summable (fun p=>‖F q p z-1‖):=hs.of_nonneg_of_le (fun _=>norm_nonneg _) (fun p=>F_bound q p hδ hz)
  have hm:Multipliable (fun p=>F q p z):=by simpa using multipliable_one_add_of_summable hn
  apply le_of_tendsto hm.hasProd.norm
  exact Filter.Eventually.of_forall fun S=>by
    rw [← norm_prod]
    calc
      _  ≤  ∏p∈S,Real.exp (B p) := by
        apply (Finset.norm_prod_le _ _).trans
        apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
        intro p hp
        have hh:=norm_le_norm_sub_add (F q p z) 1
        rw [norm_one] at hh
        have hb:=F_bound q p hδ hz
        have he:=Real.add_one_le_exp (B p)
        dsimp [B] at *
        linarith
      _ = Real.exp (∑p∈S,B p) := (Real.exp_sum _ _).symm
      _  ≤  _ := Real.exp_le_exp.mpr (hs.sum_le_tsum S (fun p _=>by dsimp [B]; positivity))

theorem zeta_large_bound : ∃ C:ℝ,0<C ∧ ∀ z:ℂ,0 ≤ z.re → z.re ≤ 3/2 → 2 ≤ |z.im| →
    ‖riemannZeta z‖ ≤ C*(1+|z.im|)^2 := by
  obtain ⟨C0,hC0,h0⟩:=AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_critical_strip_le (ε:=1) (by norm_num)
  obtain ⟨C1,hC1,h1⟩:=AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_re_ge_one_le
  refine ⟨4*max C0 C1,by positivity,?_⟩
  intro z hz0 hz1 hy
  have hh:‖riemannZeta z‖ ≤ max C0 C1*(|z.im|+2)^2:=by
    by_cases hz:z.re ≤ 1
    · have hh:=h0 ⟨hz0,hz⟩ (by linarith : 1 ≤ |z.im|)
      rw [Complex.re_add_im] at hh
      apply hh.trans
      calc
        _  ≤  max C0 C1*(|z.im|+2)^(2:ℝ) := by
          apply mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = _ := by rw [Real.rpow_two]
    · have hh:=h1 (le_of_not_ge hz) hy
      rw [Complex.re_add_im] at hh
      have hl:Real.log (|z.im|+2) ≤ (|z.im|+2)^2:=by
        have h:=Real.log_le_sub_one_of_pos (by positivity : 0 < |z.im|+2)
        nlinarith [abs_nonneg z.im]
      exact hh.trans (mul_le_mul (le_max_right _ _) hl (Real.log_nonneg (by linarith)) (by positivity))
  apply hh.trans
  have he:|z.im|+2 ≤ 2*(1+|z.im|):=by linarith [abs_nonneg z.im]
  calc
    _  ≤  max C0 C1*(2*(1+|z.im|))^2 := by gcongr
    _ = _ := by ring

theorem finiteEuler_bound (q:ℕ) (b:ℝ) {s:ℂ} (hs: -b ≤ s.re) :
    ‖finiteEuler q s‖ ≤ ∏p∈q.primeFactors,(1+(p:ℝ)^b) := by
  apply (Finset.norm_prod_le _ _).trans
  apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0:(0:ℝ)<p:=by linarith
  apply (norm_sub_le _ _).trans
  rw [norm_one,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp0,Complex.neg_re]
  have hh : (p:ℝ)^(-s.re) ≤ (p:ℝ)^b := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  linarith

theorem D_large_bound {δ:ℝ} (hδ:0<δ) (q:ℕ) : ∃ C:ℝ,0<C ∧ ∀ z:ℂ,
    δ ≤ z.re → z.re ≤ 3/2 → 2 ≤ |z.im| → ‖D q z‖ ≤ C*(1+|z.im|)^2 := by
  obtain ⟨Z,hZ,hzb⟩:=zeta_large_bound
  let E:ℝ:=∏p∈q.primeFactors,(1+(p:ℝ)^(1/2:ℝ))
  let C:ℝ:=Z*E*productConstant δ/‖finiteEuler q 1‖^2
  refine ⟨max 1 C,lt_max_of_lt_left (by norm_num),?_⟩
  intro z hz0 hz1 hy
  have hb:=finiteEuler_bound q (1/2) (s:=1-z) (by simp only [Complex.sub_re,Complex.one_re]; linarith)
  have he:0 ≤ E:=Finset.prod_nonneg fun p _=>by positivity
  have hp:0 ≤ productConstant δ:=by unfold productConstant; positivity
  rw [D,norm_div,norm_mul,norm_mul,norm_pow]
  calc
    _  ≤  (Z*(1+|z.im|)^2)*E*productConstant δ/‖finiteEuler q 1‖^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (mul_le_mul (hzb z (hδ.le.trans hz0) hz1 hy) hb (norm_nonneg _) (by positivity))
        (FP_bound hδ q hz0) (norm_nonneg _) (by positivity)
    _ = C*(1+|z.im|)^2 := by dsimp [C]; ring
    _  ≤  _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end
end GouEulerGlobalBound
