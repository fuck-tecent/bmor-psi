import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainAnalytic
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsGammaStirling
open scoped Topology
open Complex Set
namespace GouGammaCrude
noncomputable section

set_option maxHeartbeats 1000000 in
theorem gamma_strip_bounds : ∃ c C:ℝ, 0<c ∧ c≤C ∧ ∀ z:ℂ,
    1/8≤z.re → z.re≤7/8 → 1≤|z.im| →
    c*Real.exp (-(Real.pi/2)*|z.im|)/|z.im| ≤ ‖Complex.Gamma z‖ ∧
    ‖Complex.Gamma z‖ ≤ C*Real.exp (-(Real.pi/2)*|z.im|)*|z.im| := by
  obtain ⟨c,C,hc,hcC,hG⟩ := AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (1/8) (7/8)
  refine ⟨c,C,hc,hcC,?_⟩
  intro z hz0 hz1 hy
  have hh := hG ⟨hz0,hz1⟩ hy
  rw [Complex.re_add_im] at hh
  have hC : 0<C := hc.trans_le hcC
  constructor
  · calc
      _ = c*Real.exp (-(Real.pi/2)*|z.im|)*|z.im|^(-1:ℝ) := by rw [Real.rpow_neg_one,div_eq_mul_inv]
      _ ≤ c*Real.exp (-(Real.pi/2)*|z.im|)*|z.im|^(z.re-1/2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)
      _ ≤ _ := hh.1
  · calc
      _ ≤ C*Real.exp (-(Real.pi/2)*|z.im|)*|z.im|^(z.re-1/2) := hh.2
      _ ≤ C*Real.exp (-(Real.pi/2)*|z.im|)*|z.im|^(1:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)
      _ = _ := by rw [Real.rpow_one]

def gammaRatio (e:ℕ) (z:ℂ) : ℂ :=
  Complex.Gamma ((1-z+(e:ℂ))/2)/Complex.Gamma ((z+(e:ℂ))/2)

set_option maxHeartbeats 1000000 in
theorem gammaRatio_continuousOn (e:ℕ) :
    ContinuousOn (gammaRatio e) {z:ℂ|0<z.re ∧ z.re<1} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have h1 : 0<((1-z+(e:ℂ))/2).re := by
    simp only [Complex.div_ofNat_re,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    have he:(0:ℝ)≤e:=Nat.cast_nonneg e
    linarith [hz.2]
  have h2 : 0<((z+(e:ℂ))/2).re := by
    simp only [Complex.div_ofNat_re,Complex.add_re,Complex.natCast_re]
    have he:(0:ℝ)≤e:=Nat.cast_nonneg e
    linarith [hz.1]
  have hG (w:ℂ) (hw:0<w.re) : ContinuousAt Complex.Gamma w := by
    have hd : DifferentiableAt ℂ Complex.Gamma w := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      have hh:=congrArg Complex.re hn
      simp only [Complex.neg_re,Complex.natCast_re] at hh
      have hnn:(0:ℝ)≤n:=Nat.cast_nonneg n
      linarith
    exact hd.continuousAt
  unfold gammaRatio
  have hn : ContinuousAt (fun w:ℂ=>(1-w+(e:ℂ))/2) z := by fun_prop
  have hd : ContinuousAt (fun w:ℂ=>(w+(e:ℂ))/2) z := by fun_prop
  exact ((hG _ h1).comp (f:=fun w:ℂ=>(1-w+(e:ℂ))/2) hn).div
    ((hG _ h2).comp (f:=fun w:ℂ=>(w+(e:ℂ))/2) hd) (Complex.Gamma_ne_zero_of_re_pos h2)

set_option maxHeartbeats 1000000 in
theorem gammaRatio_large_bound : ∃ K:ℝ, 0<K ∧ ∀ (e:ℕ) (z:ℂ), e≤1 →
    1/4≤z.re → z.re≤3/4 → 2≤|z.im| → ‖gammaRatio e z‖≤K*(1+|z.im|)^2 := by
  obtain ⟨c,C,hc,hcC,hG⟩ := gamma_strip_bounds
  have hC : 0<C := hc.trans_le hcC
  refine ⟨C/c,div_pos hC hc,?_⟩
  intro e z he hz0 hz1 hy
  let u : ℂ := (1-z+(e:ℂ))/2
  let v : ℂ := (z+(e:ℂ))/2
  have he0 : (0:ℝ)≤e := Nat.cast_nonneg e
  have he1 : (e:ℝ)≤1 := by exact_mod_cast he
  have hu : 1/8≤u.re ∧ u.re≤7/8 := by
    dsimp [u]
    simp only [Complex.div_ofNat_re,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    constructor <;> linarith
  have hv : 1/8≤v.re ∧ v.re≤7/8 := by
    dsimp [v]
    simp only [Complex.div_ofNat_re,Complex.add_re,Complex.natCast_re]
    constructor <;> linarith
  have hui : |u.im|=|z.im|/2 := by simp [u,Complex.div_ofNat_im,abs_div]
  have hvi : |v.im|=|z.im|/2 := by simp [v,Complex.div_ofNat_im,abs_div]
  have hU := hG u hu.1 hu.2 (by rw [hui]; linarith)
  have hV := hG v hv.1 hv.2 (by rw [hvi]; linarith)
  rw [hui] at hU
  rw [hvi] at hV
  have hy0 : 0 < |z.im|/2 := by linarith
  have hden : 0<‖Complex.Gamma v‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by linarith [hv.1]))
  change ‖Complex.Gamma u/Complex.Gamma v‖≤_
  rw [norm_div]
  calc
    _ ≤ (C*Real.exp (-(Real.pi/2)*(|z.im|/2))*(|z.im|/2))/
        (c*Real.exp (-(Real.pi/2)*(|z.im|/2))/(|z.im|/2)) := by
      gcongr
      · exact hU.2
      · exact hV.1
    _ = C/c*(|z.im|/2)^2 := by field_simp
    _ ≤ C/c*(1+|z.im|)^2 := by
      gcongr
      have hh:=abs_nonneg z.im
      linarith

set_option maxHeartbeats 1000000 in
theorem gammaRatio_bound (e:ℕ) (he:e≤1) : ∃ K:ℝ, 0<K ∧ ∀ z:ℂ,
    1/4≤z.re → z.re≤3/4 → ‖gammaRatio e z‖≤K*(1+|z.im|)^2 := by
  obtain ⟨L,hL,hlarge⟩ := gammaRatio_large_bound
  let S : Set ℂ := Icc (1/4:ℝ) (3/4) ×ℂ Icc (-2:ℝ) 2
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn (gammaRatio e) S := (gammaRatio_continuousOn e).mono (by
    intro z hz
    constructor <;> linarith [hz.1.1,hz.1.2])
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let K : ℝ := max 1 (max M L)
  have hK1 : 1≤K := le_max_left _ _
  have hKM : M≤K := (le_max_left M L).trans (le_max_right _ _)
  have hKL : L≤K := (le_max_right M L).trans (le_max_right _ _)
  refine ⟨K,by linarith,?_⟩
  intro z hz0 hz1
  by_cases hy:2≤|z.im|
  · exact (hlarge e z he hz0 hz1 hy).trans (mul_le_mul_of_nonneg_right hKL (sq_nonneg _))
  · have hys : |z.im|≤2 := (lt_of_not_ge hy).le
    have hzS : z∈S := ⟨⟨hz0,hz1⟩,abs_le.mp hys⟩
    calc
      _ ≤ M := hM z hzS
      _ ≤ K := hKM
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (by nlinarith [abs_nonneg z.im])

set_option maxHeartbeats 1000000 in
theorem conductor_power_bound (q:ℕ) (hq:0<q) (z:ℂ) (hz0:1/4≤z.re) (hz1:z.re≤3/4) :
    ‖((q:ℂ)/(Real.pi:ℂ))^(1/2-z)‖≤4*(q:ℝ) := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hqp : 0<(q:ℝ)/Real.pi := div_pos (by positivity) Real.pi_pos
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_cpow_eq_rpow_re_of_pos hqp]
  have hre : ((1/2:ℂ)-z).re=1/2-z.re := by simp
  rw [hre]
  by_cases hb:1≤(q:ℝ)/Real.pi
  · have hp : ((q:ℝ)/Real.pi)^(1/2-z.re)≤(q:ℝ)/Real.pi := by
      calc
        _ ≤ ((q:ℝ)/Real.pi)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
        _ = _ := Real.rpow_one _
    have hdiv : (q:ℝ)/Real.pi≤q := (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
    nlinarith
  · have hp : ((q:ℝ)/Real.pi)^(1/2-z.re)≤((q:ℝ)/Real.pi)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hqp (le_of_not_ge hb) (by linarith)
    rw [Real.rpow_neg_one,inv_div] at hp
    have hd : Real.pi/(q:ℝ)≤Real.pi := div_le_self Real.pi_pos.le hq1
    nlinarith [Real.pi_lt_four]

set_option maxHeartbeats 1000000 in
theorem X_bound (e:ℕ) (he:e≤1) : ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ), 0<q → ∀ z:ℂ,
    1/4≤z.re → z.re≤3/4 → ‖GouMainAnalytic.X q e z‖≤K*(q:ℝ)*(1+|z.im|)^2 := by
  obtain ⟨K,hK,hG⟩ := gammaRatio_bound e he
  refine ⟨4*K,by positivity,?_⟩
  intro q hq z hz0 hz1
  have heq : GouMainAnalytic.X q e z = ((q:ℂ)/(Real.pi:ℂ))^(1/2-z)*gammaRatio e z := by
    unfold GouMainAnalytic.X gammaRatio
    ring
  rw [heq,norm_mul]
  calc
    _ ≤ (4*(q:ℝ))*(K*(1+|z.im|)^2) :=
      mul_le_mul (conductor_power_bound q hq z hz0 hz1) (hG z hz0 hz1) (norm_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem H_bound : ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], ∀ a b:ℂ,
    1/4≤a.re → a.re≤3/4 → 1/4≤b.re → b.re≤3/4 →
      ‖GouMainAnalytic.H q a b‖≤K*(q:ℝ)^3*(1+|a.im|)^2*(1+|b.im|)^2 := by
  obtain ⟨K0,hK0,h0⟩ := X_bound 0 (by norm_num)
  obtain ⟨K1,hK1,h1⟩ := X_bound 1 (by norm_num)
  refine ⟨K0^2+K1^2,by positivity,?_⟩
  intro q _ a b ha0 ha1 hb0 hb1
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hM (e:ℕ) : (GouMainAnalytic.Me q e:ℝ)≤q := by
    have hh : GouMainAnalytic.Me q e≤q :=
      (Finset.card_filter_le _ _).trans (GouRatioBounds.prim_card_le q)
    exact_mod_cast hh
  have hXa0:=h0 q hq a ha0 ha1
  have hXb0:=h0 q hq b hb0 hb1
  have hXa1:=h1 q hq a ha0 ha1
  have hXb1:=h1 q hq b hb0 hb1
  unfold GouMainAnalytic.H
  calc
    _ ≤ ‖(GouMainAnalytic.Me q 0:ℂ)*GouMainAnalytic.X q 0 a*GouMainAnalytic.X q 0 b‖+
        ‖(GouMainAnalytic.Me q 1:ℂ)*GouMainAnalytic.X q 1 a*GouMainAnalytic.X q 1 b‖ := norm_add_le _ _
    _ ≤ (q:ℝ)*(K0*q*(1+|a.im|)^2)*(K0*q*(1+|b.im|)^2)+
        (q:ℝ)*(K1*q*(1+|a.im|)^2)*(K1*q*(1+|b.im|)^2) := by
      simp only [norm_mul,Complex.norm_natCast]
      gcongr
      · exact_mod_cast hM 0
      · exact_mod_cast hM 1
    _ = _ := by ring

end
end GouGammaCrude
