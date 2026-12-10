import Mathlib
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.LeftCore
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerStrip
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ReciprocalKernel
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.RatioBounds
open scoped Topology Classical
open Filter Complex Finset
open GouReciprocalKernel
namespace GouMainAnalytic
noncomputable section

set_option maxHeartbeats 1000000 in
theorem grh_implies_rh (hGRH:GouRatioBounds.GRH) : RiemannHypothesis := by
  intro z hz htriv hz1
  have hp : 0<z.re := by
    by_contra hn
    exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (le_of_not_gt hn)).mp hz)
  have h1 : z.re<1 := by
    by_contra hn
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hn) hz
  exact hGRH 1 (1:DirichletCharacter ℂ 1) z hp h1 (by simpa using hz)

set_option maxHeartbeats 1000000 in
theorem finiteEuler_ne {q:ℕ} {s:ℂ} (hs:0<s.re) : finiteEuler q s≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1:ℝ)<p := by exact_mod_cast hpp.one_lt
  have hn : ‖(p:ℂ)^(-s)‖<1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)
  intro he
  have hh : (p:ℂ)^(-s)=1 := (sub_eq_zero.mp he).symm
  rw [hh, norm_one] at hn
  linarith

set_option maxHeartbeats 1000000 in
theorem invZetaQ_analytic (hGRH:GouRatioBounds.GRH) (q:ℕ) :
    AnalyticOnNhd ℂ (invZetaQ q) {s:ℂ|1/2<s.re} := by
  intro s hs
  have hi : AnalyticAt ℂ invZeta s := GoldbachSquareRatios.invZeta_analytic_of_RH
    (grh_implies_rh hGRH) s hs
  have he : AnalyticAt ℂ (finiteEuler q) s := (finiteEuler_diff q).analyticAt s
  exact hi.div he (finiteEuler_ne (by change 1/2<s.re at hs; linarith))

def zetaReg (s:ℂ) : ℂ :=
  ((s-1)*(completedRiemannZeta₀ s-1/s)+1)*(Complex.Gammaℝ s)⁻¹

def R (q:ℕ) (s:ℂ) : ℂ := zetaReg s*finiteEuler q s

def Z (q:ℕ) (s:ℂ) : ℂ := riemannZeta s*finiteEuler q s

set_option maxHeartbeats 1000000 in
theorem zetaReg_analytic {s:ℂ} (hs:s≠0) : AnalyticAt ℂ zetaReg s := by
  have hd : DifferentiableOn ℂ zetaReg {s:ℂ|s≠0} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold zetaReg
    exact (((differentiableAt_id.sub_const 1).mul
      ((differentiable_completedZeta₀ z).sub ((differentiableAt_const 1).div differentiableAt_id hz))).add_const 1).mul
      (Complex.differentiable_Gammaℝ_inv z)
  exact hd.analyticAt (isOpen_ne.mem_nhds hs)

set_option maxHeartbeats 1000000 in
theorem R_analytic {q:ℕ} {s:ℂ} (hs:s≠0) : AnalyticAt ℂ (R q) s :=
  (zetaReg_analytic hs).mul ((finiteEuler_diff q).analyticAt s)

set_option maxHeartbeats 1000000 in
theorem R_one (q:ℕ) : R q 1=finiteEuler q 1 := by
  simp [R,zetaReg,Complex.Gammaℝ_one]

set_option maxHeartbeats 1000000 in
theorem R_eq (q:ℕ) {s:ℂ} (hs0:s≠0) (hs1:s≠1) : R q s=(s-1)*Z q s := by
  unfold R Z
  have he : zetaReg s=(s-1)*riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
    unfold zetaReg
    have hs : 1-s≠0 := sub_ne_zero.mpr (Ne.symm hs1)
    field_simp
    ring
  rw [he]
  ring

set_option maxHeartbeats 1000000 in
theorem invZetaQ_eq (q:ℕ) {s:ℂ} (hs:s≠1) : invZetaQ q s=(Z q s)⁻¹ := by
  simp [invZetaQ,invZeta,Z,hs,div_eq_mul_inv,mul_inv_rev,mul_comm]

def X (q e : ℕ) (s : ℂ) : ℂ :=
 ((q:ℂ)/(Real.pi:ℂ))^(1/2-s) * Complex.Gamma ((1-s+(e:ℂ))/2) /
 Complex.Gamma ((s+(e:ℂ))/2)

set_option maxHeartbeats 1000000 in
lemma X_reflect (q e : ℕ) (hq : 0<q) (a : ℂ) (ha0 : 0<a.re) (ha1 : a.re<1) :
 X q e a * X q e (1-a) = 1 := by
 have hapos : 0<1-a.re := sub_pos.mpr ha1
 have hq0 : (q:ℂ)/(Real.pi:ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast hq.ne') (by exact_mod_cast Real.pi_ne_zero)
 have hga : Complex.Gamma ((a+(e:ℂ))/2) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
  positivity
 have hgb : Complex.Gamma ((1-a+(e:ℂ))/2) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
  positivity
 unfold X
 rw [show 1-(1-a)+(e:ℂ)=a+e by ring]
 have hc : ((q:ℂ)/(Real.pi:ℂ))^(1/2-a) * ((q:ℂ)/(Real.pi:ℂ))^(1/2-(1-a))=1 := by
  rw [← Complex.cpow_add _ _ hq0, show (1/2-a)+(1/2-(1-a))=(0:ℂ) by ring, Complex.cpow_zero]
 rw [← mul_div_mul_comm]
 rw [show ((q:ℂ)/(Real.pi:ℂ))^(1/2-a) * Complex.Gamma ((1-a+e)/2) *
    (((q:ℂ)/(Real.pi:ℂ))^(1/2-(1-a)) * Complex.Gamma ((a+e)/2)) =
    (((q:ℂ)/(Real.pi:ℂ))^(1/2-a) * ((q:ℂ)/(Real.pi:ℂ))^(1/2-(1-a))) *
    (Complex.Gamma ((a+e)/2)*Complex.Gamma ((1-a+e)/2)) by ring]
 rw [hc, one_mul, div_self (mul_ne_zero hga hgb)]


set_option maxHeartbeats 1000000 in
lemma parity_count (q : ℕ) [NeZero q] (P : Finset (DirichletCharacter ℂ q)) :
 (P.filter (fun χ => χ (-1)=1)).card +
 (P.filter (fun χ => χ (-1)=(-1:ℂ))).card = P.card := by
 have he : (P.filter (fun χ => χ (-1)=(-1:ℂ))) =
     P.filter (fun χ => ¬χ (-1)=1) := by
  ext χ
  simp only [mem_filter]
  have hx := χ.even_or_odd
  have hn := χ.not_even_and_odd
  change (χ∈P ∧ χ.Odd) ↔ χ∈P ∧ ¬χ.Even
  tauto
 rw [he]
 exact Finset.card_filter_add_card_filter_not _


def P (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) :=
 Finset.univ.filter (fun χ => χ.IsPrimitive)
def Me (q : ℕ) [NeZero q] (e : ℕ) : ℕ :=
 ((P q).filter (fun χ => χ (-1)=(-1:ℂ)^e)).card
def H (q : ℕ) [NeZero q] (a b : ℂ) : ℂ :=
 (Me q 0:ℂ)*X q 0 a*X q 0 b+(Me q 1:ℂ)*X q 1 a*X q 1 b


set_option maxHeartbeats 1000000 in
lemma X_diff (q e : ℕ) (hq : 0<q) (a : ℂ) (ha0 : 0<a.re) (ha1 : a.re<1) :
 DifferentiableAt ℂ (X q e) a := by
 have hapos : 0<1-a.re := sub_pos.mpr ha1
 have hq0 : (q:ℂ)/(Real.pi:ℂ)≠0 := div_ne_zero (by exact_mod_cast hq.ne') (by exact_mod_cast Real.pi_ne_zero)
 have hpa : 0<((a+(e:ℂ))/2).re := by
   simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]; positivity
 have hpb : 0<((1-a+(e:ℂ))/2).re := by
   simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]; positivity
 have hga : DifferentiableAt ℂ Complex.Gamma ((a+e)/2) := by
   apply Complex.differentiableAt_Gamma
   intro n he
   have := congrArg Complex.re he
   simp only [Complex.neg_re, Complex.natCast_re] at this
   have hn : (0:ℝ)≤n := Nat.cast_nonneg n
   linarith
 have hgb : DifferentiableAt ℂ Complex.Gamma ((1-a+e)/2) := by
   apply Complex.differentiableAt_Gamma
   intro n he
   have := congrArg Complex.re he
   simp only [Complex.neg_re, Complex.natCast_re] at this
   have hn : (0:ℝ)≤n := Nat.cast_nonneg n
   linarith
 unfold X
 apply (((differentiableAt_const (1/2)).sub differentiableAt_id).const_cpow (Or.inl hq0)).mul
   (hgb.comp a (by fun_prop)) |>.div (hga.comp a (by fun_prop))
 exact Complex.Gamma_ne_zero_of_re_pos hpa


set_option maxHeartbeats 1000000 in
theorem H_reflect (q:ℕ) [NeZero q] (a:ℂ) (ha0:0<a.re) (ha1:a.re<1) :
    H q a (1-a)=((P q).card:ℂ) := by
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold H
  rw [mul_assoc, X_reflect q 0 hq a ha0 ha1, mul_one,
    mul_assoc, X_reflect q 1 hq a ha0 ha1, mul_one]
  have he := parity_count q (P q)
  simp only [Me,pow_zero,pow_one]
  exact_mod_cast he

set_option maxHeartbeats 1000000 in
theorem H_curve_diff (q:ℕ) [NeZero q] {a b:ℂ→ℂ} {z:ℂ}
    (ha:DifferentiableAt ℂ a z) (hb:DifferentiableAt ℂ b z)
    (ha0:0<(a z).re) (ha1:(a z).re<1) (hb0:0<(b z).re) (hb1:(b z).re<1) :
    DifferentiableAt ℂ (fun z=>H q (a z) (b z)) z := by
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hXa (e:ℕ) := (X_diff q e hq (a z) ha0 ha1).comp z ha
  have hXb (e:ℕ) := (X_diff q e hq (b z) hb0 hb1).comp z hb
  exact (((hXa 0).const_mul _).mul (hXb 0)).add (((hXa 1).const_mul _).mul (hXb 1))

def B (q:ℕ) (a b c d:ℂ) : ℂ :=
  Z q (c+d)*invZetaQ q (a+d)*invZetaQ q (b+c)*GouEulerStrip.A q a b c d

set_option maxHeartbeats 1000000 in
theorem B_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) {U:Set ℂ} (hU:IsOpen U)
    {a b:ℂ→ℂ} {c d:ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (hx:∀z∈U,3/4≤(a z+d).re) (hy:∀z∈U,3/4≤(b z+c).re) (hw:3/4≤(c+d).re) :
    DifferentiableOn ℂ (fun z=>B q (a z) (b z) c d) U := by
  have hi := (invZetaQ_analytic hGRH q).differentiableOn
  have hia : DifferentiableOn ℂ (fun z=>invZetaQ q (a z+d)) U := by
    apply hi.comp (ha.add_const d)
    intro z hz
    change 1/2<(a z+d).re
    linarith [hx z hz]
  have hib : DifferentiableOn ℂ (fun z=>invZetaQ q (b z+c)) U := by
    apply hi.comp (hb.add_const c)
    intro z hz
    change 1/2<(b z+c).re
    linarith [hy z hz]
  exact (((differentiableOn_const (Z q (c+d))).mul hia).mul hib).mul
    (GouEulerStrip.A_diff q hU ha hb hx hy hw)

def numerator (q:ℕ) [NeZero q] (a b c d:ℂ) : ℂ :=
  ((P q).card:ℂ)*R q (a+b)*B q a b c d -
    H q a b*R q (2-a-b)*B q (1-b) (1-a) c d

set_option maxHeartbeats 1000000 in
theorem numerator_reflect (q:ℕ) [NeZero q] (a c d:ℂ)
    (ha0:0<a.re) (ha1:a.re<1) : numerator q a (1-a) c d=0 := by
  unfold numerator
  rw [H_reflect q a ha0 ha1]
  have h1 : a+(1-a)=(1:ℂ) := by ring
  have h2 : 2-a-(1-a)=(1:ℂ) := by ring
  have h3 : 1-(1-a)=a := by ring
  rw [h1,h2,h3]
  ring

set_option maxHeartbeats 1000000 in
theorem numerator_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} {c d:ℂ}
    (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,0<(a z).re ∧ (a z).re<1)
    (hbR:∀z∈U,0<(b z).re ∧ (b z).re<1)
    (hx:∀z∈U,3/4≤(a z+d).re) (hy:∀z∈U,3/4≤(b z+c).re)
    (hx':∀z∈U,3/4≤(1-b z+d).re) (hy':∀z∈U,3/4≤(1-a z+c).re)
    (hw:3/4≤(c+d).re) :
    DifferentiableOn ℂ (fun z=>numerator q (a z) (b z) c d) U := by
  have hB := B_curve_diff hGRH q hU ha hb hx hy hw
  have hBr := B_curve_diff hGRH q hU ((differentiableOn_const 1).sub hb)
    ((differentiableOn_const 1).sub ha) hx' hy' hw
  have hR : DifferentiableOn ℂ (fun z=>R q (a z+b z)) U := by
    intro z hz
    have hn : a z+b z≠0 := by
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.add_re, Complex.zero_re] at hh
      linarith [(haR z hz).1,(hbR z hz).1]
    exact (R_analytic (q:=q) hn).differentiableAt.comp_differentiableWithinAt z ((ha z hz).add (hb z hz))
  have hRr : DifferentiableOn ℂ (fun z=>R q (2-a z-b z)) U := by
    intro z hz
    have hn : 2-a z-b z≠0 := by
      intro he
      have hh := congrArg Complex.re he
      norm_num only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hh
      have htwo : (2:ℂ).re=2 := by norm_num
      rw [htwo] at hh
      linarith [(haR z hz).2,(hbR z hz).2]
    exact (R_analytic (q:=q) hn).differentiableAt.comp_differentiableWithinAt z
      (((differentiableWithinAt_const (2:ℂ)).sub (ha z hz)).sub (hb z hz))
  have hH : DifferentiableOn ℂ (fun z=>H q (a z) (b z)) U := by
    intro z hz
    exact (H_curve_diff q (ha.differentiableAt (hU.mem_nhds hz))
      (hb.differentiableAt (hU.mem_nhds hz)) (haR z hz).1 (haR z hz).2
      (hbR z hz).1 (hbR z hz).2).differentiableWithinAt
  exact ((hR.const_mul _).mul hB).sub ((hH.mul hRr).mul hBr)

def rawRegularized (q:ℕ) [NeZero q] (a b c d:ℂ) : ℂ :=
  ((P q).card:ℂ)*Z q (a+b)*B q a b c d +
    H q a b*Z q (2-a-b)*B q (1-b) (1-a) c d

set_option maxHeartbeats 1000000 in
theorem numerator_div_eq (q:ℕ) [NeZero q] {a b c d:ℂ}
    (hab0:a+b≠0) (hab1:a+b≠1) (hr0:2-a-b≠0) :
    numerator q a b c d/(a+b-1)=rawRegularized q a b c d := by
  have hr1 : 2-a-b≠1 := by intro he; apply hab1; linear_combination -he
  unfold numerator rawRegularized
  rw [R_eq q hab0 hab1, R_eq q hr0 hr1]
  have hd : a+b-1≠0 := sub_ne_zero.mpr hab1
  field_simp
  ring

def mainAlong (q:ℕ) [NeZero q] (a b:ℂ→ℂ) (c d z0 k:ℂ) : ℂ→ℂ :=
  fun z=>dslope (fun z=>numerator q (a z) (b z) c d) z0 z/k

set_option maxHeartbeats 1000000 in
theorem mainAlong_analytic (q:ℕ) [NeZero q] {a b:ℂ→ℂ} {c d z0 k:ℂ} {U:Set ℂ}
    (hU:IsOpen U) (hn:DifferentiableOn ℂ (fun z=>numerator q (a z) (b z) c d) U) :
    AnalyticOnNhd ℂ (mainAlong q a b c d z0 k) U := by
  change AnalyticOnNhd ℂ (fun z=>dslope (fun z=>numerator q (a z) (b z) c d) z0 z/k) U
  exact ((hn.analyticOnNhd hU).dslope z0).div_const

set_option maxHeartbeats 1000000 in
theorem mainAlong_eq (q:ℕ) [NeZero q] {a b:ℂ→ℂ} {c d z0 k z:ℂ}
    (hz:z≠z0) (hk:k≠0) (hlin:a z+b z-1=k*(z-z0))
    (hzero:numerator q (a z0) (b z0) c d=0)
    (hab0:a z+b z≠0) (hr0:2-a z-b z≠0) :
    mainAlong q a b c d z0 k z=rawRegularized q (a z) (b z) c d := by
  have hd : a z+b z-1≠0 := by rw [hlin]; exact mul_ne_zero hk (sub_ne_zero.mpr hz)
  have hab1 : a z+b z≠1 := sub_ne_zero.mp hd
  rw [← numerator_div_eq q hab0 hab1 hr0, mainAlong, dslope_of_ne _ hz,
    slope_def_field, hzero, sub_zero, hlin]
  field_simp

set_option maxHeartbeats 1000000 in
theorem B_eq (q:ℕ) (a b c d:ℂ) (had:a+d≠1) (hbc:b+c≠1) :
    B q a b c d = Z q (c+d)/(Z q (a+d)*Z q (b+c))*GouEulerStrip.A q a b c d := by
  rw [B,invZetaQ_eq q had,invZetaQ_eq q hbc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end GouMainAnalytic
