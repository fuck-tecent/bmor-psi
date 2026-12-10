import Mathlib

/- Adapted from the verified GouRatiosPointwiseContinuation development,
a606aaa77, Apache License 2.0. EulerStrip, ReciprocalKernel, MainAnalytic
and AffineContinuation are restricted here to the affine error proof.
The reciprocal zeta neighborhood lemma is proved directly from the regularized zeta identity. -/

namespace AffineTransferEuler
noncomputable section
open Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 800000 in
lemma factor_error_bound (x y w : ℂ) (r : ℝ) (hr : 0≤r) (hr2 : r≤3/4)
 (hx : ‖x‖≤r) (hy : ‖y‖≤r) (hw : ‖w‖≤r) :
 ‖(1-w)*(1-x-y+w)/((1-x)*(1-y))-1‖ ≤ 64*r^2 := by
 have hdx : 1/4≤‖1-x‖ := by
  have he := norm_sub_norm_le (1:ℂ) x
  norm_num at he
  linarith
 have hdy : 1/4≤‖1-y‖ := by
  have he := norm_sub_norm_le (1:ℂ) y
  norm_num at he
  linarith
 have hdx0 : (1:ℂ)-x≠0 := norm_pos_iff.mp (by linarith)
 have hdy0 : (1:ℂ)-y≠0 := norm_pos_iff.mp (by linarith)
 have he : (1-w)*(1-x-y+w)/((1-x)*(1-y))-1 =
    (w*x+w*y-w*w-x*y)/((1-x)*(1-y)) := by field_simp; ring
 rw [he, norm_div, norm_mul]
 apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
 have hn : ‖w*x+w*y-w*w-x*y‖ ≤ 4*r^2 := by
  calc
   _ ≤ ‖w*x+w*y-w*w‖+‖x*y‖ := norm_sub_le _ _
   _ ≤ (‖w*x+w*y‖+‖w*w‖)+‖x*y‖ := by gcongr; exact norm_sub_le _ _
   _ ≤ (‖w*x‖+‖w*y‖+‖w*w‖)+‖x*y‖ := by gcongr; exact norm_add_le _ _
   _ ≤ (r*r+r*r+r*r)+r*r := by simp only [norm_mul]; gcongr
   _ = 4*r^2 := by ring
 have hd : (1:ℝ)/16≤‖1-x‖*‖1-y‖ := by nlinarith
 nlinarith [sq_nonneg r]

set_option maxHeartbeats 800000 in
lemma quarter_power_bound (p : ℕ) (hp : 2 ≤ p) : (p:ℝ)^(-3/4:ℝ) ≤ 3/4 := by
 have hp0 : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
 have hp2 : (2:ℝ)≤p := by exact_mod_cast hp
 have hs : 4/3 ≤ Real.sqrt (p:ℝ) := by
  nlinarith [Real.sq_sqrt hp0.le, Real.sqrt_nonneg (p:ℝ)]
 calc
  (p:ℝ)^(-3/4:ℝ) ≤ (p:ℝ)^(-(1/2):ℝ) :=
   Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  _ = (Real.sqrt (p:ℝ))⁻¹ := by rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow]
  _ ≤ 3/4 := by apply (inv_le_comm₀ (Real.sqrt_pos.mpr hp0) (by norm_num)).mpr; norm_num; exact hs

set_option maxHeartbeats 800000 in
lemma norm_nat_cpow_le (p : ℕ) (hp : 2≤p) (z : ℂ) (hz : z.re≤-3/4) :
 ‖(p:ℂ)^z‖ ≤ (p:ℝ)^(-3/4:ℝ) := by
 rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
 exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤p)) hz


def factor (q p : ℕ) (a b c d : ℂ) : ℂ :=
 if p.Prime ∧ ¬p∣q then
 ((1-(p:ℂ)^(-c-d))*(1-(p:ℂ)^(-a-d)-(p:ℂ)^(-b-c)+(p:ℂ)^(-c-d))) /
 ((1-(p:ℂ)^(-a-d))*(1-(p:ℂ)^(-b-c))) else 1

def A (q : ℕ) (a b c d : ℂ) : ℂ := ∏' p:ℕ, factor q p a b c d

set_option maxHeartbeats 800000 in
lemma small_pow_ne_one (p : ℕ) (hp : 2≤p) (z : ℂ) (hz : z.re≤-3/4) :
 1-(p:ℂ)^z≠0 := by
 have hb := norm_nat_cpow_le p hp z hz
 have hi := quarter_power_bound p hp
 intro he
 have he' : (p:ℂ)^z=1 := sub_eq_zero.mp he |>.symm
 rw [he', norm_one] at hb
 linarith

set_option maxHeartbeats 800000 in
lemma factor_diff (q p : ℕ) {U : Set ℂ} {a b : ℂ→ℂ} {c d : ℂ}
 (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
 (hx : ∀z∈U, 3/4≤(a z+d).re) (hy : ∀z∈U, 3/4≤(b z+c).re) :
 DifferentiableOn ℂ (fun z => factor q p (a z) (b z) c d) U := by
 by_cases hp : p.Prime ∧ ¬p∣q
 · simp only [factor, hp]
   have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.1.ne_zero
   have hax := (ha.neg.sub_const d).const_cpow (Or.inl hp0)
   have hby := (hb.neg.sub_const c).const_cpow (Or.inl hp0)
   apply ((differentiableOn_const _).mul (((differentiableOn_const _).sub hax).sub hby |>.add_const _)).div
     (((differentiableOn_const _).sub hax).mul ((differentiableOn_const _).sub hby))
   intro z hz
   apply mul_ne_zero
   · apply small_pow_ne_one p hp.1.two_le
     simp only [Pi.neg_apply, Complex.sub_re, Complex.neg_re]
     have := hx z hz
     simp only [Complex.add_re] at this
     linarith
   · apply small_pow_ne_one p hp.1.two_le
     simp only [Pi.neg_apply, Complex.sub_re, Complex.neg_re]
     have := hy z hz
     simp only [Complex.add_re] at this
     linarith
 · simp only [factor, hp, ite_false]
   exact differentiableOn_const _

set_option maxHeartbeats 800000 in
lemma factor_bound (q p : ℕ) (a b c d : ℂ)
 (hx : 3/4≤(a+d).re) (hy : 3/4≤(b+c).re) (hw : 3/4≤(c+d).re) :
 ‖factor q p a b c d-1‖ ≤ 64*(p:ℝ)^(-3/2:ℝ) := by
 by_cases hp : p.Prime ∧ ¬p∣q
 · simp only [factor, hp]
   have hi := quarter_power_bound p hp.1.two_le
   have h := factor_error_bound ((p:ℂ)^(-a-d)) ((p:ℂ)^(-b-c)) ((p:ℂ)^(-c-d))
     ((p:ℝ)^(-3/4:ℝ)) (by positivity) hi
   have he : ((p:ℝ)^(-3/4:ℝ))^2 = (p:ℝ)^(-3/2:ℝ) := by
     rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
     norm_num
   rw [he] at h
   apply h
   all_goals apply norm_nat_cpow_le p hp.1.two_le
   all_goals simp only [Complex.sub_re, Complex.neg_re, Complex.add_re] at *; linarith
 · simp only [factor, hp, ite_false, sub_self, norm_zero]; positivity

set_option maxHeartbeats 800000 in
lemma A_diff (q : ℕ) {U : Set ℂ} (hU : IsOpen U) {a b : ℂ→ℂ} {c d : ℂ}
 (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
 (hx : ∀z∈U, 3/4≤(a z+d).re) (hy : ∀z∈U, 3/4≤(b z+c).re)
 (hw : 3/4≤(c+d).re) : DifferentiableOn ℂ (fun z => A q (a z) (b z) c d) U := by
 have hd := fun p => factor_diff q p ha hb hx hy
 have hs : Summable (fun p:ℕ => 64*(p:ℝ)^(-3/2:ℝ)) :=
   (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).mul_left 64
 have hu : HasProdLocallyUniformlyOn (fun p z => factor q p (a z) (b z) c d)
     (fun z => A q (a z) (b z) c d) U := by
   apply hasProdLocallyUniformlyOn_of_forall_compact hU
   intro K hKU hK
   have h := hs.hasProdUniformlyOn_nat_one_add (f := fun p z => factor q p (a z) (b z) c d-1) hK
     (.of_forall fun p z hz => factor_bound q p (a z) (b z) c d (hx z (hKU hz)) (hy z (hKU hz)) hw)
     (fun p => ((hd p).continuousOn.mono hKU).sub continuousOn_const)
   simpa [A] using h
 exact (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hu).differentiableOn
   (.of_forall fun s => DifferentiableOn.fun_finsetProd (fun p _ => hd p)) hU



end
end AffineTransferEuler

open Filter
open scoped Topology BigOperators
namespace AffineTransferReciprocal
noncomputable section
open scoped Classical

def invZeta (s : ℂ) : ℂ := if s=1 then 0 else (riemannZeta s)⁻¹
@[simp] theorem invZeta_one : invZeta 1 = 0 := by simp [invZeta]

def finiteEuler (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-s))

def invZetaQ (q : ℕ) (s : ℂ) : ℂ := invZeta s / finiteEuler q s

theorem finiteEuler_diff (q : ℕ) : Differentiable ℂ (finiteEuler q) := by
  intro s
  unfold finiteEuler
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const (1:ℂ)).sub (differentiableAt_id.neg.const_cpow (.inl hp0))


end
end AffineTransferReciprocal

open scoped Classical BigOperators
namespace AffineTransferHypothesis
noncomputable section

def GRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z=0 → z.re=1/2

theorem primitive_nontrivial {q:ℕ} [NeZero q] (hq:1<q)
    {χ:DirichletCharacter ℂ q} (hp:χ.IsPrimitive) : χ ≠ 1 := by
  intro he
  have hc : χ.conductor=q := hp
  rw [he, DirichletCharacter.conductor_one] at hc
  omega

end
end AffineTransferHypothesis

open scoped BigOperators Classical
namespace AffineTransferRatios
noncomputable section
def prim (q : ℕ) [NeZero q] := Finset.univ.filter
  (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
def ratio (q : ℕ) [NeZero q] (a b s t : ℂ) :=
  ∑ χ ∈ prim q, χ.LFunction a * χ⁻¹.LFunction b /
    (χ.LFunction s * χ⁻¹.LFunction t)

end
end AffineTransferRatios

open scoped Topology Classical
open Filter Complex Finset
open AffineTransferReciprocal
namespace AffineTransferMain
noncomputable section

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

private theorem inv_zeta_regular_at_one : AnalyticAt ℂ invZeta (1:ℂ) := by
  have han := zetaReg_analytic (show (1:ℂ)≠0 by norm_num)
  have h1 : zetaReg (1:ℂ)=1 := by simp [zetaReg, Complex.Gammaℝ_one]
  have hd : zetaReg (1:ℂ) ≠ 0 := by rw [h1]; exact one_ne_zero
  have hn : AnalyticAt ℂ (fun z:ℂ=>z-1) 1 :=
    (differentiable_id.sub_const (1:ℂ)).analyticAt 1
  apply (hn.div han hd).congr
  filter_upwards [han.continuousAt.eventually_ne hd,
    (isOpen_ne (x:=(0:ℂ))).mem_nhds (show (1:ℂ)≠0 by norm_num)] with z hD hz0
  by_cases hz1 : z=1
  · subst z
    simp [invZeta]
  · have hZ : zetaReg z = (z-1)*riemannZeta z := by
      simpa [R,Z,finiteEuler] using R_eq 1 hz0 hz1
    change (z-1)/zetaReg z = invZeta z
    rw [invZeta,ite_eq_right hz1,hZ,div_eq_mul_inv,mul_inv_rev]
    field_simp [sub_ne_zero.mpr hz1]

private theorem inv_zeta_regular (hGRH : AffineTransferHypothesis.GRH) {s : ℂ} (hs : 1/2<s.re) :
    AnalyticAt ℂ invZeta s := by
  by_cases hs1 : s=1
  · subst s
    exact inv_zeta_regular_at_one
  · have hζ : riemannZeta s ≠ 0 := by
      by_cases hlt : s.re<1
      · intro hz
        have hc := hGRH 1 (1:DirichletCharacter ℂ 1) s (by linarith) hlt (by simpa using hz)
        linarith
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hlt)
    have han : AnalyticAt ℂ riemannZeta s :=
      (DifferentiableOn.analyticOnNhd
        (fun z hz=>(differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne) s hs1
    apply (han.inv hζ).congr
    filter_upwards [(isOpen_ne (x:=(1:ℂ))).mem_nhds hs1] with z hz
    simp [invZeta,hz]

theorem invZetaQ_analytic (hGRH : AffineTransferHypothesis.GRH) (q:ℕ) :
    AnalyticOnNhd ℂ (invZetaQ q) {s:ℂ | 1/2<s.re} := by
  intro s hs
  have hi : AnalyticAt ℂ invZeta s := inv_zeta_regular hGRH hs
  have he : AnalyticAt ℂ (finiteEuler q) s := (finiteEuler_diff q).analyticAt s
  exact hi.div he (finiteEuler_ne (by change 1/2<s.re at hs; linarith))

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
  Z q (c+d)*invZetaQ q (a+d)*invZetaQ q (b+c)*AffineTransferEuler.A q a b c d

set_option maxHeartbeats 1000000 in
theorem B_curve_diff (hGRH:AffineTransferHypothesis.GRH) (q:ℕ) {U:Set ℂ} (hU:IsOpen U)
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
    (AffineTransferEuler.A_diff q hU ha hb hx hy hw)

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
theorem numerator_curve_diff (hGRH:AffineTransferHypothesis.GRH) (q:ℕ) [NeZero q]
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
    B q a b c d = Z q (c+d)/(Z q (a+d)*Z q (b+c))*AffineTransferEuler.A q a b c d := by
  rw [B,invZetaQ_eq q had,invZetaQ_eq q hbc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end AffineTransferMain

open scoped Topology Classical
open Complex Set
open AffineTransferMain
namespace AffineTransferPath
noncomputable section

def arg (A c:ℝ) (z:ℂ) : ℂ := 1/2+(A:ℂ)*Complex.I+(c:ℂ)*z
def strip : Set ℂ := {z:ℂ | |z.re|<1/4}
def pole (A B c d:ℝ) : ℂ := -((A+B:ℝ):ℂ)*Complex.I/((c+d:ℝ):ℂ)

theorem strip_open : IsOpen strip := by
  unfold strip
  exact isOpen_lt (Complex.continuous_re.abs) continuous_const

theorem arg_re (A c:ℝ) (z:ℂ) : (arg A c z).re=1/2+c*z.re := by
  simp [arg,Complex.mul_re]

theorem arg_diff (A c:ℝ) : Differentiable ℂ (arg A c) := by
  unfold arg
  fun_prop

theorem arg_range (A c:ℝ) (hc:|c|≤1) {z:ℂ} (hz:z∈strip) :
    1/4<(arg A c z).re ∧ (arg A c z).re<3/4 := by
  rw [arg_re]
  have hh : |c*z.re|<1/4 := by
    calc
      _ = |c| * |z.re| := abs_mul _ _
      _ ≤ 1*|z.re| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ < _ := by simpa only [one_mul] using (show |z.re|<1/4 from hz)
  rw [abs_lt] at hh
  constructor <;> linarith

theorem pole_re (A B c d:ℝ) : (pole A B c d).re=0 := by
  simp [pole,Complex.div_re,Complex.mul_re,Complex.mul_im]

theorem pole_mem (A B c d:ℝ) : pole A B c d∈strip := by
  change |(pole A B c d).re|<1/4
  rw [pole_re]
  norm_num

theorem arg_sum_identity (A B c d:ℝ) (hcd:c+d≠0) (z:ℂ) :
    arg A c z+arg B d z-1=((c+d:ℝ):ℂ)*(z-pole A B c d) := by
  have hc : ((c+d:ℝ):ℂ)≠0 := by exact_mod_cast hcd
  unfold arg pole
  push_cast
  push_cast at hc
  field_simp [hc]
  ring

theorem path_numerator_diff (hGRH:AffineTransferHypothesis.GRH) (q:ℕ) [NeZero q]
    (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>numerator q (arg A c z) (arg B d z) s t) strip := by
  apply numerator_curve_diff hGRH q strip_open (arg_diff A c).differentiableOn (arg_diff B d).differentiableOn
  · intro z hz
    have hh:=arg_range A c hc hz
    constructor <;> linarith
  · intro z hz
    have hh:=arg_range B d hd hz
    constructor <;> linarith
  · intro z hz
    rw [Complex.add_re]
    linarith [(arg_range A c hc hz).1]
  · intro z hz
    rw [Complex.add_re]
    linarith [(arg_range B d hd hz).1]
  · intro z hz
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re]
    linarith [(arg_range B d hd hz).2]
  · intro z hz
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re]
    linarith [(arg_range A c hc hz).2]
  · rw [Complex.add_re]
    linarith

theorem path_main_analytic (hGRH:AffineTransferHypothesis.GRH) (q:ℕ) [NeZero q]
    (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    AnalyticOnNhd ℂ (mainAlong q (arg A c) (arg B d) s t (pole A B c d) ((c+d:ℝ):ℂ)) strip :=
  mainAlong_analytic q strip_open (path_numerator_diff hGRH q A B c d hc hd s t hs ht)

theorem path_main_eq (q:ℕ) [NeZero q] (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1)
    (hcd:c+d≠0) (s t:ℂ) {z:ℂ} (hz:z∈strip) (hzp:z≠pole A B c d) :
    mainAlong q (arg A c) (arg B d) s t (pole A B c d) ((c+d:ℝ):ℂ) z =
      rawRegularized q (arg A c z) (arg B d z) s t := by
  have hzero : numerator q (arg A c (pole A B c d)) (arg B d (pole A B c d)) s t=0 := by
    have he := arg_sum_identity A B c d hcd (pole A B c d)
    rw [sub_self,mul_zero] at he
    have hb : arg B d (pole A B c d)=1-arg A c (pole A B c d) := by linear_combination he
    rw [hb]
    have hr := arg_range A c hc (pole_mem A B c d)
    exact numerator_reflect q _ s t (by linarith) (by linarith)
  apply mainAlong_eq q hzp (by exact_mod_cast hcd) (arg_sum_identity A B c d hcd z) hzero
  · intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re,Complex.zero_re] at h
    linarith [(arg_range A c hc hz).1,(arg_range B d hd hz).1]
  · intro he
    have h := congrArg Complex.re he
    norm_num only [Complex.sub_re,Complex.zero_re] at h
    have htwo : (2:ℂ).re=2 := by norm_num
    rw [htwo] at h
    linarith [(arg_range A c hc hz).2,(arg_range B d hd hz).2]

theorem ratio_curve_diff (q:ℕ) [NeZero q] (hq:1<q) {U:Set ℂ} {a b:ℂ→ℂ}
    (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U) (s t:ℂ) :
    DifferentiableOn ℂ (fun z=>AffineTransferRatios.ratio q (a z) (b z) s t) U := by
  intro z hz
  unfold AffineTransferRatios.ratio
  apply DifferentiableWithinAt.fun_sum
  intro χ hχ
  have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
  have hχ1 := AffineTransferHypothesis.primitive_nontrivial hq hp
  have hχi : χ⁻¹≠1 := by
    intro he
    apply hχ1
    have hh:=congrArg (fun ξ:DirichletCharacter ℂ q=>ξ⁻¹) he
    simpa using hh
  have hla := (DirichletCharacter.differentiable_LFunction hχ1 (a z)).comp_differentiableWithinAt z (ha z hz)
  have hlb := (DirichletCharacter.differentiable_LFunction hχi (b z)).comp_differentiableWithinAt z (hb z hz)
  exact (hla.mul hlb).div_const _

def errorPath (q:ℕ) [NeZero q] (A B c d:ℝ) (s t:ℂ) (z:ℂ) : ℂ :=
  (AffineTransferRatios.ratio q (arg A c z) (arg B d z) s t -
    mainAlong q (arg A c) (arg B d) s t (pole A B c d) ((c+d:ℝ):ℂ) z)/(q:ℂ)

theorem errorPath_analytic (hGRH:AffineTransferHypothesis.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    AnalyticOnNhd ℂ (errorPath q A B c d s t) strip := by
  have hr := (ratio_curve_diff q hq (arg_diff A c).differentiableOn
    (arg_diff B d).differentiableOn s t).analyticOnNhd strip_open
  have hm := path_main_analytic hGRH q A B c d hc hd s t hs ht
  exact (hr.sub hm).div_const

end
end AffineTransferPath

open Set Complex
open scoped Topology

namespace AffineTransferRectangle
noncomputable section

private def rect (h T : ℝ) := Icc (0:ℝ) h ×ℂ Icc (-T) T
private def inside (h T : ℝ) := Ioo (0:ℝ) h ×ℂ Ioo (-T) T

private theorem mem_rect {h T : ℝ} {z : ℂ} : z ∈ rect h T ↔
    0≤z.re ∧ z.re≤h ∧ |z.im|≤T := by
  simp only [rect,Complex.mem_reProdIm,Set.mem_Icc,abs_le]
  tauto

private theorem mem_inside {h T : ℝ} {z : ℂ} : z ∈ inside h T ↔
    0<z.re ∧ z.re<h ∧ |z.im|<T := by
  simp only [inside,Complex.mem_reProdIm,Set.mem_Ioo,abs_lt]
  tauto

private theorem rect_closure {h T : ℝ} (hh : 0<h) (hT : 0<T) :
    closure (inside h T)=rect h T := by
  unfold inside rect
  rw [Complex.closure_reProdIm,closure_Ioo hh.ne,closure_Ioo (by linarith : -T≠T)]

private theorem rect_compact (h T : ℝ) : IsCompact (rect h T) :=
  isCompact_Icc.reProdIm isCompact_Icc

private theorem front_cases {h T : ℝ} (hh : 0<h) (hT : 0<T)
    {z : ℂ} (hz : z∈frontier (inside h T)) :
    z∈rect h T ∧ (z.re=0 ∨ z.re=h ∨ |z.im|=T) := by
  have ho : IsOpen (inside h T) := isOpen_Ioo.reProdIm isOpen_Ioo
  rw [frontier,ho.interior_eq,rect_closure hh hT] at hz
  refine ⟨hz.1,?_⟩
  have h := mem_rect.mp hz.1
  by_contra! hn
  exact hz.2 (mem_inside.mpr
    ⟨lt_of_le_of_ne h.1 (fun he=>hn.1 he.symm),lt_of_le_of_ne h.2.1 hn.2.1,
      lt_of_le_of_ne h.2.2 hn.2.2⟩)

private def wave (h : ℝ) : ℝ := Real.pi/(2*h)
private def barrier (h T x y : ℝ) : ℝ :=
  Real.sqrt 2*Real.cos (wave h*(x-h/2))*Real.cosh (wave h*y)/Real.cosh (wave h*T)

private theorem wave_pos {h : ℝ} (hh : 0<h) : 0<wave h := by unfold wave; positivity

private theorem cos_height {h x : ℝ} (hh : 0<h) (hx : 0≤x) (hx' : x≤h) :
    Real.sqrt 2/2 ≤ Real.cos (wave h*(x-h/2)) := by
  have hAbs : |x-h/2|≤h/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hk := wave_pos hh
  have hWin : |wave h*(x-h/2)|≤Real.pi/4 := by
    rw [abs_mul,abs_of_pos hk]
    calc
      _ ≤ wave h*(h/2) := mul_le_mul_of_nonneg_left hAbs hk.le
      _ = _ := by unfold wave; field_simp [hh.ne']; norm_num
  rw [← Real.cos_pi_div_four, ← Real.cos_abs (wave h*(x-h/2))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hWin

private theorem barrier_nonneg {h T x y : ℝ} (hh : 0<h) (hx : 0≤x) (hx' : x≤h) :
    0≤barrier h T x y := by
  have hc := cos_height hh hx hx'
  have hcos : 0≤Real.cos (wave h*(x-h/2)) := by
    exact (by positivity : 0≤Real.sqrt 2/2).trans hc
  unfold barrier
  positivity

private theorem barrier_ge_one {h T x y : ℝ} (hh : 0<h) (hx : 0≤x) (hx' : x≤h)
    (hy : |y|=T) : 1≤barrier h T x y := by
  have hc := cos_height hh hx hx'
  have hch : Real.cosh (wave h*y)=Real.cosh (wave h*T) := by
    rw [← Real.cosh_abs (wave h*y),abs_mul,abs_of_pos (wave_pos hh),hy]
  unfold barrier
  rw [hch,mul_div_cancel_right₀ _ (Real.cosh_pos _).ne']
  have h := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 2)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]



private def cap (A R U : ℝ) : ℝ := max 1 (U/min A R)

private def affine (h A R : ℝ) (z : ℂ) : ℂ :=
  (1-z/(h:ℂ))*((Real.log A:ℝ):ℂ)+(z/(h:ℂ))*((Real.log R:ℝ):ℂ)

private def holBarrier (h T : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt 2:ℝ):ℂ)*Complex.cos ((wave h:ℂ)*(z-((h/2:ℝ):ℂ)))/
    ((Real.cosh (wave h*T):ℝ):ℂ)

private def gain (h T A R U : ℝ) (z : ℂ) : ℂ :=
  affine h A R z+((Real.log (cap A R U):ℝ):ℂ)*holBarrier h T z

private theorem cos_re (z : ℂ) :
    (Complex.cos z).re=Real.cos z.re*Real.cosh z.im := by
  rw [Complex.cos_eq,← Complex.ofReal_cos,← Complex.ofReal_cosh,
    ← Complex.ofReal_sin,← Complex.ofReal_sinh]
  simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_add]

private theorem real_holBarrier (h T : ℝ) (z : ℂ) :
    (holBarrier h T z).re=barrier h T z.re z.im := by
  unfold holBarrier barrier
  rw [Complex.div_ofReal_re,Complex.mul_re,cos_re]
  have hre : ((wave h:ℂ)*(z-((h/2:ℝ):ℂ))).re=wave h*(z.re-h/2) := by
    simp [Complex.mul_re,Complex.sub_re]
  have him : ((wave h:ℂ)*(z-((h/2:ℝ):ℂ))).im=wave h*z.im := by
    simp [Complex.mul_im,Complex.sub_im]
  rw [hre,him]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private theorem real_gain (h T A R U : ℝ) (z : ℂ) :
    (gain h T A R U z).re =
      (1-z.re/h)*Real.log A+(z.re/h)*Real.log R+
        Real.log (cap A R U)*barrier h T z.re z.im := by
  unfold gain affine
  simp [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.div_ofReal_re,real_holBarrier]

private theorem entire_damp (h T A R U : ℝ) :
    Differentiable ℂ (fun z:ℂ => Complex.exp (-gain h T A R U z)) := by
  unfold gain affine holBarrier
  fun_prop

private theorem normalize_iff (a z : ℂ) :
    ‖a*Complex.exp (-z)‖≤1 ↔ ‖a‖≤Real.exp z.re := by
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,← div_eq_mul_inv]
  exact div_le_one₀ (Real.exp_pos _)



theorem bound (f : ℂ → ℂ) (h T A R U : ℝ)
    (hh : 0<h) (hT : 0<T) (hA : 0<A) (hR : 0<R) (hU : 0<U)
    (hf : ContinuousOn f {z:ℂ | 0≤z.re ∧ z.re≤h ∧ |z.im|≤T})
    (hd : DifferentiableOn ℂ f {z:ℂ | 0<z.re ∧ z.re<h ∧ |z.im|<T})
    (hleft : ∀ y:ℝ, |y|≤T → ‖f ((y:ℂ)*Complex.I)‖≤A)
    (hright : ∀ y:ℝ, |y|≤T → ‖f ((h:ℂ)+(y:ℂ)*Complex.I)‖≤R)
    (htop : ∀ z:ℂ, 0≤z.re → z.re≤h → |z.im|=T → ‖f z‖≤U) :
    ∀ x y:ℝ, 0≤x → x≤h → |y|≤T →
      ‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        A^(1-x/h)*R^(x/h)*(cap A R U)^(barrier h T x y) := by
  let m := gain h T A R U
  let F := fun z:ℂ => f z*Complex.exp (-m z)
  have hM : 0<cap A R U := zero_lt_one.trans_le (le_max_left _ _)
  have hL : 0≤Real.log (cap A R U) := Real.log_nonneg (le_max_left _ _)
  have hmin : 0 < min A R := lt_min hA hR
  have hD : DiffContOnCl ℂ F (inside h T) := by
    have hg := entire_damp h T A R U
    refine ⟨(hd.mono fun _ hz=>mem_inside.mp hz).mul hg.differentiableOn,?_⟩
    rw [rect_closure hh hT]
    exact (hf.mono fun _ hz=>mem_rect.mp hz).mul hg.continuous.continuousOn
  have hSub : inside h T ⊆ rect h T := by
    rw [← rect_closure hh hT]
    exact subset_closure
  have hBound := (rect_compact h T).isBounded.subset hSub
  have hFront : ∀ z ∈ frontier (inside h T), ‖F z‖≤1 := by
    intro z hz
    obtain ⟨hzr,hside⟩ := front_cases hh hT hz
    have hz' := mem_rect.mp hzr
    have hbar := barrier_nonneg (T:=T) (y:=z.im) hh hz'.1 hz'.2.1
    have hℓ : 0≤Real.log (cap A R U)*barrier h T z.re z.im := mul_nonneg hL hbar
    apply (normalize_iff (f z) (m z)).2
    rcases hside with hx|hx|hy
    · have he : z = (z.im:ℂ)*Complex.I := by
        have h := (Complex.re_add_im z).symm
        simpa [hx] using h
      have hb : ‖f z‖≤A := by rw [he]; exact hleft _ hz'.2.2
      refine hb.trans ((Real.exp_log hA).symm.le.trans (Real.exp_le_exp.mpr ?_))
      change Real.log A ≤ (gain h T A R U z).re
      rw [real_gain,hx]
      simp only [zero_div,sub_zero,one_mul,zero_mul,add_zero]
      exact le_add_of_nonneg_right (by simpa only [hx] using hℓ)
    · have he : z = (h:ℂ)+(z.im:ℂ)*Complex.I := by
        have h := (Complex.re_add_im z).symm
        simpa [hx] using h
      have hb : ‖f z‖≤R := by rw [he]; exact hright _ hz'.2.2
      refine hb.trans ((Real.exp_log hR).symm.le.trans (Real.exp_le_exp.mpr ?_))
      change Real.log R ≤ (gain h T A R U z).re
      rw [real_gain,hx,div_self hh.ne',sub_self,zero_mul,one_mul,zero_add]
      exact le_add_of_nonneg_right (by simpa only [hx] using hℓ)
    · refine (htop z hz'.1 hz'.2.1 hy).trans
        ((Real.exp_log hU).symm.le.trans (Real.exp_le_exp.mpr ?_))
      change Real.log U ≤ (gain h T A R U z).re
      rw [real_gain]
      have hw0 : 0≤z.re/h := div_nonneg hz'.1 hh.le
      have hw1 : z.re/h≤1 := (div_le_one₀ hh).mpr hz'.2.1
      have hbase : Real.log (min A R) ≤ (1-z.re/h)*Real.log A+z.re/h*Real.log R := by
        calc
          _ = (1-z.re/h)*Real.log (min A R)+(z.re/h)*Real.log (min A R) := by ring
          _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left (Real.log_le_log hmin (min_le_left _ _)) (sub_nonneg.mpr hw1))
            (mul_le_mul_of_nonneg_left (Real.log_le_log hmin (min_le_right _ _)) hw0)
      have hbig : U ≤ min A R*cap A R U := by
        calc
          _ = min A R*(U/min A R) := by field_simp [hmin.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hmin.le
      have hb := Real.log_le_log hU hbig
      rw [Real.log_mul hmin.ne' hM.ne'] at hb
      exact hb.trans (add_le_add hbase (by
        have hh' := barrier_ge_one hh hz'.1 hz'.2.1 hy
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh' hL))
  intro x y hx hx' hy
  let z : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
  have hzr : z.re=x := by simp [z,Complex.mul_re]
  have hzi : z.im=y := by simp [z,Complex.mul_im]
  have hz : z∈closure (inside h T) := by
    rw [rect_closure hh hT]
    exact mem_rect.mpr ⟨hzr.symm ▸ hx,hzr.symm ▸ hx',hzi.symm ▸ hy⟩
  have hF := Complex.norm_le_of_forall_mem_frontier_norm_le hBound hD hFront hz
  have hN : ‖f z‖≤Real.exp (m z).re := (normalize_iff (f z) (m z)).1 hF
  change ‖f z‖≤_
  refine hN.trans_eq ?_
  change Real.exp (gain h T A R U z).re = _
  rw [real_gain,hzr,hzi,Real.rpow_def_of_pos hA,Real.rpow_def_of_pos hR,Real.rpow_def_of_pos hM,
    ← Real.exp_add,← Real.exp_add]
  congr 1
  ring


end
end AffineTransferRectangle

private theorem affineRectangleBound :
  ∀ (f : ℂ → ℂ) (h T A R U : ℝ),
  0 < h → 0 < T → 0 < A → 0 < R → 0 < U →
  ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ h ∧ |z.im| ≤ T} →
  DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < h ∧ |z.im| < T} →
  (∀ y : ℝ, |y| ≤ T → ‖f ((y : ℂ)*Complex.I)‖ ≤ A) →
  (∀ y : ℝ, |y| ≤ T → ‖f ((h : ℂ)+(y : ℂ)*Complex.I)‖ ≤ R) →
  (∀ z : ℂ, 0 ≤ z.re → z.re ≤ h → |z.im| = T → ‖f z‖ ≤ U) →
  ∀ x y : ℝ, 0 ≤ x → x ≤ h → |y| ≤ T →
    let k := Real.pi/(2*h)
    let b := Real.sqrt 2 * Real.cos (k*(x-h/2)) * Real.cosh (k*y) / Real.cosh (k*T)
    ‖f ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      A^(1-x/h) * R^(x/h) * (max 1 (U/min A R))^b :=
  AffineTransferRectangle.bound

open Filter
namespace AffineTransferBoundary
noncomputable section

private theorem fill {f : ℝ → ℝ} (hc : Continuous f) {T p C : ℝ}
    (hT : 0<T) (hb : ∀ y, |y|≤T → y≠p → f y≤C) (y : ℝ) (hy : |y|≤T) :
    f y≤C := by
  by_cases h : y=p
  · subst p
    obtain ⟨hy0,hy1⟩ := abs_le.mp hy
    by_cases hy' : -T<y
    · have ht : Tendsto f (𝓝[<] y) (𝓝 (f y)) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply le_of_tendsto ht
      filter_upwards [Ico_mem_nhdsLT hy'] with x hx
      exact hb x (abs_le.mpr ⟨hx.1,hx.2.le.trans hy1⟩) hx.2.ne
    · have hy' : y<T := by linarith
      have ht : Tendsto f (𝓝[>] y) (𝓝 (f y)) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply le_of_tendsto ht
      filter_upwards [Ioc_mem_nhdsGT hy'] with x hx
      exact hb x (abs_le.mpr ⟨hy0.trans hx.1.le,hx.2⟩) hx.1.ne'
  · exact hb y hy h

private theorem weaken_left (A U z : ℝ) (hA : 0<A) (hU : 0<U) (hz' : z≤1) :
    (min A U)^(1-z)*U^z ≤ A^(1-z)*U^z := by
  have h := Real.rpow_le_rpow (lt_min hA hU).le (min_le_left A U) (sub_nonneg.mpr hz')
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem bound (F : ℂ→ℂ) (L A U : ℝ) (hL : 0<L) (hA : 0<A) (hU : 0<U)
    (p : ℂ) (hp : p.re=0)
    (hCont : ContinuousOn F {z:ℂ | 0≤z.re ∧ z.re≤1/8 ∧ |z.im|≤9*L})
    (hDiff : DifferentiableOn ℂ F {z:ℂ | 0<z.re ∧ z.re<1/8 ∧ |z.im|<9*L})
    (hVert : Continuous (fun y:ℝ => F ((y:ℂ)*Complex.I)))
    (hLeft : ∀ y:ℝ, |y|≤9*L → (y:ℂ)*Complex.I≠p → ‖F ((y:ℂ)*Complex.I)‖≤A)
    (hCoarse : ∀ z:ℂ, 0≤z.re → z.re≤1/8 → |z.im|≤9*L → z≠p → ‖F z‖≤U)
    (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1/8) :
    ‖F (δ:ℂ)‖ ≤ A^(1-8*δ)*U^(8*δ)*
      (max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L)) := by
  let T := 9*L
  have hT : 0<T := by unfold T; positivity
  have hmin : 0 < min A U := lt_min hA hU
  have hpne {y : ℝ} (h : y≠p.im) : (y:ℂ)*Complex.I≠p := by
    intro he
    apply h
    simpa [Complex.mul_im] using congrArg Complex.im he
  have hleft (y : ℝ) (hy : |y|≤T) : ‖F ((y:ℂ)*Complex.I)‖≤ min A U := by
    apply fill hVert.norm (p:=p.im) hT ?_ y hy
    intro x hx hxp
    have hre : ((x:ℂ)*Complex.I).re=0 := by simp [Complex.mul_re]
    have him : ((x:ℂ)*Complex.I).im=x := by simp [Complex.mul_im]
    exact le_min (hLeft x hx (hpne hxp)) (hCoarse ((x:ℂ)*Complex.I) (by rw [hre])
      (by rw [hre]; norm_num) (by rw [him]; exact hx) (hpne hxp))
  have hright (y : ℝ) (hy : |y|≤T) : ‖F (((1/8:ℝ):ℂ)+(y:ℂ)*Complex.I)‖≤U := by
    let z : ℂ := ((1/8:ℝ):ℂ)+(y:ℂ)*Complex.I
    have hre : z.re=1/8 := by simp [z,Complex.add_re,Complex.mul_re]
    have him : z.im=y := by simp [z,Complex.add_im,Complex.mul_im]
    refine hCoarse z (by rw [hre]; norm_num) (le_of_eq hre) (by rw [him]; exact hy) ?_
    intro hz
    rw [hz,hp] at hre
    norm_num at hre
  have htop (z : ℂ) (hz0 : 0≤z.re) (hz1 : z.re≤1/8) (hzi : |z.im|=T) : ‖F z‖≤U := by
    by_cases hzp : z=p
    · have hre : z.re=0 := hzp ▸ hp
      have he : z=(z.im:ℂ)*Complex.I := by
        simpa [hre] using (Complex.re_add_im z).symm
      rw [he]
      exact (hleft z.im hzi.le).trans (min_le_right _ _)
    · exact hCoarse z hz0 hz1 hzi.le hzp
  have hb := affineRectangleBound F (1/8) T (min A U) U U (by norm_num) hT hmin hU hU
    hCont hDiff hleft hright htop δ 0 hδ.le hδ' (by simpa using hT.le)
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hb
  have hcap : max 1 (U/min (min A U) U)=max 1 (U/A) := by
    rw [min_eq_left (min_le_right A U)]
    by_cases h : A≤U
    · rw [min_eq_left h]
    · have h' := le_of_not_ge h
      rw [min_eq_right h',div_self hU.ne',max_self,max_eq_left ((div_le_one₀ hA).mpr h')]
  rw [hcap,show δ/((1:ℝ)/8)=8*δ by ring] at hb
  have hcos : (Real.pi/(2*((1:ℝ)/8)))*T=36*Real.pi*L := by unfold T; ring
  rw [hcos] at hb
  have hExp :
      Real.sqrt 2*Real.cos (Real.pi/(2*(1/8:ℝ))*(δ-(1/8:ℝ)/2)) *
        Real.cosh (Real.pi/(2*(1/8:ℝ))*0) / Real.cosh (36*Real.pi*L) ≤
          Real.sqrt 2/Real.cosh (36*Real.pi*L) := by
    simp only [mul_zero, Real.cosh_zero, mul_one]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)) (Real.cosh_pos _).le
  have hcap0 : 1≤ max 1 (U/A) := le_max_left _ _
  have hB : 0≤(min A U)^(1-8*δ)*U^(8*δ) := by positivity
  exact hb.trans (mul_le_mul
    (weaken_left A U (8*δ) hA hU (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hcap0 hExp) (by positivity) (by positivity))

end
end AffineTransferBoundary

open Set Filter Complex
open scoped Topology
namespace AffineTransferCore
noncomputable section

def err (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  AffineTransferRatios.ratio q a b s t - AffineTransferMain.rawRegularized q a b s t

private theorem arg_im (A c : ℝ) (z : ℂ) :
    (AffineTransferPath.arg A c z).im = A+c*z.im := by
  simp [AffineTransferPath.arg,Complex.add_im,Complex.mul_im]

private theorem span (L A c : ℝ) (hA : |A|≤91*L) (hc : |c|≤1)
    {z : ℂ} (hz0 : 0≤z.re) (hz1 : z.re≤1/8) (hzi : |z.im|≤9*L) :
    |(AffineTransferPath.arg A c z).re-1/2|≤1/8 ∧
      |(AffineTransferPath.arg A c z).im|≤100*L := by
  constructor
  · rw [AffineTransferPath.arg_re,add_sub_cancel_left,abs_mul,abs_of_nonneg hz0]
    exact (mul_le_mul_of_nonneg_right hc hz0).trans (by simpa using hz1)
  · rw [arg_im]
    have h : |c*z.im|≤9*L := by
      rw [abs_mul]
      exact (mul_le_mul hc hzi (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)

theorem bound (q : ℕ) [NeZero q] (hq : 1<q) (hGRH : AffineTransferHypothesis.GRH)
    (L A U : ℝ) (hL : 0<L) (hA : 0<A) (hU : 0<U)
    (s t : ℂ) (hs : 1/2<s.re) (ht : 1/2<t.re)
    (hLeft : ∀ a b : ℂ, a.re=1/2 → b.re=1/2 → |a.im|≤100*L → |b.im|≤100*L →
      a+b≠1 → ‖err q a b s t‖≤A)
    (hCoarse : ∀ a b : ℂ, |a.re-1/2|≤1/8 → |b.re-1/2|≤1/8 →
      |a.im|≤100*L → |b.im|≤100*L → a+b≠1 → ‖err q a b s t‖≤U)
    (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1/8) (a b : ℂ)
    (ha : |a.re-1/2|≤δ) (hb : |b.re-1/2|≤δ) (hab : δ≤|a.re+b.re-1|)
    (hai : |a.im|≤91*L) (hbi : |b.im|≤91*L) :
    ‖err q a b s t‖ ≤ A^(1-8*δ)*U^(8*δ)*
      (max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L)) := by
  let c := (a.re-1/2)/δ
  let d := (b.re-1/2)/δ
  let pole := AffineTransferPath.pole a.im b.im c d
  let f := fun z => (q:ℂ)*AffineTransferPath.errorPath q a.im b.im c d s t z
  have hc : |c|≤1 := by
    dsimp [c]
    rw [abs_div,abs_of_pos hδ]
    exact (div_le_one₀ hδ).mpr ha
  have hd : |d|≤1 := by
    dsimp [d]
    rw [abs_div,abs_of_pos hδ]
    exact (div_le_one₀ hδ).mpr hb
  have hcd : c+d≠0 := by
    intro hz
    have he : c+d=(a.re+b.re-1)/δ := by unfold c d; ring
    have hr : a.re+b.re-1=0 := (div_eq_zero_iff.mp (he.symm.trans hz)).resolve_right hδ.ne'
    rw [hr,abs_zero] at hab
    linarith
  let a' := AffineTransferPath.arg a.im c
  let b' := AffineTransferPath.arg b.im d
  have hq0 : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hPole : pole.re=0 := AffineTransferPath.pole_re _ _ _ _
  have hstrip {z : ℂ} (z0 : 0≤z.re) (z1 : z.re≤1/8) :
      z ∈ AffineTransferPath.strip := by
    change |z.re|<1/4
    rw [abs_of_nonneg z0]
    linarith
  have hOff {z : ℂ} (hz : z ∈ AffineTransferPath.strip) (hp : z≠pole) :
      f z=err q (a' z) (b' z) s t := by
    unfold f AffineTransferPath.errorPath err
    rw [AffineTransferPath.path_main_eq q a.im b.im c d hc hd hcd s t hz hp]
    field_simp [hq0]
    rfl
  have hOff1 {z : ℂ} (hp : z≠pole) : a' z+b' z≠1 := by
    apply sub_ne_zero.mp
    unfold a' b'
    rw [AffineTransferPath.arg_sum_identity a.im b.im c d hcd z]
    exact mul_ne_zero (by exact_mod_cast hcd) (sub_ne_zero.mpr hp)
  have han : AnalyticOnNhd ℂ f AffineTransferPath.strip := by
    intro z hz
    unfold f
    exact analyticAt_const.mul (AffineTransferPath.errorPath_analytic hGRH q hq
      a.im b.im c d hc hd s t hs ht z hz)
  have hCont : ContinuousOn f {z:ℂ | 0≤z.re ∧ z.re≤1/8 ∧ |z.im|≤9*L} :=
    han.continuousOn.mono (fun _ hz=>hstrip hz.1 hz.2.1)
  have hDiff : DifferentiableOn ℂ f {z:ℂ | 0<z.re ∧ z.re<1/8 ∧ |z.im|<9*L} :=
    han.differentiableOn.mono (fun _ hz=>hstrip hz.1.le hz.2.1.le)
  have hVert : Continuous (fun y:ℝ => f ((y:ℂ)*Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hh : ((y:ℂ)*Complex.I) ∈ AffineTransferPath.strip := by
      change |((y:ℂ)*Complex.I).re|<1/4
      simp [Complex.mul_re]
    exact ContinuousAt.comp' (f:=fun x:ℝ=>(x:ℂ)*Complex.I) (x:=y)
      (han _ hh).continuousAt (by fun_prop)
  have hl (y : ℝ) (hy : |y|≤9*L) (hp : (y:ℂ)*Complex.I≠pole) :
      ‖f ((y:ℂ)*Complex.I)‖≤A := by
    let z : ℂ := (y:ℂ)*Complex.I
    have hre : z.re=0 := by simp [z,Complex.mul_re]
    have him : z.im=y := by simp [z,Complex.mul_im]
    have h0 : 0≤z.re := by rw [hre]
    have h1 : z.re≤1/8 := by rw [hre]; norm_num
    have hi : |z.im|≤9*L := by rw [him]; exact hy
    change ‖f z‖≤A
    rw [hOff (hstrip h0 h1) hp]
    have haa : (a' z).re=1/2 := by unfold a'; rw [AffineTransferPath.arg_re,hre,mul_zero,add_zero]
    have hbb : (b' z).re=1/2 := by unfold b'; rw [AffineTransferPath.arg_re,hre,mul_zero,add_zero]
    exact hLeft _ _ haa hbb (span L a.im c hai hc h0 h1 hi).2
      (span L b.im d hbi hd h0 h1 hi).2 (hOff1 hp)
  have hu (z : ℂ) (hz0 : 0≤z.re) (hz1 : z.re≤1/8) (hzi : |z.im|≤9*L) (hp : z≠pole) :
      ‖f z‖≤U := by
    rw [hOff (hstrip hz0 hz1) hp]
    obtain ⟨har,hai'⟩ := span L a.im c hai hc hz0 hz1 hzi
    obtain ⟨hbr,hbi'⟩ := span L b.im d hbi hd hz0 hz1 hzi
    exact hCoarse _ _ har hbr hai' hbi' (hOff1 hp)
  have hv := AffineTransferBoundary.bound f L A U hL hA hU pole hPole hCont hDiff hVert hl hu δ hδ hδ'
  have hz0 : 0≤(δ:ℂ).re := by simpa using hδ.le
  have hz1 : (δ:ℂ).re≤1/8 := by simpa using hδ'
  have hneq : (δ:ℂ)≠pole := by
    intro he
    have hh := congrArg Complex.re he
    rw [Complex.ofReal_re,hPole] at hh
    linarith
  have heA : a' (δ:ℂ)=a := by
    apply Complex.ext
    · unfold a'
      rw [AffineTransferPath.arg_re,Complex.ofReal_re]
      unfold c
      rw [div_mul_cancel₀ _ hδ.ne']
      ring
    · unfold a'
      rw [arg_im,Complex.ofReal_im,mul_zero,add_zero]
  have heB : b' (δ:ℂ)=b := by
    apply Complex.ext
    · unfold b'
      rw [AffineTransferPath.arg_re,Complex.ofReal_re]
      unfold d
      rw [div_mul_cancel₀ _ hδ.ne']
      ring
    · unfold b'
      rw [arg_im,Complex.ofReal_im,mul_zero,add_zero]
  rw [hOff (hstrip hz0 hz1) hneq,heA,heB] at hv
  exact hv

end
end AffineTransferCore

open Complex
open scoped Topology BigOperators
namespace AffineTransferCore
noncomputable section

theorem inv_identity (q : ℕ) (z : ℂ) :
    (if z=1 then 0 else
      (riemannZeta z * ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-z)))⁻¹) =
      AffineTransferReciprocal.invZetaQ q z := by
  by_cases hz : z=1
  · rw [ite_eq_left hz,AffineTransferReciprocal.invZetaQ]
    simp [AffineTransferReciprocal.invZeta,hz]
  · rw [ite_eq_right hz,AffineTransferMain.invZetaQ_eq q hz]
    rfl

end
end AffineTransferCore


theorem Conjectures.Goldbach.AlpogeRouteRatiosExplicitAffineTransfer : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    GRH → ∀ (η C₀ C₁ B ω ε : ℝ), 0 < η → η ≤ 1/16 → 0 < C₀ → 0 < C₁ →
      0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let A := C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
      let U := C₁*(q : ℝ)^11*(4+400*L)^10
      ∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ 91*L → |t.im| ≤ 91*L →
        (∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
          a+b ≠ 1 → ‖E q a b s t‖ ≤ A) →
        (∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
          |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b s t‖ ≤ U) →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1/8 → ∀ a b : ℂ,
          |a.re-1/2| ≤ δ → |b.re-1/2| ≤ δ → δ ≤ |a.re+b.re-1| →
          |a.im| ≤ 91*L → |b.im| ≤ 91*L →
          ‖E q a b s t‖ ≤ A^(1-8*δ)*U^(8*δ)*
            (max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L))) := by
  dsimp only
  intro hGRH η C₀ C₁ B ω ε hη _hη' hC₀ hC₁ _hB _hω _hω' _hε q _inst hq
    s t hs ht _hsi _hti hLeft hCoarse δ hδ hδ' a b ha hb hab hai hbi
  simp only [MulChar.star_eq_inv,AffineTransferCore.inv_identity] at hLeft hCoarse ⊢
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hL : 0<Real.log (2*(q:ℝ)) := Real.log_pos (by linarith)
  have hA : 0<C₀*(q:ℝ)^(1-ω+ε)*(1+100*Real.log (2*(q:ℝ)))^B := by positivity
  have hU : 0<C₁*(q:ℝ)^11*(4+400*Real.log (2*(q:ℝ)))^10 := by positivity
  exact AffineTransferCore.bound q (by omega) hGRH _ _ _ hL hA hU s t
    (by rw [hs]; linarith) (by rw [ht]; linarith)
    hLeft hCoarse δ hδ hδ' a b ha hb hab hai hbi
