import Mathlib

/- Parts of the reciprocal, Euler-strip, and numerator proofs below are adapted from
GouRatiosPointwiseContinuation by kronos-00, accepted in commit a606aaa77
(ReciprocalKernel, EulerStrip, MainAnalytic), under the repository Apache-2.0 license.
The adaptations use only Mathlib and the GRH hypothesis explicitly in the frozen goal. -/

open Complex Filter Finset Set
open scoped Topology Classical

namespace BPairedEulerStrip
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
end BPairedEulerStrip

namespace BPairedOdd
noncomputable section
def GRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def invZeta (s : ℂ) : ℂ := if s=1 then 0 else (riemannZeta s)⁻¹
@[simp] theorem invZeta_one : invZeta 1 = 0 := by simp [invZeta]

theorem invZeta_hasDerivAt_one : HasDerivAt invZeta 1 1 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := riemannZeta_residue_one.inv₀ (by norm_num : (1:ℂ)≠0)
  simp only [inv_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z ≠ (1:ℂ) := hz
  simp only [slope_def_field, sub_zero, invZeta, ite_eq_right hz1,
    mul_inv_rev, div_eq_mul_inv, ite_true, sub_zero]

def finiteEuler (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-s))

def invZetaQ (q : ℕ) (s : ℂ) : ℂ :=
  if s=1 then 0 else (riemannZeta s * finiteEuler q s)⁻¹

private theorem invZetaQ_forms (q : ℕ) :
    invZetaQ q = fun s => invZeta s / finiteEuler q s := by
  funext s
  by_cases hs : s = 1 <;> simp [invZetaQ, invZeta, hs, div_eq_mul_inv, mul_comm]

theorem finiteEuler_diff (q : ℕ) : Differentiable ℂ (finiteEuler q) := by
  intro s
  unfold finiteEuler
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const (1:ℂ)).sub (differentiableAt_id.neg.const_cpow (.inl hp0))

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
theorem invZetaQ_analytic (hGRH:GRH) (q:ℕ) :
    AnalyticOnNhd ℂ (invZetaQ q) {s:ℂ|1/2<s.re} := by
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ invZeta {s : ℂ | 1 / 2 < s.re} := by
    intro z hz
    change 1 / 2 < z.re at hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases h₁ : z = 1
    · simpa [h₁] using invZeta_hasDerivAt_one.differentiableAt
    · have hZ : riemannZeta z ≠ 0 := by
        by_cases h : 1 ≤ z.re
        · exact riemannZeta_ne_zero_of_one_le_re h
        · intro he
          have hl : (1 : DirichletCharacter ℂ 1).LFunction z = 0 := by simpa using he
          have hz' := hGRH 1 (1 : DirichletCharacter ℂ 1) z (by linarith) (lt_of_not_ge h) hl
          linarith
      apply ((differentiableAt_riemannZeta h₁).inv hZ).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds h₁] with z' hz'
      simp [invZeta, hz']
  rw [invZetaQ_forms]
  intro s hs
  exact ((hd.analyticOnNhd hopen) s hs).div ((finiteEuler_diff q).analyticAt s)
    (finiteEuler_ne (by change 1/2<s.re at hs; linarith))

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
  Z q (c+d)*invZetaQ q (a+d)*invZetaQ q (b+c)*BPairedEulerStrip.A q a b c d

set_option maxHeartbeats 1000000 in
theorem B_curve_diff (hGRH:GRH) (q:ℕ) {U:Set ℂ} (hU:IsOpen U)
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
    (BPairedEulerStrip.A_diff q hU ha hb hx hy hw)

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
theorem numerator_curve_diff (hGRH:GRH) (q:ℕ) [NeZero q]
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


end
end BPairedOdd

namespace BPairedOdd

open Complex Filter Finset Metric Set
open scoped Classical Topology
noncomputable section

private def ArgA (c z : ℂ) := c + z / 2

private def ArgB (c z : ℂ) := 1 - c + z / 2

private def Ratio (q : ℕ) [NeZero q] (a b s t : ℂ) :=
  ∑ χ ∈ P q, χ.LFunction a * (star χ).LFunction b /
    (χ.LFunction s * (star χ).LFunction t)

private def Num (q : ℕ) [NeZero q] (c s t z : ℂ) :=
  numerator q (ArgA c z) (ArgB c z) s t

private def Error (q : ℕ) [NeZero q] (c s t z : ℂ) :=
  Ratio q (ArgA c z) (ArgB c z) s t -
    if z = 0 then deriv (Num q c s t) 0 else Num q c s t z / z

private theorem frac_as_dslope (f : ℂ → ℂ) (h0 : f 0 = 0) (z : ℂ) :
    (if z = 0 then deriv f 0 else f z / z) = dslope f 0 z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero]

private theorem argA_diff (c : ℂ) : Differentiable ℂ (ArgA c) :=
  (differentiable_const c).add (differentiable_id.div_const 2)

private theorem argB_diff (c : ℂ) : Differentiable ℂ (ArgB c) :=
  (differentiable_const (1 - c)).add (differentiable_id.div_const 2)

private theorem error_differentiable (q : ℕ) [NeZero q] (hgrh : GRH)
    (c s t : ℂ) (r : ℝ) (hc₀ : 3 / 8 ≤ c.re) (hc₁ : c.re ≤ 5 / 8)
    (hs : 1 / 2 < s.re) (ht : 1 / 2 < t.re) (hr : r ≤ 1 / 8) :
    DifferentiableOn ℂ (Error q c s t) (Metric.ball 0 r) := by
  have hre (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) : |z.re| < 1 / 8 :=
    (Complex.abs_re_le_norm z).trans_lt ((show ‖z‖ < r by simpa [Metric.mem_ball, dist_eq_norm] using hz).trans_le hr)
  have hab (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      (5 / 16 ≤ (ArgA c z).re ∧ (ArgA c z).re ≤ 11 / 16) ∧
      (5 / 16 ≤ (ArgB c z).re ∧ (ArgB c z).re ≤ 11 / 16) := by
    have hz' := abs_lt.mp (hre z hz)
    simp only [ArgA, ArgB, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    exact ⟨⟨by linarith [hz'.1], by linarith [hz'.2]⟩,
      ⟨by linarith [hz'.1], by linarith [hz'.2]⟩⟩
  have hNd : DifferentiableOn ℂ (Num q c s t) (Metric.ball 0 r) := by
    unfold Num
    apply numerator_curve_diff hgrh q Metric.isOpen_ball (argA_diff c).differentiableOn
      (argB_diff c).differentiableOn
    · intro z hz
      have h := (hab z hz).1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro z hz
      have h := (hab z hz).2
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro z hz
      simp only [Complex.add_re]
      linarith [(hab z hz).1.1]
    · intro z hz
      simp only [Complex.add_re]
      linarith [(hab z hz).2.1]
    · intro z hz
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
      linarith [(hab z hz).2.2]
    · intro z hz
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
      linarith [(hab z hz).1.2]
    · simp only [Complex.add_re]
      linarith
  have hN₀ : Num q c s t 0 = 0 := by
    simpa [Num, ArgA, ArgB] using
      (numerator_reflect q c s t (by linarith) (by linarith))
  have hR : DifferentiableOn ℂ (fun z => Ratio q (ArgA c z) (ArgB c z) s t) (Metric.ball 0 r) := by
    intro z hz
    unfold Ratio
    apply DifferentiableWithinAt.fun_sum
    intro χ _
    have ha : ArgA c z ≠ 1 := by
      intro e
      have hr' := congrArg Complex.re e
      simp only [Complex.one_re] at hr'
      linarith [(hab z hz).1.2]
    have hb : ArgB c z ≠ 1 := by
      intro e
      have hr' := congrArg Complex.re e
      simp only [Complex.one_re] at hr'
      linarith [(hab z hz).2.2]
    have hA := (DirichletCharacter.differentiableAt_LFunction χ (ArgA c z) (.inl ha)).comp_differentiableWithinAt (s := Metric.ball 0 r) z ((argA_diff c z).differentiableWithinAt)
    have hB := (DirichletCharacter.differentiableAt_LFunction (star χ) (ArgB c z) (.inl hb)).comp_differentiableWithinAt (s := Metric.ball 0 r) z ((argB_diff c z).differentiableWithinAt)
    exact (hA.mul hB).div_const _
  unfold Error
  simp_rw [frac_as_dslope (Num q c s t) hN₀]
  exact hR.sub (((hNd.analyticOnNhd Metric.isOpen_ball).dslope 0).differentiableOn)

private theorem paired_bound (E : ℂ → ℂ) {r C : ℝ} (hr : 0 < r)
    (hE : DifferentiableOn ℂ E (Metric.ball 0 r))
    (hbound : ∀ z : ℂ, ‖z‖ < r → ‖E z‖ ≤ C) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 r) ∧
      G 0 = -2*deriv E 0 ∧
      ∀ z : ℂ, ‖z‖ < r → G (-z) = G z ∧
        E (-z)-E z = z*G z ∧ ‖G z‖ ≤ 2*C/r := by
  let F : ℂ → ℂ := fun z => E (-z) - E z
  have hF₀ : F 0 = 0 := by simp [F]
  have hF : DifferentiableOn ℂ F (Metric.ball 0 r) := by
    refine (hE.comp differentiableOn_id.neg ?_).sub hE
    intro z hz
    have hz' : ‖z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    simpa [Metric.mem_ball, dist_eq_norm] using hz'
  let G := dslope F 0
  have hG : DifferentiableOn ℂ G (Metric.ball 0 r) :=
    ((hF.analyticOnNhd Metric.isOpen_ball).dslope 0).differentiableOn
  have hEa := (hE.differentiableAt (Metric.ball_mem_nhds (0 : ℂ) hr)).hasDerivAt
  have hEa' : HasDerivAt E (deriv E 0) (-(0 : ℂ)) := by simpa only [neg_zero] using hEa
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
  have hFs : HasDerivAt F (-2 * deriv E 0) 0 := by
    have h := (hEa'.comp 0 hneg).sub hEa
    change HasDerivAt F (deriv E 0 * -1 - deriv E 0) 0 at h
    exact h.congr_deriv (by ring)
  have hmap : MapsTo F (Metric.ball 0 r) (Metric.closedBall (F 0) (2*C)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, hF₀, sub_zero]
    have hz' : ‖z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h₁ := hbound z hz'
    have h₂ := hbound (-z) (by simpa only [norm_neg] using hz')
    exact (norm_sub_le (E (-z)) (E z)).trans (by linarith)
  refine ⟨G, hG, ?_, ?_⟩
  · rw [show G 0 = deriv F 0 from dslope_same F 0, hFs.deriv]
  · intro z hz
    have hGq (z : ℂ) (hz : z ≠ 0) : G z = F z / z := by
      change dslope F 0 z = _
      rw [dslope_of_ne _ hz, slope_def_field, hF₀, sub_zero, sub_zero]
    refine ⟨?_, ?_, Complex.norm_dslope_le_div_of_mapsTo_ball hF hmap (by simpa [Metric.mem_ball, dist_eq_norm] using hz)⟩
    · by_cases hz₀ : z = 0
      · simp only [hz₀, neg_zero]
      · rw [hGq z hz₀, hGq (-z) (neg_ne_zero.mpr hz₀)]
        have hf : F (-z) = -F z := by simp only [F, neg_neg]; ring
        rw [hf, neg_div_neg_eq]
    · change F z = z * G z
      by_cases hz₀ : z = 0
      · simp [hz₀, hF₀]
      · rw [hGq z hz₀]
        field_simp

end
end BPairedOdd

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosPairedOddQuotient : (by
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
    let zetaReg : ℂ → ℂ := fun z =>
      ((z-1)*(completedRiemannZeta₀ z-1/z)+1)*(Complex.Gammaℝ z)⁻¹
    let regularZ := fun (q : ℕ) (z : ℂ) =>
      zetaReg z * ∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-z))
    let numerator := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ)*regularZ q (a+b)*Bq q a b s t -
        Hq q a b * regularZ q (2-a-b) * Bq q (1-b) (1-a) s t
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → GRH → ∀ (c s t : ℂ) (r C : ℝ),
      3/8 ≤ c.re → c.re ≤ 5/8 → 1/2 < s.re → 1/2 < t.re →
      0 < r → r ≤ 1/8 → 0 ≤ C →
      let E : ℂ → ℂ := fun z =>
        let a := c+z/2
        let b := 1-c+z/2
        R q a b s t - if z=0 then
          deriv (fun w : ℂ => numerator q (c+w/2) (1-c+w/2) s t) 0
        else numerator q a b s t / z
      (∀ z : ℂ, ‖z‖ < r → ‖E z‖ ≤ C) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 r) ∧
        G 0 = -2*deriv E 0 ∧
        ∀ z : ℂ, ‖z‖ < r → G (-z) = G z ∧
          E (-z)-E z = z*G z ∧ ‖G z‖ ≤ 2*C/r) := by
  classical
  dsimp only
  intro q i _hq hGRH c s t r C hc₀ hc₁ hs ht hr hr₁ _hC hbound
  exact BPairedOdd.paired_bound (BPairedOdd.Error q c s t) hr
    (BPairedOdd.error_differentiable q hGRH c s t r hc₀ hc₁ hs ht hr₁) hbound
