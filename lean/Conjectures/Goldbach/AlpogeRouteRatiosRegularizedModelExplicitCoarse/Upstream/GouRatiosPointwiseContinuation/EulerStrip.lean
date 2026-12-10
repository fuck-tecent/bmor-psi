import Mathlib

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/GouRatiosPointwiseContinuation/EulerStrip.lean, git blob f865b28d04893e7d41bdfd96c24e7301d1e223ee.
Original declarations: factor_error_bound, quarter_power_bound, norm_nat_cpow_le, factor, A, small_pow_ne_one, factor_diff, factor_bound, A_diff, boundConstant, A_norm_bound. -/

namespace RegularizedModelCoarseSource.GouEulerStrip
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
 · simp only [factor, hp, ite_true]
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
 · simp only [factor, hp, ite_true]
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



def boundConstant : ℝ := Real.exp (∑' p : ℕ, 64*(p:ℝ)^(-3/2:ℝ))

set_option maxHeartbeats 800000 in
theorem A_norm_bound (q : ℕ) (a b c d : ℂ)
    (hx : 3/4≤(a+d).re) (hy : 3/4≤(b+c).re) (hw : 3/4≤(c+d).re) :
    ‖A q a b c d‖ ≤ boundConstant := by
  let B : ℕ→ℝ := fun p=>64*(p:ℝ)^(-3/2:ℝ)
  have hs : Summable B := (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ)< -1)).mul_left 64
  have hb : ∀ p, 0≤B p := fun p=>by dsimp [B]; positivity
  have hn : Summable (fun p=>‖factor q p a b c d-1‖) :=
    hs.of_nonneg_of_le (fun p=>norm_nonneg _) (fun p=>factor_bound q p a b c d hx hy hw)
  have hm : Multipliable (fun p=>factor q p a b c d) := by
    simpa using multipliable_one_add_of_summable hn
  apply le_of_tendsto hm.hasProd.norm
  filter_upwards [] with S
  calc
    (∏ p ∈ S, ‖factor q p a b c d‖) ≤ ∏ p ∈ S, Real.exp (B p) := by
      apply Finset.prod_le_prod₀ (fun p _=>norm_nonneg _)
      intro p _
      have hbnd : ‖factor q p a b c d-1‖ ≤ B p := factor_bound q p a b c d hx hy hw
      have hnorm := norm_add_le (factor q p a b c d-1) (1:ℂ)
      simp only [sub_add_cancel, norm_one] at hnorm
      have he := Real.add_one_le_exp (B p)
      linarith
    _ = Real.exp (∑ p ∈ S, B p) := (Real.exp_sum S B).symm
    _ ≤ boundConstant := Real.exp_le_exp.mpr (hs.sum_le_tsum S (fun p _=>hb p))

end
end RegularizedModelCoarseSource.GouEulerStrip
