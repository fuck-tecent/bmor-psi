import Mathlib

-- Central nonvanishing certificate from sub_b807d7975b7fd45ac3dee00528413b1b.


open Complex Set Filter Topology HurwitzZeta
namespace OddCenter

noncomputable def pair (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ((↑((n:ℝ)+a):ℂ)^(-s) - (↑((n:ℝ)+(1-a)):ℂ)^(-s))/2

theorem pair_bound {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/2)
    (n : ℕ) {s : ℂ} (hs : s ∈ Metric.ball (1:ℂ) (3/4)) :
    ‖pair a (n+1) s‖ ≤ 2 * ((n:ℝ)+1)^(-(5/4):ℝ) := by
  have hs1 : ‖s-1‖ < 3/4 := mem_ball_iff_norm.mp hs
  have hr : 1/4 < s.re := by
    have := (abs_le.mp (abs_re_le_norm (s-1))).1
    simp only [sub_re, one_re] at this
    linarith
  have hnorm : ‖s‖ ≤ 2 := by
    have := norm_add_le (s-1) 1
    simp only [sub_add_cancel, norm_one] at this
    linarith
  have hsn : -s ≠ 0 := by
    intro h
    have := neg_eq_zero.mp h
    simp [this] at hr
    norm_num at hr
  let L := (n:ℝ)+1+a
  let R := (n:ℝ)+1+(1-a)
  have hl : 0 < L := by dsimp [L]; positivity
  have hab : L ≤ R := by dsimp [L,R]; linarith
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ ↦ (x:ℂ)^(-s)) (a := L) (b := R)
    (f' := fun x : ℝ ↦ -s * (x:ℂ)^(-s-1))
    (C := 2 * ((n:ℝ)+1)^(-(5/4):ℝ))
    (fun x hx ↦ (hasDerivAt_ofReal_cpow_const (hl.trans_le hx.1).ne' hsn).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx1 : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnx : (n:ℝ)+1 ≤ x := by have := hx.1; dsimp [L] at this; linarith
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (hl.trans_le hx.1)]
      simp only [sub_re, neg_re, one_re]
      apply mul_le_mul hnorm _ (Real.rpow_nonneg (by linarith) _) (by norm_num)
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hnx (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
    R ⟨hab,le_rfl⟩
  have hlen : R-L ≤ 1 := by dsimp [L,R]; linarith
  have hC : 0 ≤ 2*((n:ℝ)+1)^(-(5/4):ℝ) := by positivity
  have HH := H.trans (mul_le_of_le_one_right hC hlen)
  rw [norm_sub_rev] at HH
  simpa only [pair, Nat.cast_add, Nat.cast_one, norm_div, Complex.norm_ofNat] using
    (show ‖(L:ℂ)^(-s) - (R:ℂ)^(-s)‖ / 2 ≤ _ by linarith)

theorem pair_entire {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/2) (n : ℕ) :
    Differentiable ℂ (pair a n) := by
  have A : (↑((n:ℝ)+a):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have B : (↑((n:ℝ)+(1-a)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  unfold pair
  exact ((differentiable_id.neg.const_cpow (.inl A)).sub
    (differentiable_id.neg.const_cpow (.inl B))).div_const 2

theorem pair_HasSum {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/2) {s : ℂ}
    (hs : s ∈ Metric.ball (1:ℂ) (3/4)) :
    HasSum (fun n ↦ pair a n s) (hurwitzZetaOdd a s) := by
  let U := Metric.ball (1:ℂ) (3/4)
  let F := fun z : ℂ ↦ pair a 0 z + ∑' n : ℕ, pair a (n+1) z
  have hu : Summable (fun n : ℕ ↦ 2 * ((n:ℝ)+1)^(-(5/4):ℝ)) := by
    have h : Summable (fun n : ℕ ↦ (n:ℝ)^(-(5/4):ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
    simpa using ((summable_nat_add_iff 1).mpr h).mul_left 2
  have hsm (z : ℂ) (hz : z ∈ U) : Summable (fun n ↦ pair a n z) :=
    (summable_nat_add_iff 1).mp (hu.of_norm_bounded (fun n ↦ pair_bound ha hb n hz))
  have hFeq (z : ℂ) (hz : z ∈ U) : F z = ∑' n, pair a n z := by
    exact ((hsm z hz).tsum_eq_zero_add).symm
  have hd : DifferentiableOn ℂ F U := by
    apply (pair_entire ha hb 0).differentiableOn.add
    exact Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ (pair_entire ha hb (n+1)).differentiableOn) Metric.isOpen_ball
      (fun n _ hz ↦ pair_bound ha hb n hz)
  have hmem : (3/2 : ℂ) ∈ U := by
    change dist (3/2 : ℂ) 1 < 3/4
    rw [dist_eq_norm]
    norm_num [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have near : F =ᶠ[𝓝 (3/2:ℂ)] hurwitzZetaOdd a := by
    have hg : (1:ℝ) < (3/2:ℂ).re := by norm_num
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem,
      (isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds hg] with z hz hz'
    rw [hFeq z hz]
    have H := hasSum_nat_hurwitzZetaOdd_of_mem_Icc (a:=a) ⟨ha.le, by linarith⟩ hz'
    convert H.tsum_eq using 1
    congr 1
    funext n
    simp [pair, Complex.cpow_neg, one_div, sub_eq_add_neg, add_assoc]
  have eqn := (hd.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_hurwitzZetaOdd a).differentiableOn.analyticOnNhd Metric.isOpen_ball)
    (convex_ball (1:ℂ) (3/4)).isPreconnected hmem near hs
  rw [←eqn, hFeq s hs]
  exact (hsm s hs).hasSum

end OddCenter



open scoped BigOperators
open Complex HurwitzZeta

namespace OddCenter

noncomputable def weight (d : ℕ) [NeZero d] (j : ZMod d) : ℂ :=
  (d : ℂ) ^ (-(1/2 : ℂ)) * hurwitzZetaOdd (ZMod.toAddCircle j) (1/2)

theorem central_eq {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.Odd) : χ.LFunction (1/2) = ∑ j, χ j * weight d j := by
  unfold DirichletCharacter.LFunction
  rw [ZMod.LFunction_def_odd hχ.to_fun, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by unfold weight; ring

theorem of_approx {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.Odd) (v : ZMod d → ℂ) (err : ZMod d → ℝ)
    (h : ∀ j, ‖weight d j - v j‖ ≤ err j)
    (gap : ∑ j, err j < ‖∑ j, χ j * v j‖) : χ.LFunction (1/2) ≠ 0 := by
  intro hz
  rw [central_eq χ hχ] at hz
  have he : ‖∑ j, χ j * (weight d j - v j)‖ ≤ ∑ j, err j := by
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans (h j)
  simp only [mul_sub, Finset.sum_sub_distrib, hz, zero_sub, norm_neg] at he
  exact gap.not_ge he

theorem frozen_of_intervals
    (table : ∀ d : ℕ, [NeZero d] → ZMod d → ℂ)
    (err : ∀ d : ℕ, [NeZero d] → ZMod d → ℝ)
    (analytic : ∀ (d : ℕ) [NeZero d], d ≤ 64 → ∀ j, ‖weight d j - table d j‖ ≤ err d j)
    (finite : ∀ (d : ℕ) [NeZero d], d ≤ 64 → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ.Odd → ∑ j, err d j < ‖∑ j, χ j * table d j‖) :
    (by classical exact ∀ d : ℕ, d ≤ 64 → ∀ inst : NeZero d, ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 → @DirichletCharacter.LFunction d inst χ (1/2 : ℂ) ≠ 0) := by
  intro d hd inst χ hp ho
  exact of_approx χ ho _ _ (analytic d hd) (finite d hd χ hp ho)

end OddCenter

open Complex HurwitzZeta
namespace OddCenter

theorem ofReal_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (-(1/2 : ℂ)) = ((Real.sqrt x)⁻¹ : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx, Complex.ofReal_cpow hx]
  push_cast
  rfl

theorem scaled_pair {d a : ℕ} (ha : 0 < a) (hab : 2*a ≤ d) (n : ℕ) :
    (2 * (d : ℂ) ^ (-(1/2 : ℂ))) * pair ((a:ℝ)/d) n (1/2) =
      ((((Real.sqrt ((n*d+a : ℕ):ℝ))⁻¹ -
          (Real.sqrt ((n*d+(d-a) : ℕ):ℝ))⁻¹) : ℝ) : ℂ) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have had : a ≤ d := by omega
  have hf : (a:ℝ) / d ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast had)
  have hl : 0 ≤ (n:ℝ)+(a:ℝ)/d := by positivity
  have hr : 0 ≤ (n:ℝ)+(1-(a:ℝ)/d) := add_nonneg n.cast_nonneg (sub_nonneg.mpr hf)
  have L : (d:ℝ)*((n:ℝ)+(a:ℝ)/d) = ((n*d+a:ℕ):ℝ) := by
    push_cast
    field_simp
  have R : (d:ℝ)*((n:ℝ)+(1-(a:ℝ)/d)) = ((n*d+(d-a):ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub had]
    field_simp
  rw [← L, ← R, Real.sqrt_mul hd.le, Real.sqrt_mul hd.le, pair,
    ofReal_inv_sqrt hl, ofReal_inv_sqrt hr]
  rw [show (d:ℂ) = ((d:ℝ):ℂ) by simp, ofReal_inv_sqrt hd.le]
  push_cast
  simp only [mul_inv_rev]
  ring

theorem delta_HasSum {d a : ℕ} [NeZero d] (ha : 0 < a) (hab : 2*a ≤ d) :
    HasSum (fun n : ℕ ↦ ((((Real.sqrt ((n*d+a : ℕ):ℝ))⁻¹ -
          (Real.sqrt ((n*d+(d-a) : ℕ):ℝ))⁻¹) : ℝ) : ℂ))
      (2 * weight d (a : ZMod d)) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hhalf : (a:ℝ)/d ≤ 1/2 := (div_le_iff₀ hd).mpr (by
    have h : 2*(a:ℝ) ≤ d := by exact_mod_cast hab
    linarith)
  have hmem : (1/2 : ℂ) ∈ Metric.ball (1:ℂ) (3/4) := by
    rw [mem_ball_iff_norm]
    norm_num [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have H := (pair_HasSum (a:=(a:ℝ)/d) (by positivity) hhalf hmem).mul_left
    (2 * (d:ℂ) ^ (-(1/2 : ℂ)))
  simpa only [weight, ZMod.toAddCircle_natCast, ← mul_assoc, scaled_pair ha hab] using H

end OddCenter


open Filter Topology
namespace OddCenter

noncomputable def invSqrt (x : ℝ) : ℝ := (Real.sqrt x)⁻¹
private noncomputable def slope (x y : ℝ) : ℝ :=
  (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))⁻¹

private theorem invSqrt_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    invSqrt x - invSqrt y = (y-x) * slope x y := by
  have hsx := Real.sqrt_pos.mpr hx
  have hsy := Real.sqrt_pos.mpr hy
  have ha : 0 < Real.sqrt x + Real.sqrt y := add_pos hsx hsy
  unfold invSqrt slope
  field_simp [hsx.ne', hsy.ne', ha.ne']
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

private theorem slope_antitone {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxu : x ≤ u) (hyv : y ≤ v) : slope u v ≤ slope x y := by
  unfold slope
  apply inv_anti₀ (by positivity)
  have hu := Real.sqrt_le_sqrt hxu
  have hv := Real.sqrt_le_sqrt hyv
  gcongr

theorem invSqrt_step_bounds {u d h : ℝ} (hu : 0 < u) (hd : 0 < d) (hh : 0 ≤ h) :
    (h/d) * (invSqrt (u+d+h) - invSqrt (u+d+h+d)) ≤
      invSqrt (u+d) - invSqrt (u+d+h) ∧
    invSqrt (u+d) - invSqrt (u+d+h) ≤ (h/d) * (invSqrt u - invSqrt (u+d)) := by
  have hx : 0 < u+d := by positivity
  have hy : 0 < u+d+h := by positivity
  have hz : 0 < u+d+h+d := by positivity
  rw [invSqrt_sub hy hz, invSqrt_sub hx hy, invSqrt_sub hu hx]
  simp only [add_sub_cancel_left]
  have hl := slope_antitone hx hy (show u+d ≤ u+d+h by linarith)
    (show u+d+h ≤ u+d+h+d by linarith)
  have hr := slope_antitone hu hx (show u ≤ u+d by linarith)
    (show u+d ≤ u+d+h by linarith)
  constructor
  · calc
      _ = h * slope (u+d+h) (u+d+h+d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hh
  · calc
      _ ≤ h * slope u (u+d) := mul_le_mul_of_nonneg_left hr hh
      _ = _ := by field_simp

private theorem telescope {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    HasSum (fun n : ℕ => invSqrt ((n:ℝ)*d+x) - invSqrt (((n+1:ℕ):ℝ)*d+x)) (invSqrt x) := by
  let F := fun n : ℕ => invSqrt ((n:ℝ)*d+x)
  have nonneg (n : ℕ) : 0 ≤ F n - F (n+1) := by
    apply sub_nonneg.mpr
    apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have top : Tendsto (fun n : ℕ => (n:ℝ)*d+x) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right hx.le)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
  have lim : Tendsto F atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp top)
  change HasSum (fun n => F n - F (n+1)) (invSqrt x)
  rw [hasSum_iff_tendsto_nat_of_nonneg nonneg]
  simp_rw [Finset.sum_range_sub']
  simpa only [F, Nat.cast_zero, zero_mul, zero_add, sub_zero] using
    (tendsto_const_nhds (x := F 0)).sub lim

theorem telescope_tail_bounds {x d h : ℝ} (hx : 0 < x) (hd : 0 < d) (hh : 0 ≤ h) :
    let delta := fun n : ℕ => invSqrt ((n:ℝ)*d+x+d) - invSqrt ((n:ℝ)*d+x+d+h)
    Summable delta ∧ h/d * invSqrt (x+d+h) ≤ ∑' n, delta n ∧
      (∑' n, delta n) ≤ h/d * invSqrt x := by
  let delta := fun n : ℕ => invSqrt ((n:ℝ)*d+x+d) - invSqrt ((n:ℝ)*d+x+d+h)
  let L := fun n : ℕ => h/d * (invSqrt ((n:ℝ)*d+(x+d+h)) - invSqrt (((n+1:ℕ):ℝ)*d+(x+d+h)))
  let U := fun n : ℕ => h/d * (invSqrt ((n:ℝ)*d+x) - invSqrt (((n+1:ℕ):ℝ)*d+x))
  have ls : HasSum L (h/d * invSqrt (x+d+h)) := (telescope (by positivity) hd).mul_left _
  have us : HasSum U (h/d * invSqrt x) := (telescope hx hd).mul_left _
  have en (n : ℕ) : L n ≤ delta n ∧ delta n ≤ U n := by
    have hw := invSqrt_step_bounds (u := (n:ℝ)*d+x) (by positivity) hd hh
    dsimp [L,U,delta]
    push_cast
    convert hw using 1 <;> ring_nf
  have dp (n : ℕ) : 0 ≤ delta n := by
    apply sub_nonneg.mpr
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  have sd : Summable delta := .of_nonneg_of_le dp (fun n => (en n).2) us.summable
  exact ⟨sd, ls.tsum_eq ▸ ls.summable.tsum_le_tsum (fun n => (en n).1) sd,
    us.tsum_eq ▸ sd.tsum_le_tsum (fun n => (en n).2) us.summable⟩


theorem residue_tail_bounds {d a b K : ℕ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (hK : 0 < K) :
    let delta := fun n : ℕ => (Real.sqrt ((((n+K)*d+a : ℕ) : ℝ)))⁻¹ -
      (Real.sqrt ((((n+K)*d+b : ℕ) : ℝ)))⁻¹
    Summable delta ∧
      (((b-a : ℕ) : ℝ) / d) * (Real.sqrt ((K*d+b : ℕ) : ℝ))⁻¹ ≤ ∑' n, delta n ∧
      (∑' n, delta n) ≤ (((b-a : ℕ) : ℝ) / d) * (Real.sqrt (((K-1)*d+a : ℕ) : ℝ))⁻¹ := by
  cases K with
  | zero => omega
  | succ k =>
    have H := telescope_tail_bounds (x := (k:ℝ)*d+a) (d := (d:ℝ)) (h := (b:ℝ)-a)
      (by positivity) (by exact_mod_cast hd) (sub_nonneg.mpr (by exact_mod_cast hab))
    dsimp only [invSqrt] at H ⊢
    simp only [Nat.succ_sub_one] 
    push_cast [Nat.cast_sub hab]
    ring_nf at H ⊢
    simpa only [add_assoc, add_left_comm, add_comm, mul_comm] using H

end OddCenter



namespace OddCenter.Dyadic

def loInv (S n : ℕ) : ℕ := Nat.sqrt (S * S / n)

def hiInv (S n : ℕ) : ℕ :=
  if loInv S n * loInv S n * n = S * S then loInv S n else loInv S n + 1

theorem inv_bounds (S n : ℕ) (hn : 0 < n) :
    (loInv S n : ℝ) ≤ (S : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ∧
    (S : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ≤ (hiInv S n : ℝ) := by
  have hlo : loInv S n * loInv S n * n ≤ S*S :=
    (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le _)
  have hhi : S*S < (loInv S n+1)*(loInv S n+1)*n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_sqrt _)
  have hupper : S*S ≤ hiInv S n * hiInv S n * n := by
    unfold hiInv
    split <;> rename_i h
    · exact h.ge
    · exact hhi.le
  have hsq := Real.sq_sqrt (n.cast_nonneg : 0 ≤ (n:ℝ))
  have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have lo' : (loInv S n:ℝ) * loInv S n * n ≤ (S:ℝ)*S := by exact_mod_cast hlo
  have hi' : (S:ℝ)*S ≤ (hiInv S n:ℝ) * hiInv S n * n := by exact_mod_cast hupper
  rw [← hsq] at lo' hi'
  rw [← div_eq_mul_inv]
  constructor
  · apply (le_div_iff₀ hr).mpr
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [lo']
  · apply (div_le_iff₀ hr).mpr
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hi']

def lower (S d a b K : ℕ) : ℤ :=
  (∑ k ∈ Finset.range K, ((loInv S (d*k+a) : ℤ) - hiInv S (d*k+b))) +
  (((b-a)*loInv S (d*K+b) / d : ℕ) : ℤ)

def upper (S d a b K : ℕ) : ℤ :=
  (∑ k ∈ Finset.range K, ((hiInv S (d*k+a) : ℤ) - loInv S (d*k+b))) +
  ((((b-a)*hiInv S (d*(K-1)+a)+d-1) / d : ℕ) : ℤ)

noncomputable def partialWeight (d a b K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, ((Real.sqrt ((d*k+a : ℕ):ℝ))⁻¹ -
    (Real.sqrt ((d*k+b : ℕ):ℝ))⁻¹)

theorem weight_bounds (S d a b K : ℕ) (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (w : ℝ)
    (hlo : ((b-a : ℕ):ℝ) / d * (Real.sqrt ((d*K+b : ℕ):ℝ))⁻¹ ≤ w - partialWeight d a b K)
    (hhi : w - partialWeight d a b K ≤ ((b-a : ℕ):ℝ) / d *
      (Real.sqrt ((d*(K-1)+a : ℕ):ℝ))⁻¹) :
    (lower S d a b K : ℝ) ≤ (S : ℝ)*w ∧ (S : ℝ)*w ≤ (upper S d a b K : ℝ) := by
  have hb : 0 < b := ha.trans_le hab
  have hp1 : (∑ k ∈ Finset.range K,
      ((loInv S (d*k+a):ℝ) - hiInv S (d*k+b))) ≤ (S:ℝ) * partialWeight d a b K := by
    rw [partialWeight, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_sub]
    exact sub_le_sub (inv_bounds S _ (by omega)).1 (inv_bounds S _ (by omega)).2
  have hp2 : (S:ℝ) * partialWeight d a b K ≤ (∑ k ∈ Finset.range K,
      ((hiInv S (d*k+a):ℝ) - loInv S (d*k+b))) := by
    rw [partialWeight, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_sub]
    exact sub_le_sub (inv_bounds S _ (by omega)).2 (inv_bounds S _ (by omega)).1
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hcoef : (0:ℝ) ≤ ((b-a:ℕ):ℝ)/d := by positivity
  have hfloor (x : ℕ) : ((x / d : ℕ):ℝ) ≤ (x:ℝ)/d :=
    (le_div_iff₀ hdr).mpr (by exact_mod_cast Nat.div_mul_le_self x d)
  have hceil (x : ℕ) : (x:ℝ)/d ≤ (((x+d-1)/d : ℕ):ℝ) := by
    apply (div_le_iff₀ hdr).mpr
    have he := Nat.mod_add_div (x+d-1) d
    have he' := Nat.mod_lt (x+d-1) hd
    have hu : x ≤ ((x+d-1)/d)*d := by rw [Nat.mul_comm]; omega
    exact_mod_cast hu
  have l : ((((b-a)*loInv S (d*K+b)/d : ℕ)):ℝ) ≤
      ((b-a:ℕ):ℝ)/d * ((S:ℝ)*(Real.sqrt ((d*K+b:ℕ):ℝ))⁻¹) := (hfloor ((b-a)*loInv S (d*K+b))).trans (by
    rw [Nat.cast_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (inv_bounds S _ (by omega)).1 hcoef)
  have u := (show ((b-a:ℕ):ℝ)/d * ((S:ℝ)*(Real.sqrt ((d*(K-1)+a:ℕ):ℝ))⁻¹) ≤
      (((b-a)*hiInv S (d*(K-1)+a) : ℕ):ℝ)/d by
    rw [Nat.cast_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (inv_bounds S _ (by omega)).2 hcoef).trans
      (hceil ((b-a)*hiInv S (d*(K-1)+a)))
  have slo := mul_le_mul_of_nonneg_left hlo S.cast_nonneg
  have shi := mul_le_mul_of_nonneg_left hhi S.cast_nonneg
  constructor
  · unfold lower
    simp only [Int.cast_add, Int.cast_sum, Int.cast_sub, Int.cast_natCast]
    linarith only [hp1, l, slo]
  · unfold upper
    simp only [Int.cast_add, Int.cast_sum, Int.cast_sub, Int.cast_natCast]
    linarith only [hp2, u, shi]

end OddCenter.Dyadic

namespace OddCenter

theorem analytic_weight_interval (S d a K : ℕ) [NeZero d] (ha : 0 < a)
    (ha2 : 2*a ≤ d) (hK : 0 < K) (X err : ℤ)
    (hl : X-err ≤ Dyadic.lower S d a (d-a) K)
    (hu : Dyadic.upper S d a (d-a) K ≤ X+err) :
    ‖(S:ℂ) * (2 * weight d (a:ZMod d)) - (X:ℂ)‖ ≤ (err:ℝ) := by
  let p := fun n : ℕ => (Real.sqrt ((n*d+a : ℕ):ℝ))⁻¹ -
    (Real.sqrt ((n*d+(d-a) : ℕ):ℝ))⁻¹
  have H : HasSum (fun n => (p n : ℂ)) (2 * weight d (a:ZMod d)) :=
    delta_HasSum ha ha2
  have hs : Summable p := Complex.summable_ofReal.mp H.summable
  have hc : ((∑' n, p n : ℝ) : ℂ) = 2 * weight d (a:ZMod d) :=
    (Complex.hasSum_ofReal.mpr hs.hasSum).unique H
  have hab : a ≤ d-a := by omega
  have T := residue_tail_bounds (d:=d) (K:=K) (NeZero.pos d) ha hab hK
  have partialEq : Dyadic.partialWeight d a (d-a) K = ∑ n ∈ Finset.range K, p n := by
    simp only [Dyadic.partialWeight, p, Nat.mul_comm]
  have tailEq : (∑' n, p n) - Dyadic.partialWeight d a (d-a) K = ∑' n, p (n+K) := by
    rw [partialEq, ← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have raw := Dyadic.weight_bounds S d a (d-a) K (NeZero.pos d) ha hab (∑' n, p n)
    (by rw [tailEq, Nat.mul_comm d K]; exact T.2.1)
    (by rw [tailEq, Nat.mul_comm d (K-1)]; exact T.2.2)
  have hlow : (X:ℝ) - err ≤ (Dyadic.lower S d a (d-a) K : ℝ) := by exact_mod_cast hl
  have hhigh : (Dyadic.upper S d a (d-a) K : ℝ) ≤ (X:ℝ) + err := by exact_mod_cast hu
  rw [← hc]
  have hcast : (S:ℂ) * ((∑' n, p n : ℝ):ℂ) - (X:ℂ) =
      ((((S:ℝ) * (∑' n, p n) - (X:ℝ)) : ℝ):ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [raw.1, raw.2]

end OddCenter


namespace OddCenter
theorem weight_neg {d : ℕ} [NeZero d] (j : ZMod d) :
    weight d (-j) = -weight d j := by
  simp only [weight, map_neg, hurwitzZetaOdd_neg, mul_neg]

theorem central_eq_half {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.Odd) :
    χ.LFunction (1/2) = ∑ a ∈ (Finset.Ico 1 d).filter (fun a => 2*a < d),
      χ (a : ZMod d) * (2 * weight d (a : ZMod d)) := by
  classical
  let f (j : ZMod d) := χ j * weight d j
  let pred (j : ZMod d) := 0 < j.val ∧ 2*j.val < d
  let g (j : ZMod d) := if pred j then f j else 0
  have fe (j : ZMod d) : f (-j) = f j := by
    simp only [f, DirichletCharacter.Odd.eval_neg χ j hχ, weight_neg, neg_mul_neg]
  have fixed (j : ZMod d) (he : -j = j) : f j = 0 := by
    have hh := DirichletCharacter.Odd.eval_neg χ j hχ
    rw [he] at hh
    simp [f, CharZero.eq_neg_self_iff.mp hh]
  have split (j : ZMod d) : f j = g j + g (-j) := by
    by_cases hj : j = 0
    · subst j
      simpa [g, pred] using (fixed 0 (neg_zero))
    have : NeZero j := ⟨hj⟩
    have hv := ZMod.val_lt j
    have hp := ZMod.val_pos.mpr hj
    have hn := ZMod.val_neg_of_ne_zero j
    by_cases hlo : 2*j.val < d
    · have hnhi : ¬pred (-j) := by dsimp [pred]; omega
      simp [g, show pred j from ⟨hp, hlo⟩, hnhi]
    by_cases hhi : d < 2*j.val
    · have hlo' : pred (-j) := by dsimp [pred]; omega
      have hnp : ¬pred j := fun h => hlo h.2
      simp only [g, ite_eq_right hnp, ite_eq_left hlo', zero_add, fe]
    have hvv : (-j).val = j.val := by omega
    have he : -j = j := by simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod d)) hvv
    simp [g, pred, he, hlo, fixed j he]
  have half : (∑ j, g j) = ∑ a ∈ (Finset.Ico 1 d).filter (fun a => 2*a < d), f (a : ZMod d) := by
    change (∑ j, if pred j then f j else 0) = _
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' ZMod.val (fun n : ℕ => (n : ZMod d))
    · intro j hj
      have hp := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.1, j.val_lt⟩, hp.2⟩
    · intro a ha
      obtain ⟨hi, ht⟩ := Finset.mem_filter.mp ha
      obtain ⟨hp, hd⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [pred, ZMod.val_natCast_of_lt hd] using And.intro (show 0 < a by omega) ht⟩
    · intro j _
      exact ZMod.natCast_zmod_val j
    · intro a ha
      exact ZMod.val_natCast_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
    · intro j _
      rw [ZMod.natCast_zmod_val]
  rw [central_eq χ hχ]
  change (∑ j, f j) = _
  calc
    _ = ∑ j, (g j + g (-j)) := Finset.sum_congr rfl (fun j _ => split j)
    _ = (∑ j, g j) + ∑ j, g j := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Fintype.sum_equiv (.neg _) _ _ (fun _ => rfl)
    _ = _ := by
      rw [half, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [f]
      ring

end OddCenter



namespace OddCenter

/-- Index of the signed representative used in integer convolution. -/
def prodRep (d a b : ℕ) : ℕ :=
  let c := a * b % d
  if 2 * c < d then c else d - c

def prodSign (d a b : ℕ) : ℤ :=
  if 2 * (a * b % d) < d then 1 else -1

def residual (d : ℕ) (R : Finset ℕ) (X Y : ℕ → ℤ) (S T : ℤ) (r : ℕ) : ℤ :=
  (∑ a ∈ R, ∑ b ∈ R, if prodRep d a b = r then prodSign d a b * X a * Y b else 0) -
    (if r = 1 then S * T else 0)

/-- Unit representatives in the first half of the reduced residue system. -/
def halfUnits (d : ℕ) : Finset ℕ :=
  (Finset.Ico 1 d).filter fun a ↦ 2*a < d ∧ a.Coprime d

theorem one_mem_halfUnits {d : ℕ} (hd : 3 ≤ d) : 1 ∈ halfUnits d := by
  simp [halfUnits]
  omega

theorem prodRep_mem_halfUnits {d a b : ℕ} (hd : 3 ≤ d) (ha : a ∈ halfUnits d)
    (hb : b ∈ halfUnits d) : prodRep d a b ∈ halfUnits d := by
  simp only [halfUnits, Finset.mem_filter, Finset.mem_Ico] at ha hb ⊢
  let c := a * b % d
  have hcd : c.Coprime d := by
    change Nat.gcd ((a*b) % d) d = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ha.2.2.mul_left hb.2.2
  have hc : c < d := Nat.mod_lt _ (by omega)
  have hp : 0 < c := by
    by_contra! h
    have hz : c = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at hcd
    omega
  have hmid : 2*c ≠ d := by
    intro h
    have hdiv : c ∣ d := ⟨2, by omega⟩
    have := hcd.eq_one_of_dvd hdiv
    omega
  change (1 ≤ (if 2*c < d then c else d-c) ∧ (if 2*c < d then c else d-c) < d) ∧
    2*(if 2*c < d then c else d-c) < d ∧ (if 2*c < d then c else d-c).Coprime d
  split_ifs with h
  · exact ⟨⟨by omega, hc⟩, h, hcd⟩
  · exact ⟨⟨by omega, by omega⟩, by omega, (Nat.coprime_self_sub_left hc.le).mpr hcd⟩


noncomputable def evaluate {d : ℕ} (χ : DirichletCharacter ℂ d)
    (R : Finset ℕ) (F : ℕ → ℂ) : ℂ := ∑ a ∈ R, χ (a : ZMod d) * F a

theorem folded_character {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (ho : χ.Odd) (a b : ℕ) :
    χ (a : ZMod d) * χ (b : ZMod d) =
      (prodSign d a b : ℂ) * χ (prodRep d a b : ZMod d) := by
  have hc := (Nat.mod_lt (a*b) (NeZero.pos d)).le
  unfold prodSign prodRep
  dsimp only
  split_ifs with h
  · simp [ZMod.natCast_mod, map_mul]
  · rw [Nat.cast_sub hc, ZMod.natCast_self, zero_sub, ho.eval_neg, ZMod.natCast_mod]
    simp [map_mul]

theorem residual_eval {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ho : χ.Odd)
    (R : Finset ℕ) (h1 : 1 ∈ R)
    (hR : ∀ a ∈ R, ∀ b ∈ R, prodRep d a b ∈ R) (X Y : ℕ → ℤ) (S T : ℤ) :
    evaluate χ R (fun a ↦ (X a : ℂ)) * evaluate χ R (fun a ↦ (Y a : ℂ)) -
      (S*T : ℤ) = evaluate χ R (fun r ↦ (residual d R X Y S T r : ℂ)) := by
  classical
  unfold evaluate residual
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [apply_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (hR a ha b hb)]
    have he := folded_character χ ho a b
    calc
      _ = (χ (a : ZMod d) * χ (b : ZMod d)) * ((X a : ℂ) * (Y b : ℂ)) := by ring
      _ = _ := by rw [he]; ring
  · simp [apply_ite, h1]

theorem norm_evaluate_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (R : Finset ℕ)
    (F : ℕ → ℂ) (err : ℕ → ℝ) (he : ∀ a ∈ R, ‖F a‖ ≤ err a) :
    ‖evaluate χ R F‖ ≤ ∑ a ∈ R, err a := by
  apply norm_sum_le_of_le
  intro a ha
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (he a ha)

theorem norm_evaluate_int {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (R : Finset ℕ)
    (F : ℕ → ℤ) :
    ‖evaluate χ R (fun a ↦ (F a : ℂ))‖ ≤ ((∑ a ∈ R, |F a| : ℤ) : ℝ) := by
  push_cast
  apply norm_evaluate_le
  intro a ha
  simp

/-- The integer residual margin certifies nonzero evaluation of the analytic weights. -/
theorem nonzero_of_integer_inverse {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ho : χ.Odd)
    (R : Finset ℕ) (h1 : 1 ∈ R)
    (hR : ∀ a ∈ R, ∀ b ∈ R, prodRep d a b ∈ R) (S T : ℤ) (X Y err : ℕ → ℤ)
    (w : ℕ → ℂ) (he : ∀ a ∈ R, ‖(S : ℂ) * w a - (X a : ℂ)‖ ≤ (err a : ℝ))
    (hgap : (∑ r ∈ R, |residual d R X Y S T r|) +
      (∑ a ∈ R, err a) * (∑ b ∈ R, |Y b|) < S*T) :
    evaluate χ R w ≠ 0 := by
  intro hz
  have hscaled : evaluate χ R (fun a ↦ (S : ℂ) * w a - (X a : ℂ)) =
      - evaluate χ R (fun a ↦ (X a : ℂ)) := by
    unfold evaluate at *
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hs : (∑ a ∈ R, χ (a : ZMod d) * ((S : ℂ) * w a)) =
        (S : ℂ) * ∑ a ∈ R, χ (a : ZMod d) * w a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs, hz, mul_zero, zero_sub]
  have hx := norm_evaluate_le χ R _ _ he
  rw [hscaled, norm_neg] at hx
  have hy := norm_evaluate_int χ R Y
  have hres := norm_evaluate_int χ R (residual d R X Y S T)
  rw [← residual_eval χ ho R h1 hR X Y S T] at hres
  let z := evaluate χ R (fun a ↦ (X a : ℂ)) * evaluate χ R (fun a ↦ (Y a : ℂ))
  have hprod : ‖z‖ ≤ ((∑ a ∈ R, err a : ℤ) : ℝ) * ((∑ a ∈ R, |Y a| : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact (norm_mul _ _).le.trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have htri := norm_sub_le z (z - ((S*T : ℤ) : ℂ))
  rw [sub_sub_cancel] at htri
  have hn : ((S*T : ℤ) : ℝ) ≤ ‖((S*T : ℤ) : ℂ)‖ := by
    simpa using (le_abs_self (((S*T : ℤ) : ℝ)))
  have hf : (((∑ r ∈ R, |residual d R X Y S T r|) + (∑ a ∈ R, err a) *
      (∑ a ∈ R, |Y a|) : ℤ) : ℝ) < ((S*T : ℤ) : ℝ) := by exact_mod_cast hgap
  rw [Int.cast_add, Int.cast_mul] at hf
  linarith [hn.trans (htri.trans (add_le_add hprod hres))]

theorem nonzero_halfUnits_of_inverse {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (ho : χ.Odd) (S T : ℤ) (X Y err : ℕ → ℤ)
    (w : ℕ → ℂ) (he : ∀ a ∈ halfUnits d, ‖(S : ℂ) * w a - (X a : ℂ)‖ ≤ (err a : ℝ))
    (hgap : (∑ r ∈ halfUnits d, |residual d (halfUnits d) X Y S T r|) +
      (∑ a ∈ halfUnits d, err a) * (∑ b ∈ halfUnits d, |Y b|) < S*T) :
    evaluate χ (halfUnits d) w ≠ 0 :=
  nonzero_of_integer_inverse χ ho _ (one_mem_halfUnits hd)
    (fun _ ha _ hb ↦ prodRep_mem_halfUnits hd ha hb) S T X Y err w he hgap


end OddCenter


namespace OddCenter

theorem central_eq_halfUnits {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (ho : χ.Odd) :
    χ.LFunction (1/2) = evaluate χ (halfUnits d) (fun a ↦ 2 * weight d (a : ZMod d)) := by
  classical
  rw [central_eq_half χ ho]
  unfold evaluate
  symm
  apply Finset.sum_subset
  · intro a ha
    obtain ⟨haI, hsmall, _⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haI, hsmall⟩
  · intro a ha hnu
    obtain ⟨haI, hsmall⟩ := Finset.mem_filter.mp ha
    have hbad : ¬ a.Coprime d :=
      fun hg ↦ hnu (Finset.mem_filter.mpr ⟨haI, hsmall, hg⟩)
    rw [χ.map_nonunit (fun h ↦ hbad ((ZMod.isUnit_iff_coprime a d).mp h)), zero_mul]

theorem three_le_of_odd {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (ho : χ.Odd) : 3 ≤ d := by
  by_contra! small
  have hp := NeZero.pos d
  have hn : (-1 : ZMod d) = 1 := by
    obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
    · exact Subsingleton.elim _ _
    · decide
  change χ (-1 : ZMod d) = -1 at ho
  rw [hn, map_one] at ho
  norm_num at ho

theorem frozen_of_integer_certificate (S T : ℤ) (X err Y : ℕ → ℕ → ℤ)
    (bounds : ∀ (d : ℕ) [NeZero d], 3 ≤ d → d ≤ 64 → ∀ a ∈ halfUnits d,
      ‖(S : ℂ) * (2 * weight d (a : ZMod d)) - (X d a : ℂ)‖ ≤ (err d a : ℝ))
    (margin : ∀ d : ℕ, 3 ≤ d → d ≤ 64 →
      (∑ r ∈ halfUnits d, |residual d (halfUnits d) (X d) (Y d) S T r|) +
        (∑ a ∈ halfUnits d, err d a) * (∑ b ∈ halfUnits d, |Y d b|) < S*T) :
    (by
  classical
  exact
    ∀ d : ℕ, d ≤ 64 → ∀ inst : NeZero d, ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 → @DirichletCharacter.LFunction d inst χ (1/2 : ℂ) ≠ 0) := by
  intro d hd inst χ _ ho
  have h3 := three_le_of_odd χ ho
  rw [central_eq_halfUnits χ ho]
  exact nonzero_halfUnits_of_inverse h3 χ ho S T (X d) (Y d) (err d) _
    (bounds d h3 hd) (margin d h3 hd)

end OddCenter



namespace OddCenter.Table

def reps (d : ℕ) : Finset ℕ :=
  ((Finset.Ico 1 d).filter (fun a => 2*a < d)).filter (fun a => Nat.Coprime a d)

def X (d a : ℕ) : ℤ :=
  match d with
  | 3 => (#[0, 528720726819] : Array ℤ)[a]?.getD 0
  | 4 => (#[0, 734136487203] : Array ℤ)[a]?.getD 0
  | 5 => (#[0, 839752016048, 238555779925] : Array ℤ)[a]?.getD 0
  | 6 => (#[0, 902583131525, 0] : Array ℤ)[a]?.getD 0
  | 7 => (#[0, 943556731143, 460035756058, 142904678084] : Array ℤ)[a]?.getD 0
  | 8 => (#[0, 972033004623, 0, 237896328495] : Array ℤ)[a]?.getD 0
  | 9 => (#[0, 992774253979, 561771100415, 0, 97717641065] : Array ℤ)[a]?.getD 0
  | 10 => (#[0, 1008436408682, 0, 355238296274, 0] : Array ℤ)[a]?.getD 0
  | 11 => (#[0, 1020606724018, 618574269763, 393606081270, 222409728012, 72204753105] : Array ℤ)[a]?.getD 0
  | 12 => (#[0, 1030286560315, 0, 0, 0, 127703599946] : Array ℤ)[a]?.getD 0
  | 13 => (#[0, 1038135823229, 654118007808, 448219321155, 297918894919, 171618322190, 56149907598] : Array ℤ)[a]?.getD 0
  | 14 => (#[0, 1044605316739, 0, 468199264324, 0, 207159393197, 0] : Array ℤ)[a]?.getD 0
  | 15 => (#[0, 1050012431671, 678109432505, 0, 347991117320, 0, 0, 45277514163] : Array ℤ)[a]?.getD 0
  | 16 => (#[0, 1054586443015, 0, 498854831582, 0, 260958268633, 0, 82553798262] : Array ℤ)[a]?.getD 0
  | 17 => (#[0, 1058496681860, 695207044579, 510811902686, 383292541314, 281724693577, 193920457978, 113754300800, 37513089828] : Array ℤ)[a]?.getD 0
  | 18 => (#[0, 1061870644441, 0, 0, 0, 299514379690, 0, 140226250308, 0] : Array ℤ)[a]?.getD 0
  | 19 => (#[0, 1064805970502, 707901042546, 530046615822, 409316543798, 314899269791, 234751744710, 162944009622, 96039765049, 31740331977] : Array ℤ)[a]?.getD 0
  | 20 => (#[0, 1067378568078, 0, 537869793258, 0, 0, 0, 182631302136, 0, 58942616200] : Array ℤ)[a]?.getD 0
  | 21 => (#[0, 1069648247821, 717632305368, 0, 429168469499, 340102660499, 0, 0, 139509528843, 0, 27310504061] : Array ℤ)[a]?.getD 0
  | 22 => (#[0, 1071662708366, 0, 550873661188, 0, 350526384990, 0, 214988128128, 0, 103103736706, 0] : Array ℤ)[a]?.getD 0
  | 23 => (#[0, 1073460405586, 725286937731, 556321687495, 444728294240, 359799574956, 289619127077, 228416817055, 172965615414, 121250924609, 71886962800, 23823440129] : Array ℤ)[a]?.getD 0
  | 24 => (#[0, 1075072651605, 0, 0, 0, 368093704175, 0, 240389948493, 0, 0, 0, 44786598743] : Array ℤ)[a]?.getD 0
  | 25 => (#[0, 1076525172693, 731436923799, 565598405384, 457196127482, 0, 308768821667, 251122280277, 199425286464, 151717978406, 0, 63371278099, 21020264594] : Array ℤ)[a]?.getD 0
  | 26 => (#[0, 1077839280942, 0, 569571866966, 0, 382278971573, 0, 260788931940, 0, 164612207234, 0, 79955035874, 0] : Array ℤ)[a]?.getD 0
  | 27 => (#[0, 1079032766056, 736466360478, 0, 467371284694, 388380427587, 0, 269534089539, 220810163766, 0, 134550813099, 94838580572, 0, 18726852658] : Array ℤ)[a]?.getD 0
  | 28 => (#[0, 1080120581829, 0, 576464054939, 0, 393932613093, 0, 0, 0, 186773037028, 0, 108264764033, 0, 35515798577] : Array ℤ)[a]?.getD 0
  | 29 => (#[0, 1081115379759, 740641793128, 579467275432, 475805010291, 399002656092, 337206377767, 284719453177, 238403269466, 196352392572, 157319115260, 120432090340, 85045392346, 50650751126, 16822217207] : Array ℤ)[a]?.getD 0
  | 30 => (#[0, 1082027928095, 0, 0, 0, 0, 0, 291344460256, 0, 0, 0, 131504537753, 0, 64361707291, 0] : Array ℤ)[a]?.getD 0
  | 31 => (#[0, 1082867443449, 744153404125, 584753439496, 482888719074, 407915494458, 347989386067, 297424295884, 253093783882, 213106620871, 176231966210, 141618837359, 108646305029, 76837292550, 45805448212, 15219947199] : Array ℤ)[a]?.getD 0
  | 32 => (#[0, 1083641855675, 0, 587088660958, 0, 411848388374, 0, 303020249641, 0, 220466341384, 0, 150889957444, 0, 88233872148, 0, 29055958358] : Array ℤ)[a]?.getD 0
  | 33 => (#[0, 1084358020773, 747140160850, 0, 488907319771, 415481977194, 0, 308184961149, 265516940760, 0, 192160500971, 0, 0, 98682300406, 69875379960, 0, 13856851396] : Array ℤ)[a]?.getD 0
  | 34 => (#[0, 1085021893532, 0, 591248267819, 0, 418847309217, 0, 312963877702, 0, 233515608851, 0, 167277935859, 0, 108293007679, 0, 53263413035, 0] : Array ℤ)[a]?.getD 0
  | 35 => (#[0, 1085638668156, 749705725953, 593106548528, 494072678486, 0, 364970283619, 0, 276138195781, 239321236003, 0, 174549178934, 145172426630, 117159893016, 0, 0, 38152336675, 12685761822] : Array ℤ)[a]?.getD 0
  | 36 => (#[0, 1086212893772, 0, 0, 0, 424877848451, 0, 321516975626, 0, 0, 0, 181290576037, 0, 125363343481, 0, 0, 0, 24342799170] : Array ℤ)[a]?.getD 0
  | 37 => (#[0, 1086748569688, 751928836956, 596449427222, 498545308071, 427587367050, 371747035728, 325355595276, 285306022891, 249729120708, 217419413360, 187555534144, 159551606561, 132972604527, 107483311489, 82815959896, 58748722066, 35090697369, 11670832697] : Array ℤ)[a]?.getD 0
  | 38 => (#[0, 1087249224539, 0, 597956862477, 0, 430118188872, 0, 328938714643, 0, 254407789313, 0, 193390619293, 0, 140047661142, 0, 91245068949, 0, 45030789650, 0] : Array ℤ)[a]?.getD 0
  | 39 => (#[0, 1087717982211, 753870261517, 0, 502448825221, 432486428561, 0, 332289642967, 293286202147, 0, 227568512677, 198836615275, 0, 0, 122420490436, 0, 76419656625, 54249613091, 0, 10784386807] : Array ℤ)[a]?.getD 0
  | 40 => (#[0, 1088157617225, 0, 600691235644, 0, 0, 0, 335429011576, 0, 262872089502, 0, 203929390857, 0, 152797555789, 0, 0, 0, 62821585964, 0, 20779598266] : Array ℤ)[a]?.getD 0
  | 41 => (#[0, 1088570601318, 755577569148, 601934062391, 505879825488, 436790738298, 382843522975, 338375142402, 300284753384, 266709960337, 236452861603, 208700615204, 182877040363, 158558250457, 135421954311, 113215529962, 91735073021, 70811108482, 50298464450, 30068789816, 10004750019] : Array ℤ)[a]?.getD 0
  | 42 => (#[0, 1088959142871, 0, 0, 0, 438750858837, 0, 0, 0, 0, 0, 213178351609, 0, 163958263978, 0, 0, 0, 78274230205, 0, 38723558395, 0] : Array ℤ)[a]?.getD 0
  | 43 => (#[0, 1089325220416, 757088474157, 604204516338, 508914776188, 440596883297, 387429398904, 343751241392, 306463669913, 273706573039, 244284555742, 217387553244, 192442489995, 169028982060, 146828723187, 125593663144, 105125186348, 85259987327, 65860152523, 46805944794, 27990345486, 9314733057] : Array ℤ)[a]?.getD 0
  | 44 => (#[0, 1089670611238, 0, 605243503412, 0, 442337915291, 0, 346208861466, 0, 276902161452, 0, 0, 0, 173798303325, 0, 131220592453, 0, 91811485221, 0, 54370021492, 0, 18008448315] : Array ℤ)[a]?.getD 0
  | 45 => (#[0, 1089996915779, 758433221790, 0, 511614921151, 0, 0, 348528958516, 311951954706, 0, 0, 225087046374, 0, 178291109608, 156906771924, 0, 116921382640, 97966782403, 0, 61463165163, 0, 0, 8700547051] : Array ℤ)[a]?.getD 0
  | 46 => (#[0, 1090305578769, 0, 607153252057, 0, 445536952530, 0, 350722107745, 0, 282766135624, 0, 228615125620, 0, 182529661775, 0, 141504633897, 0, 103759618007, 0, 68127086360, 0, 33764546314, 0] : Array ℤ)[a]?.getD 0
  | 47 => (#[0, 1090597907261, 759636320200, 608032327903, 514029831565, 447009016188, 395151112773, 352797857699, 316853513942, 285461202276, 257429037098, 231950796869, 208457649690, 186533934663, 165866642577, 146213708568, 127383330237, 109220014613, 91594872669, 74398670107, 57536705687, 40924918756, 24486826738, 8151016047] : Array ℤ)[a]?.getD 0
  | 48 => (#[0, 1090875086418, 0, 0, 0, 448404380712, 0, 354764849985, 0, 0, 0, 235108565137, 0, 190321901798, 0, 0, 0, 114374781401, 0, 80310667565, 0, 0, 0, 15802974786] : Array ℤ)[a]?.getD 0
  | 49 => (#[0, 1091138193051, 760717816975, 609656819754, 516200016976, 449728534959, 398424582860, 0, 321252902070, 290434798984, 262985971805, 238101546930, 215214163695, 193909778486, 0, 154876274046, 136717518398, 119247936352, 102341505775, 85892269415, 69809296150, 0, 38431663011, 23000174994, 7656996258] : Array ℤ)[a]?.getD 0
  | 50 => (#[0, 1091388207544, 0, 610408446043, 0, 0, 0, 358403199938, 0, 292733087241, 0, 240941630683, 0, 197312230392, 0, 0, 0, 123861062801, 0, 91169584367, 0, 60007982494, 0, 29781690603, 0] : Array ℤ)[a]?.getD 0
  | 51 => (#[0, 1091626024160, 761694252952, 0, 518158872455, 452182743578, 0, 360088170486, 325219568491, 0, 267992000861, 243639615642, 0, 200542552993, 181075313869, 0, 145090267860, 0, 0, 96166041020, 80763542936, 0, 50835979517, 36182144343, 0, 7210941964] : Array ℤ)[a]?.getD 0
  | 52 => (#[0, 1091852460128, 0, 611803979821, 0, 453321505511, 0, 361691755359, 0, 296995502961, 0, 246205332302, 0, 0, 0, 166250196116, 0, 132383160922, 0, 100902727329, 0, 71042557183, 0, 42232343466, 0, 14013712588] : Array ℤ)[a]?.getD 0
  | 53 => (#[0, 1092068263610, 762579383974, 612452609548, 519934149547, 454406560428, 404053531225, 363219367809, 328811041205, 298974548989, 272521084841, 248647747404, 226789309746, 206534051662, 187573299686, 169669789585, 152637067129, 136325633801, 120613359890, 105398678829, 90595640575, 76130234004, 61937590438, 47959806341, 34144203531, 20441897358, 6806576926] : Array ℤ)[a]?.getD 0
  | 54 => (#[0, 1092274120697, 0, 0, 0, 455441393113, 0, 364675965625, 0, 0, 0, 250975055531, 0, 209316264347, 0, 0, 0, 140075491895, 0, 109671124659, 0, 0, 0, 53389201514, 0, 26525399294, 0] : Array ℤ)[a]?.getD 0
  | 55 => (#[0, 1092470661594, 763384733426, 613661958508, 521549080463, 0, 406486577808, 366066097228, 332075344096, 302660960519, 0, 0, 231776323967, 211968640276, 193463950789, 0, 159469402869, 143645898004, 128434687439, 113735698551, 0, 85549425695, 0, 58542716491, 45345842391, 0, 19335395768, 6438642744] : Array ℤ)[a]?.getD 0
  | 56 => (#[0, 1092658466052, 0, 614226325579, 0, 457372930411, 0, 0, 0, 304379783391, 0, 255313740711, 0, 214499583290, 0, 178983732404, 0, 147048858995, 0, 117606620417, 0, 0, 0, 63440368974, 0, 37762519601, 0, 12538410437] : Array ℤ)[a]?.getD 0
  | 57 => (#[0, 1092838068259, 764120019687, 0, 523023246866, 458275285186, 0, 368663347937, 335052853769, 0, 280384901680, 257338321615, 0, 216916804193, 198824675289, 0, 165679842037, 150295349785, 0, 0, 107501001065, 0, 80960065088, 68100271378, 0, 42961699673, 30599729608, 0, 6102704118] : Array ℤ)[a]?.getD 0
  | 58 => (#[0, 1093009961139, 0, 615282508286, 0, 459138765207, 0, 369877860180, 0, 307593925409, 0, 259274320284, 0, 219227390012, 0, 184504812524, 0, 153395421662, 0, 124818240951, 0, 98041582784, 0, 72538856563, 0, 47907975815, 0, 23822603251, 0] : Array ℤ)[a]?.getD 0
  | 59 => (#[0, 1093174600167, 764793490098, 615777181701, 524373257629, 459965677804, 410739575440, 371040752667, 337777741146, 309098176697, 283814983502, 261127099139, 240471262210, 221437865112, 203720517352, 187084434651, 171345870459, 156358297224, 142002860937, 128181624131, 114812676520, 101826525368, 89163379958, 76771071463, 64603430240, 52618996178, 40779972687, 29051358974, 17400211519, 5794996683] : Array ℤ)[a]?.getD 0
  | 60 => (#[0, 1093332406780, 0, 0, 0, 0, 0, 372155051694, 0, 0, 0, 262901608061, 0, 223554245295, 0, 0, 0, 159192453682, 0, 131396946999, 0, 0, 0, 80810544068, 0, 0, 0, 0, 0, 11304997375] : Array ℤ)[a]?.getD 0
  | 61 => (#[0, 1093483771461, 765412184298, 616706050200, 525613282825, 461518179272, 412606218408, 373223558779, 340279101662, 311920868423, 286962187516, 264602422751, 244278764402, 225582085818, 208206511132, 191917809259, 176532830950, 161905696403, 147918257054, 134473346961, 121489903030, 108899366666, 96642981344, 84669727797, 72934719549, 61397934608, 50023195123, 38777330190, 27629474252, 16550464238, 5512306991] : Array ℤ)[a]?.getD 0
  | 62 => (#[0, 1093629056451, 0, 617142512528, 0, 462247577287, 0, 374248870738, 0, 313246365899, 0, 266233778859, 0, 227526524125, 0, 194184301974, 0, 164505223841, 0, 137419235082, 0, 112207726036, 0, 88360027054, 0, 65493755233, 0, 43307370541, 0, 21549892628, 0] : Array ℤ)[a]?.getD 0
  | 63 => (#[0, 1093768598238, 765982143578, 0, 526755477771, 462948052760, 0, 0, 342581849485, 0, 289858252940, 267799602572, 0, 229392317876, 0, 0, 181296199488, 166997685072, 0, 140242366758, 127608656998, 0, 103487437487, 91891906646, 0, 69410424948, 58450682660, 0, 0, 26320050231, 0, 5251877059] : Array ℤ)[a]?.getD 0
  | 64 => (#[0, 1093902709691, 0, 617964566242, 0, 463621187620, 0, 376179379400, 0, 315741425688, 0, 269303537936, 0, 231183878994, 0, 198445232691, 0, 169389230873, 0, 142949904323, 0, 118413459029, 0, 95274987614, 0, 73159105126, 0, 51772897530, 0, 30876180932, 0, 10261365060] : Array ℤ)[a]?.getD 0
  | _ => 0

def err (d a : ℕ) : ℤ :=
  match d with
  | 3 => (#[0, 137770546] : Array ℤ)[a]?.getD 0
  | 4 => (#[0, 201343938] : Array ℤ)[a]?.getD 0
  | 5 => (#[0, 230514706, 57626263] : Array ℤ)[a]?.getD 0
  | 6 => (#[0, 243555464, 0] : Array ℤ)[a]?.getD 0
  | 7 => (#[0, 248499104, 124245328, 33131205] : Array ℤ)[a]?.getD 0
  | 8 => (#[0, 249158121, 0, 59320017] : Array ℤ)[a]?.getD 0
  | 9 => (#[0, 247476577, 154668513, 0, 22094558] : Array ℤ)[a]?.getD 0
  | 10 => (#[0, 244504109, 0, 95080328, 0] : Array ℤ)[a]?.getD 0
  | 11 => (#[0, 240832756, 168578909, 107031956, 56190745, 16054281] : Array ℤ)[a]?.getD 0
  | 12 => (#[0, 236807388, 0, 0, 0, 30136879] : Array ℤ)[a]?.getD 0
  | 13 => (#[0, 232633370, 174471420, 123361309, 79302361, 42293974, 12335621] : Array ℤ)[a]?.getD 0
  | 14 => (#[0, 228434475, 0, 128855685, 0, 52712086, 0] : Array ℤ)[a]?.getD 0
  | 15 => (#[0, 224285381, 176221015, 0, 94885179, 0, 0, 9857877] : Array ℤ)[a]?.getD 0
  | 16 => (#[0, 220230561, 0, 136328678, 0, 69211073, 0, 18875344] : Array ℤ)[a]?.getD 0
  | 17 => (#[0, 216295580, 175737295, 138785290, 105439283, 75699018, 49564254, 27034777, 8110397] : Array ℤ)[a]?.getD 0
  | 18 => (#[0, 212494043, 0, 0, 0, 81243170, 0, 34371371, 0] : Array ℤ)[a]?.getD 0
  | 19 => (#[0, 208831935, 174024048, 141947058, 112600772, 85985005, 62099591, 40944374, 22519216, 6823989] : Array ℤ)[a]?.getD 0
  | 20 => (#[0, 205310394, 0, 142872919, 0, 0, 0, 46821798, 0, 13205953] : Array ℤ)[a]?.getD 0
  | 21 => (#[0, 201927506, 171636074, 0, 117432302, 93519693, 0, 0, 34537524, 0, 5844769] : Array ℤ)[a]?.getD 0
  | 22 => (#[0, 198679467, 0, 143802482, 0, 96496864, 0, 56761743, 0, 24596358, 0] : Array ℤ)[a]?.getD 0
  | 23 => (#[0, 195561354, 168891811, 143916141, 120634242, 99046016, 79151372, 60950224, 44442492, 29628101, 16506985, 5079080] : Array ℤ)[a]?.getD 0
  | 24 => (#[0, 192567634, 0, 0, 0, 101226732, 0, 64692565, 0, 0, 0, 9893897] : Array ℤ)[a]?.getD 0
  | 25 => (#[0, 189692497, 165979039, 143640745, 122677539, 0, 84876099, 68037729, 52574174, 38485377, 0, 14431845, 4467015] : Array ℤ)[a]?.getD 0
  | 26 => (#[0, 186930073, 0, 143309966, 0, 104676521, 0, 71029235, 0, 42367653, 0, 18691378, 0] : Array ℤ)[a]?.getD 0
  | 27 => (#[0, 184274578, 163010394, 0, 123885425, 106024523, 0, 73705612, 59247501, 0, 33733742, 22678010, 0, 3968655] : Array ℤ)[a]?.getD 0
  | 28 => (#[0, 181720400, 0, 142370665, 0, 107164296, 0, 0, 0, 49180108, 0, 26401613, 0, 7765129] : Array ℤ)[a]?.getD 0
  | 29 => (#[0, 179262154, 160053905, 141794547, 124484035, 108122323, 92709368, 78245130, 64729568, 52162646, 40544330, 29874586, 20153384, 11380694, 3556491] : Array ℤ)[a]?.getD 0
  | 30 => (#[0, 176894713, 0, 0, 0, 0, 0, 80164827, 0, 0, 0, 33110654, 0, 14812516, 0] : Array ℤ)[a]?.getD 0
  | 31 => (#[0, 174613218, 157150430, 140490819, 124634345, 109580974, 95330670, 81883400, 69239132, 57397838, 46359488, 36124056, 26691515, 18061842, 10235015, 3211012] : Array ℤ)[a]?.getD 0
  | 32 => (#[0, 172413089, 0, 139781888, 0, 110118125, 0, 83421544, 0, 59691914, 0, 38929021, 0, 21132675, 0, 6302705] : Array ℤ)[a]?.getD 0
  | 33 => (#[0, 170290012, 154323967, 0, 124452732, 110547482, 0, 84797577, 72952868, 0, 51323818, 0, 0, 24030819, 16306559, 0, 2918039] : Array ℤ)[a]?.getD 0
  | 34 => (#[0, 168239937, 0, 138285805, 0, 110881805, 0, 86027729, 0, 63723386, 0, 43968599, 0, 26763209, 0, 12107074, 0] : Array ℤ)[a]?.getD 0
  | 35 => (#[0, 166259062, 151587886, 137509702, 124024486, 0, 98832863, 0, 76012836, 65492117, 0, 46229172, 37486911, 29337432, 0, 0, 8445541, 2667045] : Array ℤ)[a]?.getD 0
  | 36 => (#[0, 164343827, 0, 0, 0, 111308430, 0, 88106434, 0, 0, 0, 48333051, 0, 31761382, 0, 0, 0, 5247483] : Array ℤ)[a]?.getD 0
  | 37 => (#[0, 162490891, 148948810, 135922809, 123412868, 111418967, 99941086, 88979208, 78533314, 68603387, 59189410, 50291368, 41909246, 34043029, 26692704, 19858257, 13539676, 7736950, 2450068] : Array ℤ)[a]?.getD 0
  | 38 => (#[0, 160697126, 0, 135118661, 0, 111471305, 0, 89754914, 0, 69969355, 0, 52114506, 0, 36190251, 0, 22196487, 0, 10133120, 0] : Array ℤ)[a]?.getD 0
  | 39 => (#[0, 158959603, 146409065, 0, 122665292, 111472025, 0, 90442648, 80606508, 0, 62291250, 53812106, 0, 0, 31088458, 0, 18200730, 12435246, 0, 2260988] : Array ℤ)[a]?.getD 0
  | 40 => (#[0, 157275574, 0, 133501901, 0, 0, 0, 91050555, 0, 72372648, 0, 55393109, 0, 40111841, 0, 0, 0, 14643767, 0, 4456806] : Array ℤ)[a]?.getD 0
  | 41 => (#[0, 155642460, 143968249, 132693306, 121817616, 111341168, 101263945, 91585937, 82307129, 73427510, 64947066, 56865788, 49183663, 41900683, 35016835, 28532111, 22446500, 16759995, 11472587, 6584268, 2095030] : Array ℤ)[a]?.getD 0
  | 42 => (#[0, 154057849, 0, 0, 0, 111219268, 0, 0, 0, 0, 0, 58237795, 0, 43583978, 0, 0, 0, 18785884, 0, 8641469, 0] : Array ℤ)[a]?.getD 0
  | 43 => (#[0, 152519471, 141624258, 131083495, 120897169, 111065271, 101587786, 92464705, 83696015, 75281708, 67221773, 59516198, 52164976, 45168097, 38525551, 32237332, 26303429, 20723838, 15498547, 10627553, 6110847, 1948422] : Array ℤ)[a]?.getD 0
  | 44 => (#[0, 151025196, 0, 130284693, 0, 110882759, 0, 92819308, 0, 76094256, 0, 0, 0, 46659048, 0, 33948753, 0, 22576580, 0, 12542470, 0, 3846373] : Array ℤ)[a]?.getD 0
  | 45 => (#[0, 149573022, 139373952, 0, 119924914, 0, 0, 93123961, 84822964, 0, 0, 61817811, 0, 48062490, 41659238, 0, 29801519, 24347037, 0, 14386794, 0, 0, 1818148] : Array ℤ)[a]?.getD 0
  | 46 => (#[0, 148161067, 0, 128703948, 0, 110444617, 0, 93382999, 0, 77519023, 0, 62852621, 0, 49383732, 0, 37112296, 0, 26038260, 0, 16161573, 0, 7482188, 0] : Array ℤ)[a]?.getD 0
  | 47 => (#[0, 146787559, 137213599, 127923421, 118917014, 110194374, 101755487, 93600347, 85728947, 78141277, 70837330, 63817099, 57080577, 50627755, 44458629, 38573192, 32971436, 27653356, 22618947, 17868202, 13401117, 9217685, 5317905, 1701768] : Array ℤ)[a]?.getD 0
  | 48 => (#[0, 145450829, 0, 0, 0, 109926468, 0, 93779563, 0, 0, 0, 64715999, 0, 51799227, 0, 0, 0, 29195446, 0, 19508344, 0, 0, 0, 3363513] : Array ℤ)[a]?.getD 0
  | 49 => (#[0, 144149307, 135139163, 126384725, 117885984, 109642934, 101655567, 0, 86447849, 79227486, 72262777, 65553716, 59100297, 52902514, 0, 41273830, 35842919, 30667621, 25747931, 21083844, 16675354, 0, 8625153, 4983433, 1597293] : Array ℤ)[a]?.getD 0
  | 50 => (#[0, 142881508, 0, 125627345, 0, 0, 0, 94036213, 0, 79699136, 0, 66334314, 0, 53941701, 0, 0, 0, 32072922, 0, 22596674, 0, 14092470, 0, 6560278, 0] : Array ℤ)[a]?.getD 0
  | 51 => (#[0, 141646032, 133146502, 0, 116841539, 109036096, 0, 94119250, 87007836, 0, 73478993, 67061553, 0, 54920608, 49197093, 0, 38443951, 0, 0, 24048889, 19713091, 0, 11735303, 8093305, 0, 1503086] : Array ℤ)[a]?.getD 0
  | 52 => (#[0, 140441559, 0, 124137930, 0, 108715899, 0, 94175417, 0, 80516438, 0, 67738915, 0, 0, 0, 44828076, 0, 34694681, 0, 25442588, 0, 17071764, 0, 9582180, 0, 2973806] : Array ℤ)[a]?.getD 0
  | 53 => (#[0, 139266838, 131231483, 123406283, 115791234, 108386330, 101191564, 94206932, 87432427, 80868044, 74513780, 68369627, 62435582, 56711639, 51197794, 45894042, 40800379, 35916801, 31243305, 26779884, 22526537, 18483259, 14650046, 11026896, 7613805, 4410770, 1417787] : Array ℤ)[a]?.getD 0
  | 54 => (#[0, 138120687, 0, 0, 0, 108048578, 0, 94215818, 0, 0, 0, 68956679, 0, 57530222, 0, 0, 0, 37083359, 0, 28062887, 0, 0, 0, 12427714, 0, 5812961, 0] : Array ℤ)[a]?.getD 0
  | 55 => (#[0, 137001988, 129390072, 121969725, 114740942, 0, 100858050, 94203929, 87741353, 81470317, 0, 0, 63806401, 58301478, 52988073, 0, 42935800, 38196926, 33649553, 29293679, 0, 21156414, 0, 13785106, 10386677, 0, 4164257, 1340261] : Array ℤ)[a]?.getD 0
  | 56 => (#[0, 135909680, 0, 121264945, 0, 107352717, 0, 0, 0, 81725632, 0, 70010702, 0, 59028135, 0, 48777901, 0, 39259969, 0, 30474310, 0, 0, 0, 15099711, 0, 8510721, 0, 2653910] : Array ℤ)[a]?.getD 0
  | 57 => (#[0, 134842758, 127618376, 0, 113695225, 106996446, 0, 94124457, 87951240, 0, 76130336, 70482641, 0, 59712749, 54590543, 0, 44871595, 40274847, 0, 0, 27535459, 0, 19918220, 16372298, 0, 9805833, 6785286, 0, 1269550] : Array ℤ)[a]?.getD 0
  | 58 => (#[0, 133800270, 0, 119882489, 0, 106635694, 0, 94059850, 0, 82154925, 0, 70920887, 0, 60357708, 0, 50465358, 0, 41243811, 0, 32693041, 0, 24813024, 0, 17603738, 0, 11065163, 0, 5197277, 0] : Array ℤ)[a]?.getD 0
  | 59 => (#[0, 132781310, 125912680, 119204783, 112657614, 106271170, 100045448, 93980441, 88076148, 82332564, 76749686, 71327510, 66066032, 60965250, 56025160, 51245758, 46627042, 42169008, 37871655, 33734977, 29758973, 25943641, 22288978, 18794980, 15461645, 12288972, 9276958, 6425600, 3734897, 1204846] : Array ℤ)[a]?.getD 0
  | 60 => (#[0, 131785020, 0, 0, 0, 0, 0, 93887432, 0, 0, 0, 71704434, 0, 61537471, 0, 0, 0, 43052486, 0, 34734419, 0, 0, 0, 19947024, 0, 0, 0, 0, 0, 2387497] : Array ℤ)[a]?.getD 0
  | 61 => (#[0, 130810582, 124269450, 117876198, 111630824, 105533322, 99583690, 93781924, 88128021, 82621977, 77263790, 72053455, 66990970, 62076333, 57309539, 52690586, 48219471, 43896192, 39720745, 35693129, 31813339, 28081375, 24497234, 21060913, 17772410, 14631723, 11638850, 8793789, 6096537, 3547094, 1145456] : Array ℤ)[a]?.getD 0
  | 62 => (#[0, 129857220, 0, 117225189, 0, 105161103, 0, 93664934, 0, 82736656, 0, 72376245, 0, 62583676, 0, 53358928, 0, 44701977, 0, 36612804, 0, 29091388, 0, 22137712, 0, 15751757, 0, 9933508, 0, 4682948, 0] : Array ℤ)[a]?.getD 0
  | 63 => (#[0, 128924194, 122685350, 0, 110616924, 104787337, 0, 0, 88117035, 0, 77685522, 72674363, 0, 63061227, 0, 0, 49664434, 45471605, 0, 37495078, 33711377, 0, 26553091, 23178501, 0, 16838416, 13872917, 0, 0, 5794575, 0, 1090791] : Array ℤ)[a]?.getD 0
  | 64 => (#[0, 128010801, 0, 115949322, 0, 104412454, 0, 93400170, 0, 82912449, 0, 72949267, 0, 63510603, 0, 54596436, 0, 46206747, 0, 38341517, 0, 31000728, 0, 24184364, 0, 17892407, 0, 12124843, 0, 6881659, 0, 2162841] : Array ℤ)[a]?.getD 0
  | _ => 0

def Y (d a : ℕ) : ℤ :=
  match d with
  | 3 => (#[0, 139557563] : Array ℤ)[a]?.getD 0
  | 4 => (#[0, 100508526] : Array ℤ)[a]?.getD 0
  | 5 => (#[0, 81306111, -23097346] : Array ℤ)[a]?.getD 0
  | 6 => (#[0, 81750892, 0] : Array ℤ)[a]?.getD 0
  | 7 => (#[0, 62952523, -27237537, -22814157] : Array ℤ)[a]?.getD 0
  | 8 => (#[0, 80746517, 0, -19761983] : Array ℤ)[a]?.getD 0
  | 9 => (#[0, 79508578, -43346731, 0, 16702236] : Array ℤ)[a]?.getD 0
  | 10 => (#[0, 65092279, 0, -22929825, 0] : Array ℤ)[a]?.getD 0
  | 11 => (#[0, 45938264, -35950277, -9499668, 23222700, -27932809] : Array ℤ)[a]?.getD 0
  | 12 => (#[0, 72735386, 0, 0, 0, -9015522] : Array ℤ)[a]?.getD 0
  | 13 => (#[0, 52548533, -11696737, -36296360, -23787532, -30428256, 12413292] : Array ℤ)[a]?.getD 0
  | 14 => (#[0, 101270283, 0, -54189479, 0, -44371366, 0] : Array ℤ)[a]?.getD 0
  | 15 => (#[0, 58680375, -41289465, 0, 7702245, 0, 0, -11240156] : Array ℤ)[a]?.getD 0
  | 16 => (#[0, 62803233, 0, -24868231, 0, -5106210, 0, -17943328] : Array ℤ)[a]?.getD 0
  | 17 => (#[0, 25264014, -37886124, -41347293, 37486144, 32627396, 58219204, 5132568, -47631251] : Array ℤ)[a]?.getD 0
  | 18 => (#[0, 66027476, 0, 0, 0, -19065200, 0, -3341729, 0] : Array ℤ)[a]?.getD 0
  | 19 => (#[0, 298309075, 657295851, -682829043, -483301378, 10322918, -277404723, -767679245, -514856548, 762788646] : Array ℤ)[a]?.getD 0
  | 20 => (#[0, 87989990, 0, -46932030, 0, 0, 0, -24002176, 0, 22897696] : Array ℤ)[a]?.getD 0
  | 21 => (#[0, 82930763, -49494174, 0, 14596425, -33204063, 0, 0, -10573098, 0, 33557974] : Array ℤ)[a]?.getD 0
  | 22 => (#[0, 52445827, 0, -26487878, 0, -9203078, 0, -24024944, 0, -1134513, 0] : Array ℤ)[a]?.getD 0
  | 23 => (#[0, 36569141, -40354568, -1179443, 7922803, -11732590, 16950487, -23512762, 3321335, -17276096, 27475052, -13607526] : Array ℤ)[a]?.getD 0
  | 24 => (#[0, 83113583, 0, 0, 0, -29907479, 0, -20891937, 0, 0, 0, 10378157] : Array ℤ)[a]?.getD 0
  | 25 => (#[0, 62424606, -11191832, -21418421, -35513205, 0, -5394768, -36716231, 17687046, -14615768, 0, -25852629, 21079299] : Array ℤ)[a]?.getD 0
  | 26 => (#[0, 52600697, 0, -17659342, 0, -26356724, 0, 73776, 0, 5758025, 0, -25497593, 0] : Array ℤ)[a]?.getD 0
  | 27 => (#[0, 41155110, -50145798, 0, 28824534, -12247562, 0, 11031876, -767305, 0, 37586230, 17830892, 0, -24369840] : Array ℤ)[a]?.getD 0
  | 28 => (#[0, 73991026, 0, -42754664, 0, -24731464, 0, 0, 0, 19640030, 0, 11434944, 0, -27279403] : Array ℤ)[a]?.getD 0
  | 29 => (#[0, 22441803, -20764540, -34955358, -2857099, -30890553, 42951331, 8184117, -315680, 35065981, 42363247, 26322413, -20842401, -6499636, -24270992] : Array ℤ)[a]?.getD 0
  | 30 => (#[0, 74508665, 0, 0, 0, 0, 0, -22384543, 0, 0, 0, -15760511, 0, -11396112, 0] : Array ℤ)[a]?.getD 0
  | 31 => (#[0, 82754481, 593653833, -1098746554, -1012880103, 894405143, 951400759, 180548225, 1040857481, -247143279, -1085871477, -837988690, -462489160, 403118445, -782376752, 678268010] : Array ℤ)[a]?.getD 0
  | 32 => (#[0, 57175326, 0, 2390651, 0, -29795517, 0, -43872470, 0, -25929116, 0, -24689302, 0, 27258895, 0, -5627934] : Array ℤ)[a]?.getD 0
  | 33 => (#[0, 62036094, -26875373, 0, 1184900, -21164496, 0, -22702662, -21266211, 0, 2306317, 0, 0, -23500235, 3719136, 0, 22316036] : Array ℤ)[a]?.getD 0
  | 34 => (#[0, 42876867, 0, -39397207, 0, 11158821, 0, -2757874, 0, 24908390, 0, -30361231, 0, -32135087, 0, 7567593, 0] : Array ℤ)[a]?.getD 0
  | 35 => (#[0, 46264224, -37991521, -16844124, 14297133, 0, 15284575, 0, -9934535, -16068601, 0, -165205, 8221504, -22373600, 0, 0, 15626604, -12702930] : Array ℤ)[a]?.getD 0
  | 36 => (#[0, 56913822, 0, 0, 0, -15203075, 0, -15301212, 0, 0, 0, -11959478, 0, 3862152, 0, 0, 0, -9113680] : Array ℤ)[a]?.getD 0
  | 37 => (#[0, 73878801, -2417842, -35614343, -65632510, 4356805, -15054493, -30656153, 63328690, -46385028, -50259106, -24274128, 34618953, 11946576, 4508916, -27916031, -26910236, -59958389, 59704263] : Array ℤ)[a]?.getD 0
  | 38 => (#[0, -84808023, 0, -288296742, 0, 312518712, 0, -427357467, 0, 541790665, 0, 557927903, 0, 481263916, 0, 60917110, 0, -597318261, 0] : Array ℤ)[a]?.getD 0
  | 39 => (#[0, 59127299, -45724471, 0, -1343509, -26037246, 0, 5625176, 7595855, 0, 16267121, -14609642, 0, 0, 7968895, 0, 18708763, -23853736, 0, 74289] : Array ℤ)[a]?.getD 0
  | 40 => (#[0, 62660627, 0, -37003010, 0, 0, 0, -22900916, 0, 16490087, 0, -6407643, 0, 1101306, 0, 0, 0, 9929076, 0, -25329441] : Array ℤ)[a]?.getD 0
  | 41 => (#[0, 58896796, 11786701, -24634652, -20013465, -54239633, -28585211, 446108, -57926950, -45040216, 54126629, 2802604, -7597987, 20427604, -35267489, 74796888, 37980232, -49816287, 40385529, -56577544, 13140666] : Array ℤ)[a]?.getD 0
  | 42 => (#[0, 76531778, 0, 0, 0, -34660113, 0, 0, 0, 0, 0, -9049592, 0, -2059103, 0, 0, 0, -17864662, 0, -4621954, 0] : Array ℤ)[a]?.getD 0
  | 43 => (#[0, 21012444, -49468110, 2134712, 26868744, -38999521, 31062096, -1065004, 14150881, -25420746, 24882365, 11532199, -1197376, 31635243, -19859807, 39190109, -6955650, -42157070, -23981636, 8612014, 34990826, -18731799] : Array ℤ)[a]?.getD 0
  | 44 => (#[0, 28583218, 0, -73387492, 0, -23162033, 0, 50149057, 0, 56263215, 0, 0, 0, 57397739, 0, 74174027, 0, -13958962, 0, -46899592, 0, -23862622] : Array ℤ)[a]?.getD 0
  | 45 => (#[0, 62799934, -15021694, 0, -46183479, 0, 0, 13280203, 57138357, 0, 0, -63104543, 0, -35542898, -39758892, 0, -43878414, -61810706, 0, -9218817, 0, 0, 32617973] : Array ℤ)[a]?.getD 0
  | 46 => (#[0, 49769826, 0, -13849558, 0, -13515390, 0, -27997687, 0, 2521260, 0, -18668588, 0, -17918250, 0, -6342614, 0, -7157374, 0, -4272712, 0, 5161993, 0] : Array ℤ)[a]?.getD 0
  | 47 => (#[0, 38909848, 10490225, -40790027, 35561158, -25710287, 4262304, -52364060, -1135501, 11696073, -15199891, -47749406, -48912690, 10720469, -13044362, 51528378, 2665525, -19546535, 16016208, 32346498, -21704130, 40403678, -12976843, -7357077] : Array ℤ)[a]?.getD 0
  | 48 => (#[0, 62143687, 0, 0, 0, -29083645, 0, -7720716, 0, 0, 0, -7412836, 0, -17791017, 0, 0, 0, 13171260, 0, 823876, 0, 0, 0, -20969962] : Array ℤ)[a]?.getD 0
  | 49 => (#[0, -3973333, -57670846, -2027315, 34828570, -5352710, 56596993, 0, 19731649, 45660989, 65434855, -8440357, -46859775, -9720152, 0, 12842755, -35647915, -33803898, -25586590, 51813327, -6327915, 0, 74900449, 20021036, -51616226] : Array ℤ)[a]?.getD 0
  | 50 => (#[0, 55409017, 0, -14686131, 0, 0, 0, -23096536, 0, -19261148, 0, -9520880, 0, -9921527, 0, 0, 0, -6569531, 0, 15779427, 0, 15722492, 0, -27988275, 0] : Array ℤ)[a]?.getD 0
  | 51 => (#[0, 42380287, -37176265, 0, 19837947, -9632317, 0, -8413597, -21211529, 0, 8456703, -20323868, 0, -7908178, 17378734, 0, -671657, 0, 0, -10298653, 887457, 0, 26240538, 10485751, 0, -16898563] : Array ℤ)[a]?.getD 0
  | 52 => (#[0, 50771695, 0, -33339248, 0, -4813858, 0, -14119651, 0, 3643274, 0, -10024360, 0, 0, 0, 15473256, 0, -2114747, 0, -14193418, 0, 21542894, 0, -15679913, 0, -1829015] : Array ℤ)[a]?.getD 0
  | 53 => (#[0, -26635408, 185975569, -104204251, -420591193, -610370187, -123201965, 624940816, 628480318, 174835066, 618490845, -482847170, 441915933, -468085505, -423988369, 570123162, -693362165, 364124195, 138630244, 464901940, -602870588, -589313102, 403127438, 694012672, -598123067, -238503531, 168000903] : Array ℤ)[a]?.getD 0
  | 54 => (#[0, 55076596, 0, 0, 0, -17848759, 0, -6621246, 0, 0, 0, 7921271, 0, -19687945, 0, 0, 0, -24965287, 0, -14014357, 0, 0, 0, -20904414, 0, 11200782, 0] : Array ℤ)[a]?.getD 0
  | 55 => (#[0, 35699346, -43311316, -18521113, -33419506, 0, 40265397, -7838326, 28841446, 6551985, 0, 0, 31087995, 34135567, 38786000, 0, 24130626, -16182418, -37583802, 240730, 0, -7654568, 0, -8570205, -28844661, 0, 7276897, 1478241] : Array ℤ)[a]?.getD 0
  | 56 => (#[0, 55150063, 0, -26162580, 0, -32676620, 0, 0, 0, 14369676, 0, -5074750, 0, -8330581, 0, 18948831, 0, -16509685, 0, -5270348, 0, 0, 0, -7945158, 0, 16592090, 0, -18840981] : Array ℤ)[a]?.getD 0
  | 57 => (#[0, 193530530, 150274708, 0, -187431874, -58725885, 0, -275295203, -140051776, 0, -243916265, 96300744, 0, 41410860, 67399692, 0, 258749255, -200629763, 0, 0, 147963665, 0, -226908993, -223040330, 0, -33406562, -255391390, 0, 238474395] : Array ℤ)[a]?.getD 0
  | 58 => (#[0, 40146203, 0, -29621630, 0, -27155620, 0, -1084404, 0, 18688459, 0, 13107712, 0, -7543042, 0, 25037842, 0, 5282034, 0, -23161362, 0, -1475619, 0, -22005691, 0, -2533249, 0, -7623140, 0] : Array ℤ)[a]?.getD 0
  | 59 => (#[0, 39537258, -55789002, -786118, 28164132, -11563409, 30167933, 19834244, -17686398, -24171919, 13831652, 15561390, -14046563, -28983560, -9792506, 3003141, 19650060, -12441547, 4285077, -45909241, -13998349, -34884406, -20725580, -15529091, 7699644, -25439078, 34766428, 13790112, 32550488, -5559977] : Array ℤ)[a]?.getD 0
  | 60 => (#[0, 72867811, 0, 0, 0, 0, 0, -19019017, 0, 0, 0, -24717233, 0, -8339935, 0, 0, 0, 3056209, 0, -8956685, 0, 0, 0, 3365564, 0, 0, 0, 0, 0, -1640909] : Array ℤ)[a]?.getD 0
  | 61 => (#[0, 122261357, 7578012, -72362013, -78746128, 87003585, -21060174, -33485064, 93620912, 32735798, -94778125, 111977437, 42669705, -147169543, -71838987, -96259084, -133306172, -90310877, 6640777, -93580368, 88700054, 7744397, -130545959, -106066844, -88968627, 54232414, 101480992, -67845305, 118754296, -140625109, 127232865] : Array ℤ)[a]?.getD 0
  | 62 => (#[0, -104633795, 0, -682015813, 0, 620233409, 0, 273029388, 0, 21779576, 0, -380253081, 0, 387750421, 0, 264948401, 0, 589333679, 0, 130734665, 0, 647282676, 0, -584463673, 0, -469110493, 0, 645402313, 0, -519692294, 0] : Array ℤ)[a]?.getD 0
  | 63 => (#[0, 43355799, -47684873, 0, 1303922, -15500473, 0, 0, 2759442, 0, 34547657, -2430549, 0, 6893882, 0, 0, 23027258, -20976809, 0, 6468658, -8212811, 0, 31362224, 4659309, 0, -7684281, 5323612, 0, 0, -6438689, 0, -3420188] : Array ℤ)[a]?.getD 0
  | 64 => (#[0, 48830954, 0, -11712157, 0, -6585466, 0, -38838453, 0, -20950667, 0, -10586749, 0, 3258631, 0, -9276994, 0, -3649015, 0, -24000299, 0, 14102535, 0, 4978460, 0, 5034031, 0, 23210036, 0, -14102833, 0, -8344362] : Array ℤ)[a]?.getD 0
  | _ => 0

end OddCenter.Table

namespace OddCenter.Table

def entriesOK (d : ℕ) : Bool :=
  (List.range d).all fun a =>
    if 0 < a ∧ 2*a < d ∧ Nat.Coprime a d then
      decide (X d a - err d a ≤ Dyadic.lower (2^40) d a (d-a) 64 ∧
        Dyadic.upper (2^40) d a (d-a) 64 ≤ X d a + err d a)
    else true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified0 : entriesOK 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified1 : entriesOK 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified2 : entriesOK 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified3 : entriesOK 3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified4 : entriesOK 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified5 : entriesOK 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified6 : entriesOK 6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified7 : entriesOK 7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified8 : entriesOK 8 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified9 : entriesOK 9 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified10 : entriesOK 10 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified11 : entriesOK 11 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified12 : entriesOK 12 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified13 : entriesOK 13 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified14 : entriesOK 14 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified15 : entriesOK 15 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified16 : entriesOK 16 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified17 : entriesOK 17 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified18 : entriesOK 18 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified19 : entriesOK 19 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified20 : entriesOK 20 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified21 : entriesOK 21 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified22 : entriesOK 22 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified23 : entriesOK 23 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified24 : entriesOK 24 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified25 : entriesOK 25 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified26 : entriesOK 26 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified27 : entriesOK 27 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified28 : entriesOK 28 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified29 : entriesOK 29 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified30 : entriesOK 30 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified31 : entriesOK 31 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified32 : entriesOK 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified33 : entriesOK 33 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified34 : entriesOK 34 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified35 : entriesOK 35 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified36 : entriesOK 36 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified37 : entriesOK 37 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified38 : entriesOK 38 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified39 : entriesOK 39 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified40 : entriesOK 40 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified41 : entriesOK 41 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified42 : entriesOK 42 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified43 : entriesOK 43 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified44 : entriesOK 44 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified45 : entriesOK 45 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified46 : entriesOK 46 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified47 : entriesOK 47 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified48 : entriesOK 48 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified49 : entriesOK 49 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified50 : entriesOK 50 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified51 : entriesOK 51 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified52 : entriesOK 52 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified53 : entriesOK 53 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified54 : entriesOK 54 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified55 : entriesOK 55 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified56 : entriesOK 56 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified57 : entriesOK 57 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified58 : entriesOK 58 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified59 : entriesOK 59 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified60 : entriesOK 60 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified61 : entriesOK 61 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified62 : entriesOK 62 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified63 : entriesOK 63 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem verified64 : entriesOK 64 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bounds {d a : ℕ} (hd : d ≤ 64) (ha : a ∈ reps d) :
    X d a - err d a ≤ Dyadic.lower (2^40) d a (d-a) 64 ∧
    Dyadic.upper (2^40) d a (d-a) 64 ≤ X d a + err d a := by
  have hcheck : entriesOK d = true := by
    interval_cases d
    · exact verified0
    · exact verified1
    · exact verified2
    · exact verified3
    · exact verified4
    · exact verified5
    · exact verified6
    · exact verified7
    · exact verified8
    · exact verified9
    · exact verified10
    · exact verified11
    · exact verified12
    · exact verified13
    · exact verified14
    · exact verified15
    · exact verified16
    · exact verified17
    · exact verified18
    · exact verified19
    · exact verified20
    · exact verified21
    · exact verified22
    · exact verified23
    · exact verified24
    · exact verified25
    · exact verified26
    · exact verified27
    · exact verified28
    · exact verified29
    · exact verified30
    · exact verified31
    · exact verified32
    · exact verified33
    · exact verified34
    · exact verified35
    · exact verified36
    · exact verified37
    · exact verified38
    · exact verified39
    · exact verified40
    · exact verified41
    · exact verified42
    · exact verified43
    · exact verified44
    · exact verified45
    · exact verified46
    · exact verified47
    · exact verified48
    · exact verified49
    · exact verified50
    · exact verified51
    · exact verified52
    · exact verified53
    · exact verified54
    · exact verified55
    · exact verified56
    · exact verified57
    · exact verified58
    · exact verified59
    · exact verified60
    · exact verified61
    · exact verified62
    · exact verified63
    · exact verified64
  simp only [reps, Finset.mem_filter, Finset.mem_Ico] at ha
  have h := (List.all_eq_true.mp hcheck) a (List.mem_range.mpr ha.1.1.2)
  simpa only [ite_eq_left (show 0 < a ∧ 2*a < d ∧ Nat.Coprime a d from
    ⟨ha.1.1.1, ha.1.2, ha.2⟩), decide_eq_true_eq] using h

end OddCenter.Table

namespace OddCenter.Table

def gap (d : ℕ) : Prop :=
  (∑ r ∈ reps d, |residual d (reps d) (X d) (Y d) (2^40) (2^26) r|) +
  (∑ a ∈ reps d, err d a) * (∑ b ∈ reps d, |Y d b|) < (2^40 : ℤ)*2^26

instance (d : ℕ) : Decidable (gap d) := by unfold gap; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_3 : gap 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_4 : gap 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_5 : gap 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_6 : gap 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_7 : gap 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_8 : gap 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_9 : gap 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_10 : gap 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_11 : gap 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_12 : gap 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_13 : gap 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_14 : gap 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_15 : gap 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_16 : gap 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_17 : gap 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_18 : gap 18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_19 : gap 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_20 : gap 20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_21 : gap 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_22 : gap 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_23 : gap 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_24 : gap 24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_25 : gap 25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_26 : gap 26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_27 : gap 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_28 : gap 28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_29 : gap 29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_30 : gap 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_31 : gap 31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_32 : gap 32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_33 : gap 33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_34 : gap 34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_35 : gap 35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_36 : gap 36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_37 : gap 37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_38 : gap 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_39 : gap 39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_40 : gap 40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_41 : gap 41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_42 : gap 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_43 : gap 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_44 : gap 44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_45 : gap 45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_46 : gap 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_47 : gap 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_48 : gap 48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_49 : gap 49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_50 : gap 50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_51 : gap 51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_52 : gap 52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_53 : gap 53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_54 : gap 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_55 : gap 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_56 : gap 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_57 : gap 57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_58 : gap 58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_59 : gap 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_60 : gap 60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_61 : gap 61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_62 : gap 62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_63 : gap 63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_64 : gap 64 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_gaps (d : ℕ) (hl : 3 ≤ d) (hu : d ≤ 64) : gap d := by
  interval_cases d
  · exact gap_3
  · exact gap_4
  · exact gap_5
  · exact gap_6
  · exact gap_7
  · exact gap_8
  · exact gap_9
  · exact gap_10
  · exact gap_11
  · exact gap_12
  · exact gap_13
  · exact gap_14
  · exact gap_15
  · exact gap_16
  · exact gap_17
  · exact gap_18
  · exact gap_19
  · exact gap_20
  · exact gap_21
  · exact gap_22
  · exact gap_23
  · exact gap_24
  · exact gap_25
  · exact gap_26
  · exact gap_27
  · exact gap_28
  · exact gap_29
  · exact gap_30
  · exact gap_31
  · exact gap_32
  · exact gap_33
  · exact gap_34
  · exact gap_35
  · exact gap_36
  · exact gap_37
  · exact gap_38
  · exact gap_39
  · exact gap_40
  · exact gap_41
  · exact gap_42
  · exact gap_43
  · exact gap_44
  · exact gap_45
  · exact gap_46
  · exact gap_47
  · exact gap_48
  · exact gap_49
  · exact gap_50
  · exact gap_51
  · exact gap_52
  · exact gap_53
  · exact gap_54
  · exact gap_55
  · exact gap_56
  · exact gap_57
  · exact gap_58
  · exact gap_59
  · exact gap_60
  · exact gap_61
  · exact gap_62
  · exact gap_63
  · exact gap_64

end OddCenter.Table


theorem Conjectures.Goldbach.AlpogeSmallOddCenterNonvanishing : (by
  classical
  exact
    ∀ d : ℕ, d ≤ 64 → ∀ inst : NeZero d, ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 → @DirichletCharacter.LFunction d inst χ (1/2 : ℂ) ≠ 0) := by
  have hr (d : ℕ) : OddCenter.halfUnits d = OddCenter.Table.reps d := by
    ext a
    simp only [OddCenter.halfUnits, OddCenter.Table.reps, Finset.mem_filter]
    tauto
  apply OddCenter.frozen_of_integer_certificate (2^40) (2^26)
    OddCenter.Table.X OddCenter.Table.err OddCenter.Table.Y
  · intro d inst _ hd a ha
    rw [hr d] at ha
    obtain ⟨hl, hu⟩ := OddCenter.Table.bounds hd ha
    obtain ⟨⟨hI, hsmall⟩, _⟩ := Finset.mem_filter.mp ha |>.imp_left Finset.mem_filter.mp
    have hpos : 0 < a := (Finset.mem_Ico.mp hI).1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] using
      OddCenter.analytic_weight_interval (2^40) d a 64 hpos hsmall.le (by decide)
        (OddCenter.Table.X d a) (OddCenter.Table.err d a) hl hu
  · intro d hl hu
    rw [hr d]
    exact OddCenter.Table.all_gaps d hl hu

-- Paired enclosure by the author of accepted submission sub_00340feba64137c304a85be479e8e3f4.

section


open Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace Conjectures.Goldbach.OddCenterPaired

noncomputable section

private theorem cpow_sub_bound {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(u : ℂ) ^ (-s) - (v : ℂ) ^ (-s)‖ ≤
      ‖s‖ * u ^ (-s.re - 1) * (v - u) := by
  have hsn : s ≠ 0 := fun h => by simp [h] at hs
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc u v) :
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s))
        ((-s) * (x : ℂ) ^ (-s - 1)) (Set.Icc u v) x :=
    (hasDerivAt_ofReal_cpow_const (hu.trans_le hx.1).ne'
      (neg_ne_zero.mpr hsn)).hasDerivWithinAt
  rw [norm_sub_rev]
  apply norm_image_sub_le_of_norm_deriv_le_segment' hderiv _ v ⟨huv, le_rfl⟩
  intro x hx
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hu.trans_le hx.1),
    Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hu hx.1 (by linarith)) (norm_nonneg _)

private def hurwitzPair (a b : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ((k : ℝ) + a : ℝ) ^ (-s) - ((k : ℝ) + b : ℝ) ^ (-s)

private theorem hurwitzPair_bound {a b ε M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hε : 0 < ε) (s : ℂ) (hs : ε ≤ s.re) (hM : ‖s‖ ≤ M) (k : ℕ) :
    ‖hurwitzPair a b (k + 1) s‖ ≤ (M * (b - a)) * (↑(k + 1) : ℝ) ^ (-ε - 1) := by
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hb' : 0 ≤ b - a := sub_nonneg.mpr hab
  unfold hurwitzPair
  calc
    _ ≤ ‖s‖ * ((↑(k + 1) : ℝ) + a) ^ (-s.re - 1) *
        (((↑(k + 1) : ℝ) + b) - ((↑(k + 1) : ℝ) + a)) :=
      cpow_sub_bound (by positivity) (by linarith) (hε.trans_le hs)
    _ ≤ M * ((↑(k + 1) : ℝ) + a) ^ (-s.re - 1) * (b - a) := by
      rw [show ((↑(k+1) : ℝ) + b) - ((↑(k+1) : ℝ) + a) = b - a by ring]
      gcongr
    _ ≤ M * (↑(k + 1) : ℝ) ^ (-ε - 1) * (b - a) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans hM)) hb'
      exact (Real.rpow_le_rpow_of_nonpos hk' (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
    _ = _ := by ring

private theorem hurwitzPair_majorant_summable (c ε : ℝ) (hε : 0 < ε) :
    Summable (fun k : ℕ => c * (↑(k + 1) : ℝ) ^ (-ε - 1)) :=
  ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))).mul_left c

private theorem hurwitzPair_absSummable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hs : 0 < s.re) : Summable (fun k => ‖hurwitzPair a b k s‖) := by
  apply (summable_nat_add_iff 1).1
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (hurwitzPair_bound ha hab hs s le_rfl le_rfl)
    (hurwitzPair_majorant_summable _ _ hs)

private theorem hurwitzPair_entire (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    Differentiable ℂ (hurwitzPair a b k) := by
  unfold hurwitzPair
  have ha' : (0 : ℝ) < (k : ℝ) + a := by positivity
  have hb' : (0 : ℝ) < (k : ℝ) + b := by linarith
  exact (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha'.ne'))).sub
    (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hb'.ne')))

private theorem hurwitzPair_differentiableOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    DifferentiableOn ℂ (fun s => ∑' k, hurwitzPair a b k s) {s : ℂ | 0 < s.re} := by
  intro z hz
  change 0 < z.re at hz
  let ε := z.re / 2
  let M := ‖z‖ + 1
  let U := {s : ℂ | ε < s.re} ∩ {s : ℂ | ‖s‖ < M}
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := by
    change ε < z.re ∧ ‖z‖ < M
    dsimp [ε, M]
    constructor <;> linarith
  have hUpos (s : ℂ) (hs : s ∈ U) : 0 < s.re := hε.trans hs.1
  have hd : DifferentiableOn ℂ (fun s => ∑' k : ℕ, hurwitzPair a b (k + 1) s) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (hurwitzPair_majorant_summable (M * (b - a)) ε hε)
      (fun k => (hurwitzPair_entire a b ha hab (k + 1)).differentiableOn) hU
      (fun k s hs => hurwitzPair_bound ha hab hε s hs.1.le hs.2.le k)
  have heq : (fun s => hurwitzPair a b 0 s + ∑' k : ℕ, hurwitzPair a b (k + 1) s) =ᶠ[𝓝 z]
      (fun s => ∑' k, hurwitzPair a b k s) := by
    filter_upwards [hU.mem_nhds hzU] with s hs
    exact ((hurwitzPair_absSummable ha hab (hUpos s hs)).of_norm.tsum_eq_zero_add).symm
  exact (((hurwitzPair_entire a b ha hab 0).differentiableAt.add
    (hd.differentiableAt (hU.mem_nhds hzU))).congr_of_eventuallyEq heq.symm).differentiableWithinAt

private theorem hurwitzPair_identity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (b : UnitAddCircle) s = ∑' k, hurwitzPair a b k s := by
  let U := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hA : AnalyticOnNhd ℂ (fun s =>
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (b : UnitAddCircle) s) U :=
    (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _).differentiableOn.analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (fun s => ∑' k, hurwitzPair a b k s) U :=
    (hurwitzPair_differentiableOn ha hab).analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hbig : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  refine (hA.eqOn_of_preconnected_of_eventuallyEq hB hpre h2 ?_) (show s ∈ U from hs)
  filter_upwards [hbig] with z hz
  have ha' : a ∈ Set.Icc 0 1 := ⟨ha.le, hab.trans hb⟩
  have hb' : b ∈ Set.Icc 0 1 := ⟨ha.le.trans hab, hb⟩
  have hsa := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha' hz
  have hsb := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hb' hz
  simpa only [hurwitzPair, Complex.ofReal_add, Complex.ofReal_natCast, Complex.cpow_neg, one_div] using
    (hsa.sub hsb).tsum_eq.symm

private def realPair (d a b t : ℝ) : ℝ :=
  (Real.sqrt (d * t + a))⁻¹ - (Real.sqrt (d * t + b))⁻¹

private def pairPrimitive (d a b t : ℝ) : ℝ :=
  (2 / d) * (Real.sqrt (d * t + a) - Real.sqrt (d * t + b))

private theorem pair_sqrt_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
  apply (eq_div_iff (by positivity)).2
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

private theorem realPair_eq_div {d a b t : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    realPair d a b t = (b - a) /
      (Real.sqrt (d*t+a) * Real.sqrt (d*t+b) *
        (Real.sqrt (d*t+a) + Real.sqrt (d*t+b))) := by
  have hX : 0 < d*t+a := by positivity
  have hY : 0 < d*t+b := by linarith
  have hX' : 0 < Real.sqrt (d*t+a) := Real.sqrt_pos_of_pos hX
  have hY' : 0 < Real.sqrt (d*t+b) := Real.sqrt_pos_of_pos hY
  have hS := pair_sqrt_sub hY hX
  unfold realPair
  calc
    _ = (Real.sqrt (d*t+b) - Real.sqrt (d*t+a)) /
        (Real.sqrt (d*t+a) * Real.sqrt (d*t+b)) := by
      field_simp
    _ = _ := by rw [hS, div_div]; ring_nf

private theorem realPair_nonneg {d a b t : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (ht : 0 ≤ t) : 0 ≤ realPair d a b t := by
  rw [realPair_eq_div hd ha hab ht]
  have hb : 0 < b := ha.trans_le hab
  exact div_nonneg (sub_nonneg.mpr hab) (by positivity)

private theorem realPair_antitone {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b) :
    AntitoneOn (realPair d a b) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hb : 0 < b := ha.trans_le hab
  rw [realPair_eq_div hd ha hab hy, realPair_eq_div hd ha hab hx]
  have hxa : Real.sqrt (d * x + a) ≤ Real.sqrt (d * y + a) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hxb : Real.sqrt (d * x + b) ≤ Real.sqrt (d * y + b) :=
    Real.sqrt_le_sqrt (by gcongr)
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) (by gcongr)

private theorem pairPrimitive_deriv {d a b t : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    HasDerivAt (pairPrimitive d a b) (realPair d a b t) t := by
  have hX : 0 < d*t+a := by positivity
  have hY : 0 < d*t+b := by linarith
  have hX' : 0 < Real.sqrt (d*t+a) := Real.sqrt_pos_of_pos hX
  have hY' : 0 < Real.sqrt (d*t+b) := Real.sqrt_pos_of_pos hY
  have h1 : HasDerivAt (fun t => Real.sqrt (d*t+a)) (d / (2 * Real.sqrt (d*t+a))) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul d).add_const a).sqrt hX.ne'
  have h2 : HasDerivAt (fun t => Real.sqrt (d*t+b)) (d / (2 * Real.sqrt (d*t+b))) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul d).add_const b).sqrt hY.ne'
  have heq : (2/d)*(d/(2*Real.sqrt (d*t+a))-d/(2*Real.sqrt (d*t+b))) =
      realPair d a b t := by
    unfold realPair
    field_simp
  rw [← heq]
  exact (h1.sub h2).const_mul _

private theorem pairPrimitive_tendsto {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (pairPrimitive d a b) atTop (𝓝 0) := by
  have hz (c : ℝ) : Tendsto (fun t : ℝ => Real.sqrt (d*t+c)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop c (tendsto_id.const_mul_atTop hd))
  have hden : Tendsto (fun t : ℝ => Real.sqrt (d*t+a) + Real.sqrt (d*t+b)) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hz a)
  have hout : Tendsto (fun t : ℝ =>
      (2/d) * ((a-b) / (Real.sqrt (d*t+a) + Real.sqrt (d*t+b)))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a-b)).div_atTop hden).const_mul (2/d)
  apply hout.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold pairPrimitive
  congr 1
  have hb : 0 < b := ha.trans_le hab
  rw [pair_sqrt_sub (by positivity : 0 < d*t+a) (by positivity : 0 < d*t+b)]
  congr 1
  ring

private theorem realPair_tail {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (hsum : Summable (fun k : ℕ => realPair d a b k)) (K : ℕ) :
    |(∑' k : ℕ, realPair d a b k) -
       ((∑ k ∈ Finset.range K, realPair d a b k) - pairPrimitive d a b K)| ≤
       realPair d a b K := by
  let f := realPair d a b
  let P := pairPrimitive d a b
  have hn (t : ℝ) (ht : t ∈ Set.Ioi (K : ℝ)) : 0 ≤ f t :=
    realPair_nonneg hd ha hab ((Nat.cast_nonneg K).trans ht.le)
  have hf' (t : ℝ) (ht : t ∈ Set.Ici (K : ℝ)) : HasDerivAt P (f t) t :=
    pairPrimitive_deriv hd ha hab ((Nat.cast_nonneg K).trans ht)
  have hi := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hf' hn (pairPrimitive_tendsto hd ha hab)
  have hcalc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hf' hn (pairPrimitive_tendsto hd ha hab)
  rw [zero_sub] at hcalc
  have hanti : AntitoneOn f (Set.Ici (K : ℝ)) :=
    (realPair_antitone hd ha hab).mono (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg K))
  have hs' : Summable (fun k : ℕ => f ((k+K : ℕ) : ℝ)) := (summable_nat_add_iff K).2 hsum
  have hL := hanti.integral_le_tsum_comp_add K hsum hn
  have hU := hanti.tsum_comp_add_le_integral K hi hn
  have hS := hs'.tsum_eq_zero_add
  change |(∑' k : ℕ, f k) - ((∑ k ∈ Finset.range K, f k) - P K)| ≤ f K
  rw [← hsum.sum_add_tsum_nat_add K]
  rw [hcalc] at hL hU
  rw [abs_of_nonneg (by linarith [hL])]
  simp only [Nat.zero_add, Nat.add_right_comm _ 1 K] at hS
  linarith

private theorem cpow_half_inv {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt x)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, Complex.ofReal_inv, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

private theorem hurwitzPair_scaled {d a b : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ d) :
    (d : ℂ) ^ (-(1/2 : ℂ)) *
      (HurwitzZeta.hurwitzZeta (((a/d : ℝ)) : UnitAddCircle) (1/2 : ℂ) -
        HurwitzZeta.hurwitzZeta (((b/d : ℝ)) : UnitAddCircle) (1/2 : ℂ)) =
      (↑(∑' k : ℕ, realPair d a b k) : ℂ) ∧
    Summable (fun k : ℕ => realPair d a b k) := by
  let s : ℂ := 1 / 2
  have hS : 0 < s.re := by norm_num [s]
  have ha' := div_pos ha hd
  have hab' := div_le_div_of_nonneg_right hab hd.le
  have hb' := (div_le_one hd).2 hb
  have hterm (k : ℕ) (c : ℝ) (hc : 0 < c) :
      (d : ℂ) ^ (-s) * (((k : ℝ) + c/d : ℝ) : ℂ) ^ (-s) =
        (↑((Real.sqrt (d*(k : ℝ)+c))⁻¹) : ℂ) := by
    rw [← Complex.mul_cpow_ofReal_nonneg hd.le (by positivity)]
    have hprod : d*((k : ℝ)+c/d) = d*(k : ℝ)+c := by field_simp
    rw [← Complex.ofReal_mul, hprod]
    exact cpow_half_inv (by positivity)
  have hscaled (k : ℕ) : (d : ℂ) ^ (-s) * hurwitzPair (a/d) (b/d) k s =
      (realPair d a b k : ℂ) := by
    rw [hurwitzPair, mul_sub, hterm k a ha, hterm k b (ha.trans_le hab),
      ← Complex.ofReal_sub]
    rfl
  have hsum := ((hurwitzPair_absSummable ha' hab' hS).of_norm).mul_left ((d : ℂ) ^ (-s))
  simp_rw [hscaled] at hsum
  refine ⟨?_, Complex.summable_ofReal.mp hsum⟩
  change _ * (HurwitzZeta.hurwitzZeta (((a / d : ℝ)) : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (((b / d : ℝ)) : UnitAddCircle) s) = _
  rw [hurwitzPair_identity ha' hab' hb' hS, ← tsum_mul_left, Complex.ofReal_tsum]
  exact tsum_congr hscaled

private def lowerResidues (d : ℕ) : Finset ℕ :=
  (Finset.Ico 1 d).filter (fun a => 2*a < d)

private def lowerClasses (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  Finset.univ.filter (fun a => 0 < a.val ∧ 2*a.val < d)

private theorem odd_character_neg {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hodd : χ (-1) = -1) (x : ZMod d) : χ (-x) = -χ x := by
  rw [← neg_one_mul x, map_mul, hodd, neg_one_mul]

private theorem sum_odd_pairs {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hodd : χ (-1) = -1) (F : ZMod d → ℂ) :
    (∑ j : ZMod d, χ j * F j) =
      ∑ a ∈ lowerResidues d, χ (a : ZMod d) * (F (a : ZMod d) - F (-(a : ZMod d))) := by
  classical
  let S := lowerClasses d
  let R := S.image (Neg.neg : ZMod d → ZMod d)
  have hS (a : ZMod d) : a ∈ S ↔ 0 < a.val ∧ 2*a.val < d := by
    simp [S, lowerClasses]
  have hneg (a : ZMod d) (ha : a ≠ 0) : (-a).val = d - a.val := by
    let _ : NeZero a := ⟨ha⟩
    exact ZMod.val_neg_of_ne_zero a
  have hne (a : ZMod d) (ha : 0 < a.val) : a ≠ 0 :=
    fun he => by simp [he] at ha
  have hdis : Disjoint S R := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hjR
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hjR
    have hm := (hS x).mp hx
    have hm' := (hS (-x)).mp hj
    rw [hneg x (hne x hm.1)] at hm'
    omega
  have hfixed (j : ZMod d) (hj : j ∉ S ∪ R) : -j = j := by
    by_cases hj0 : j = 0
    · simp [hj0]
    have hval : 0 < j.val := ZMod.val_pos.mpr hj0
    have hf : ¬ j ∈ S := fun h => hj (Finset.mem_union_left _ h)
    have hf' : ¬ -j ∈ S := fun h => hj (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-j,h,neg_neg j⟩))
    have hnegval := hneg j hj0
    have hval_lt := j.val_lt
    have h₂ : d ≤ 2*j.val := by
      by_contra! h
      exact hf ((hS j).mpr ⟨hval,h⟩)
    have h₂' : d ≤ 2*(d - j.val) := by
      by_contra! h
      exact hf' ((hS (-j)).mpr ⟨by omega,by omega⟩)
    exact ZMod.val_injective d (by omega)
  have hsumR : (∑ j ∈ R, χ j * F j) = ∑ j ∈ S, χ (-j) * F (-j) := by
    unfold R
    rw [Finset.sum_image]
    exact fun x _ y _ he => neg_injective he
  calc
    _ = ∑ j ∈ S ∪ R, χ j * F j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hh := odd_character_neg χ hodd j
      rw [hfixed j hj] at hh
      have hz : χ j = 0 := by linear_combination hh / 2
      rw [hz, zero_mul]
    _ = ∑ j ∈ S, χ j * (F j - F (-j)) := by
      rw [Finset.sum_union hdis, hsumR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [odd_character_neg χ hodd j]
      ring
    _ = _ := by
      apply Finset.sum_bij (fun j _ => j.val)
      · intro j hj
        rcases (hS j).mp hj with ⟨hpos, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, j.val_lt⟩, hlt⟩
      · intro j _ k _ heq
        exact ZMod.val_injective d heq
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨hr, hlt⟩
        rcases Finset.mem_Ico.mp hr with ⟨hpos, hlt'⟩
        refine ⟨(a : ZMod d), (hS _).mpr ?_, ZMod.val_natCast_of_lt hlt'⟩
        rw [ZMod.val_natCast_of_lt hlt']
        exact ⟨hpos, hlt⟩
      · intro j _
        rw [ZMod.natCast_zmod_val]

private theorem odd_lfunction_series {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hodd : χ (-1) = -1) :
    DirichletCharacter.LFunction χ (1/2 : ℂ) =
      ∑ a ∈ lowerResidues d, χ (a : ZMod d) *
        (↑(∑' k : ℕ, realPair d a (d-a : ℕ) k) : ℂ) := by
  unfold DirichletCharacter.LFunction ZMod.LFunction
  rw [sum_odd_pairs χ hodd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rcases Finset.mem_filter.mp ha with ⟨haI, hlt⟩
  rcases Finset.mem_Ico.mp haI with ⟨ha0, had⟩
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha0
  have hdR : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hdif : (d-a : ℕ) ≤ d := Nat.sub_le ..
  have hle : a ≤ d-a := by omega
  have haval := ZMod.val_natCast_of_lt (n := d) had
  have hane : (a : ZMod d) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at haval
    omega
  let _ : NeZero (a : ZMod d) := ⟨hane⟩
  rw [ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, ZMod.val_neg_of_ne_zero, haval]
  rw [← mul_left_comm]
  congr 1
  exact (hurwitzPair_scaled hdR haR (by exact_mod_cast hle) (by exact_mod_cast hdif)).1

private theorem odd_lfunction_error {d : ℕ} [NeZero d] (K : ℕ)
    (χ : DirichletCharacter ℂ d) (hodd : χ (-1) = -1) :
    ‖DirichletCharacter.LFunction χ (1/2 : ℂ) -
      ∑ a ∈ lowerResidues d, χ (a : ZMod d) *
        (↑((∑ k ∈ Finset.range K, realPair d a (d-a : ℕ) k) -
          pairPrimitive d a (d-a : ℕ) K) : ℂ)‖ ≤
      ∑ a ∈ lowerResidues d, realPair d a (d-a : ℕ) K := by
  rw [odd_lfunction_series χ hodd, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨haI, hlt⟩
  rcases Finset.mem_Ico.mp haI with ⟨ha0, had⟩
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha0
  have hdR : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hdif : (d-a : ℕ) ≤ d := Nat.sub_le ..
  have hle : a ≤ d-a := by omega
  have hsum := (hurwitzPair_scaled (b := ((d-a : ℕ) : ℝ)) hdR haR (by exact_mod_cast hle) (by exact_mod_cast hdif)).2
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans
    (realPair_tail hdR haR (by exact_mod_cast hle) hsum K)

end
end Conjectures.Goldbach.OddCenterPaired

theorem Conjectures.Goldbach.AlpogeOddCenterPairedEnclosure : (by
  classical
  exact
    let residues : ℕ → Finset ℕ := fun d =>
      (Finset.Ico 1 d).filter (fun a => 2*a < d)
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    let approximation : (d : ℕ) → ℕ → DirichletCharacter ℂ d → ℂ := fun d K χ =>
      ∑ a ∈ residues d, χ (a : ZMod d) *
        (((∑ k ∈ Finset.range K, delta d k a) + correction d K a : ℝ) : ℂ)
    let radius : ℕ → ℕ → ℝ := fun d K =>
      ∑ a ∈ residues d, delta d K a
    ∀ d K : ℕ, 0 < K → ∀ inst : NeZero d, ∀ χ : DirichletCharacter ℂ d,
      χ (-1 : ZMod d) = -1 →
      ‖@DirichletCharacter.LFunction d inst χ (1/2 : ℂ) - approximation d K χ‖ ≤ radius d K) := by
  classical
  dsimp only
  intro d K _ inst χ hodd
  let _ : NeZero d := inst
  open Conjectures.Goldbach.OddCenterPaired in
    simpa only [lowerResidues, realPair, pairPrimitive, Nat.cast_add, Nat.cast_mul,
      mul_comm (d : ℝ), sub_eq_add_neg, ← mul_neg, neg_add, neg_neg, add_comm]
      using odd_lfunction_error K χ hodd

end

open Filter Topology

private theorem posTable_invSqrt (d b : ℕ) (hd : 0 < d) :
    Tendsto (fun k : ℕ => (Real.sqrt ((k*d+b : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => k*d+b) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => k) _ tendsto_id
    intro k
    have hk := Nat.mul_le_mul_left k (show 1 ≤ d from hd)
    simpa using (le_trans hk (Nat.le_add_right (k*d) b))
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp h))

private theorem posTable_radius (d : ℕ) (hd : 0 < d) (s : Finset ℕ) :
    Tendsto (fun k : ℕ => ∑ a ∈ s, ((Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ -
      (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹)) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum s (fun a _ =>
    (posTable_invSqrt d a hd).sub (posTable_invSqrt d (d-a) hd))

private theorem posTable_separate {z : ℂ} (hz : z ≠ 0) (A : ℕ → ℂ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hA : ∀ k : ℕ, 0 < k → ‖z - A k‖ ≤ r k) :
    ∃ k : ℕ, 0 < k ∧ r k < ‖A k‖ := by
  have hsmall := hr.eventually (gt_mem_nhds (show 0 < ‖z‖ / 2 by positivity))
  obtain ⟨k, hk, hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and hsmall).exists
  refine ⟨k, hk, ?_⟩
  have he := hA k hk
  have ht := norm_sub_norm_le z (A k)
  change r k < ‖z‖ / 2 at hs
  linarith


theorem Conjectures.Goldbach.AlpogeOddCenterFiniteTable64Pos : (by
  classical
  exact
    let residues : ℕ → Finset ℕ := fun d =>
      (Finset.Ico 1 d).filter (fun a => 2*a < d)
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    let approximation : (d : ℕ) → ℕ → DirichletCharacter ℂ d → ℂ := fun d K χ =>
      ∑ a ∈ residues d, χ (a : ZMod d) *
        (((∑ k ∈ Finset.range K, delta d k a) + correction d K a : ℝ) : ℂ)
    let radius : ℕ → ℕ → ℝ := fun d K =>
      ∑ a ∈ residues d, delta d K a
    ∀ d : ℕ, 0 < d → d ≤ 64 → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 →
      ∃ K : ℕ, 0 < K ∧ radius d K < ‖approximation d K χ‖) := by
  classical
  dsimp only
  intro d hd hd64 χ hprim hodd
  let inst : NeZero d := ⟨Nat.ne_of_gt hd⟩
  apply posTable_separate (Conjectures.Goldbach.AlpogeSmallOddCenterNonvanishing d hd64 inst χ hprim hodd)
  · exact posTable_radius d hd _
  · intro k hk
    exact Conjectures.Goldbach.AlpogeOddCenterPairedEnclosure d k hk inst χ hodd
