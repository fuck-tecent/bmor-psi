import Conjectures.Erdos.P82.Part002

section SourceRoundTails
namespace Bounty.Regular82.Round82
open Real Matrix82 Bounty.Regular82.Convexity MeasureTheory Metric Set
noncomputable section
variable {t q m n : ℕ} {B r : ℝ} (Z : Fin t → Fin q → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem beta_pos (h : Scale t q m n B r) : 0 < beta q n := by
  have hq := h.qpos
  have hn : 0 < n := by have := h.large; omega
  unfold beta
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem measure_good (h : Scale t q m n B r)
    (hz : ∀ i j, |Z i j| ≤ 1)
    (hv : Strong r (beta q n) (potential Z n)) :
    7/8 * mass r (potential Z n) ≤
      ∫ x in ball 0 r ∩ {x | G Z x = 0}, exp (-potential Z n x) := by
  let V := potential Z n
  let w := fun x => exp (-V x)
  let S := {x | G Z x = 0}
  let T := fun j => {x : Space t | 1/32 < |form Z x j|}
  have hs : MeasurableSet S := (isClosed_eq (G_cont Z) continuous_const).measurableSet
  have ht (j : Fin q) : MeasurableSet (T j) :=
    (isOpen_lt continuous_const (form_cont Z j).abs).measurableSet
  have hc := potential_continuous Z n
  have hi : Integrable w (volume.restrict (ball 0 r)) := integrable_ball
    (show Continuous (fun x => exp (-potential Z n x)) by fun_prop) _
  have hn (j : Fin q) (x : Space t) : 0 ≤ (T j).indicator w x :=
    Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hp (x : Space t) : w x ≤ S.indicator w x + ∑ j, (T j).indicator w x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hn j x))
    rw [Set.indicator_of_notMem hx, zero_add]
    change ¬ G Z x = 0 at hx
    rw [G_zero] at hx
    push Not at hx
    obtain ⟨j,hj⟩ := hx
    have he := Finset.single_le_sum (s := Finset.univ)
      (f := fun k => (T k).indicator w x) (fun k _ => hn k x) (Finset.mem_univ j)
    rwa [Set.indicator_of_mem (show x ∈ T j from hj)] at he
  have ht' (j : Fin q) (_ : j ∈ Finset.univ) :
      Integrable ((T j).indicator w) (volume.restrict (ball 0 r)) := hi.indicator (ht j)
  have he := integral_mono hi ((hi.indicator hs).add (integrable_finsetSum _ ht')) hp
  simp only [Pi.add_apply] at he
  rw [integral_add (hi.indicator hs) (integrable_finsetSum _ ht'), setIntegral_indicator hs,
    integral_finsetSum _ ht'] at he
  have hf (j : Fin q) :
      (∫ x in ball 0 r, (T j).indicator w x) ≤
        2 * mass r V * exp (-beta q n * (1/32)^2 / (4*t)) := by
    rw [setIntegral_indicator (ht j)]
    exact form_concentration Z n h.rpos (beta_pos h) h.tpos (by norm_num) hv j
      (fun i => by exact_mod_cast hz i j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm := mul_le_mul_of_nonneg_right h.tail (mass_pos h.rpos hc).le
  change mass r V ≤ _ at he
  change 7/8 * mass r V ≤ ∫ x in ball 0 r ∩ S, w x
  have hh : (q:ℝ)*2*exp (-beta q n * (1/32)^2 / (4*t)) * mass r V ≤
      1/8 * mass r V := hm
  linarith only [hh, hsum, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outer_bound {x : Fin q → ℝ} (hx : ∀ j, |x j| ≤ 1) (h : Scale t q m n B r)
    (hann : ∀ x : Fin t → ℝ, (∀ i, |x i| ≤ 1/2) → 1/64 ≤ ∑ i, (x i)^2 →
      (q:ℝ)/20000 ≤ ∑ j, (td (form Z x j))^2)
    (v : Space t) (hv : v ∈ box (Fin t) (1/2) \ ball 0 r) :
    ‖F Z x n v‖ ≤ exp (-4*n*((q:ℝ)/20000)*r^2) := by
  have hd := torus_scale Z (by positivity : (0:ℝ) ≤ q/20000) hann v (box_mem.mp hv.1)
  have hr : r ≤ ‖v‖ := le_of_not_gt (fun e => hv.2 (mem_ball_zero_iff.mpr e))
  have hl : r^2 ≤ min 1 (∑ i, (v i)^2) := by
    rw [← coord_sq_sum]
    exact le_min (pow_le_one₀ h.rpos.le (by linarith [h.rle]))
      (pow_le_pow_left₀ h.rpos.le hr _)
  apply (F_bound Z hx h.large v).trans
  rw [Real.exp_le_exp, mul_assoc (-4 * (n:ℝ)) ((q:ℝ)/20000)]
  exact mul_le_mul_of_nonpos_left
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hd) (by simp)
end
end Bounty.Regular82.Round82
end SourceRoundTails
section SourceRoundRadius
namespace Bounty.Regular82.Round82
open Real Matrix82 Bounty.Regular82.Convexity
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rho : ℝ := 1 / (256 * exp 2) / 17500
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rho_pos : 0 < rho := by unfold rho; positivity
variable {t q m n : ℕ} {b r : ℝ} {Z : Fin t → Fin q → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_lip (hb : 0 ≤ b)
    (hr : 32*(momentConstant+1)*exp (-b)+(32*b+2)*2048*opConstant*r^2 ≤ rho)
    (hZ : Good b Z) : Lip r (√(rho*q)) (G Z) := by
  have hrho := rho_pos
  have hc := opConstant_pos
  apply G_lip Z (by positivity : (0:ℝ) ≤ opConstant * q)
    (sqrt_nonneg _) (by simpa using hZ.upper)
  intro s hs v
  have hl := hZ.restricted s v
  rw [Fintype.card_fin] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq_sqrt (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 32*b+2)
  have h2 := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg q)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_fraction (h : Scale t q m n opConstant r) :
    (196 * (n:ℝ) * π^2) * (√(rho*q))^2 / beta q n = 1 / (256 * exp 2) := by
  have hn : 0 < n := by have := h.large; omega
  have hq := h.qpos
  have hr := rho_pos
  rw [sq_sqrt (by positivity)]
  unfold rho beta
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_small : 1 / (256 * exp 2) ≤ 1/16 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [add_one_le_exp 2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_budget : 1 + 64 * exp 2 * (1 / (256 * exp 2)) = 5/4 := by
  field_simp
  ring
end
end Bounty.Regular82.Round82
end SourceRoundRadius
section SourceConvexMajorant
namespace Bounty.Regular82.Convexity
open Real Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_error (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_floor_bound {z : ℝ} {i : ℕ}
    (hi : (i : ℝ) ≤ z / 2) (hu : z/2 < i+1) :
    exp (z^2/8) ≤ exp 2 * ((1/2 : ℝ)^i * exp (-(i:ℝ)^2) * exp (i*z)) := by
  have hz : z^2/8 ≤ 2 + (-(i:ℝ) + -(i:ℝ)^2 + i*z) := by
    have e := pow_le_pow_left₀ (sub_nonneg.2 hi) (show z/2-i ≤ 1 by linarith) 2
    nlinarith only [e, hi, sq_nonneg (z-2)]
  have hpow : exp (-(i:ℝ)) ≤ (1/2 : ℝ)^i := by
    rw [exp_neg, one_div, inv_pow, inv_le_inv₀ (exp_pos _) (by positivity)]
    simpa only [← exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) exp_one_gt_two.le i
  refine (exp_le_exp.2 hz).trans ?_
  rw [exp_add, exp_add, exp_add]
  gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem square_majorant {δ z : ℝ} {N : ℕ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1/16) (hz : 0 ≤ z) (hN : ⌊z/2⌋₊ < N) :
    exp (δ * z^2) ≤ 1 + 16 * δ * exp 2 *
      ∑ i ∈ range N, (1/2 : ℝ)^i * exp (-(i:ℝ)^2) * exp (i*z) := by
  rw [← sub_le_iff_le_add']
  have hx : z ^ 2 ≤ 16 * exp (z^2/16) := by linarith [add_one_le_exp (z^2/16)]
  have hy := exp_floor_bound (Nat.floor_le (show 0 ≤ z/2 by positivity))
    (Nat.lt_floor_add_one (z/2))
  calc
    exp (δ * z ^ 2) - 1 ≤ (δ * z^2) * exp (δ*z^2) := exp_error _
    _ ≤ (δ * (16 * exp (z^2/16))) * exp (z^2/16) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hx hd) _ (exp_pos _).le (by positivity)
      exact exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg z)])
    _ = 16 * δ * exp (z^2/8) := by
      rw [show z^2/8 = z^2/16 + z^2/16 by ring, exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (16 * δ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hy.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      exact single_le_sum (f := fun i : ℕ => (1/2 : ℝ)^i * exp (-(i:ℝ)^2) * exp (i*z))
        (fun _ _ => by positivity) (mem_range.2 hN)
end
end Bounty.Regular82.Convexity
end SourceConvexMajorant
section SourceConvexSquare
namespace Bounty.Regular82.Convexity
open Real Set Metric MeasureTheory Finset
open scoped Classical
noncomputable section
variable {t : ℕ} {V g : Space t → ℝ} {r R β K : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lower_tilt_zero (hV : Continuous V) (hg : Continuous g) (r s : ℝ) :
    (∫ x in ball 0 r ∩ {x | g x = 0}, exp (-V x)) ≤ tilt r V g s := by
  let S := ball 0 r ∩ {x | g x = 0}
  have hm : MeasurableSet S := measurableSet_ball.inter
    ((isClosed_eq hg continuous_const).measurableSet)
  refine le_trans ?_ (setIntegral_mono_set (integral_tilt hV hg r s)
    (Filter.Eventually.of_forall (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le))
    (Filter.Eventually.of_forall (fun _ hx => (show _ ∈ S from hx).1)))
  apply le_of_eq
  apply setIntegral_congr_fun hm
  intro x hx
  simp only [show g x = 0 from hx.2, mul_zero, exp_zero, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_of_zero (hr : 0 < r) (hb : 0 < β) (hV : Continuous V) (hg : Continuous g)
    (hv : Strong r β V) (hl : Lip r R g)
    (hz : mass r V / 2 ≤ ∫ x in ball 0 r ∩ {x | g x = 0}, exp (-V x)) (s : ℝ) :
    tilt r V g s ≤ 2 * mass r V * exp (s^2 * R^2 / β) := by
  apply le_of_mul_le_mul_right _ (half_pos (mass_pos hr hV))
  refine (mul_le_mul_of_nonneg_left (hz.trans (lower_tilt_zero hV hg r (-s)))
    (tilt_nonneg _ _ _ _)).trans ?_
  refine (tilt_pair hr hb hV hg hv hl s).trans_eq ?_
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeff (i : ℕ) := (1/2:ℝ)^i * exp (-(i:ℝ)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mix_bound {c : ℝ} (hr : 0 < r) (hV : Continuous V)
    (hn : ∀ i : ℕ, tilt r V g (i * c) ≤ 2 * mass r V * exp ((i:ℝ)^2)) (N : ℕ) :
    ∑ i ∈ range N, coeff i * tilt r V g (i * c) ≤ 4 * mass r V := by
  calc
    _ ≤ ∑ i ∈ range N, ((1/2:ℝ)^i * (2 * mass r V)) := by
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_left (hn i) (show 0 ≤ coeff i by unfold coeff; positivity)).trans_eq ?_
      unfold coeff
      rw [exp_neg]
      field_simp
    _ ≤ _ := by
      rw [← sum_mul]
      have hh := mul_le_mul_of_nonneg_right (sum_geometric_two_le N)
        (mul_nonneg zero_le_two (mass_pos hr hV).le)
      exact hh.trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mix_integral {c : ℝ} (hr : 0 < r) (hV : Continuous V) (hg : Continuous g)
    (hn : ∀ i : ℕ, tilt r V g (i * c) ≤ 2 * mass r V * exp ((i:ℝ)^2))
    {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/16) (hp : ∀ x ∈ ball 0 r, 0 ≤ c * g x) :
    (∫ x in ball 0 r, exp (-V x) * exp (δ * (c * g x)^2)) ≤
      mass r V * (1 + 64 * exp 2 * δ) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space t) r).bddAbove_image
    (f := fun x => c * g x / 2) (by fun_prop)
  let N := ⌊M⌋₊ + 1
  let B (i : ℕ) (x : Space t) := coeff i * (exp (-V x) * exp ((i*c) * g x))
  let D := 16 * δ * exp 2
  have hb (i : ℕ) : Continuous (B i) := by unfold B; fun_prop
  have hc : Continuous (fun x => exp (-V x) + D * ∑ i ∈ range N, B i x) := by
    exact (show Continuous (fun x => exp (-V x)) by fun_prop).add
      (continuous_const.mul (show Continuous (fun x => ∑ i ∈ range N, B i x) from
        continuous_finsetSum (range N) (fun i _ => hb i)))
  calc
    _ ≤ ∫ x in ball 0 r, exp (-V x) + D * ∑ i ∈ range N, B i x := by
      apply setIntegral_mono_on (integrable_ball (by fun_prop) _) (integrable_ball hc _)
        measurableSet_ball
      intro x hx
      have hxN : ⌊c * g x / 2⌋₊ < N :=
        Nat.lt_succ_of_le (Nat.floor_mono (hM (mem_image_of_mem _ (ball_subset_closedBall hx))))
      have hx' := square_majorant hd hu (hp x hx) hxN
      refine (mul_le_mul_of_nonneg_left hx' (exp_pos _).le).trans_eq ?_
      rw [mul_add, mul_one, mul_left_comm, mul_sum]
      congr 2
      apply sum_congr rfl
      intro i _
      unfold B coeff
      rw [mul_assoc (i:ℝ)]
      ring
    _ = mass r V + D * ∑ i ∈ range N, coeff i * tilt r V g (i * c) := by
      have hs : Continuous (fun x => ∑ i ∈ range N, B i x) :=
        continuous_finsetSum _ (fun i _ => hb i)
      rw [integral_add (integrable_ball (by fun_prop) _) (integrable_ball (by fun_prop) _),
        integral_const_mul, integral_finsetSum _ (fun i _ => integrable_ball (hb i) _)]
      simp only [B, integral_const_mul, tilt, mass]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (mix_bound hr hV hn N) (show 0 ≤ D by
        unfold D; positivity)
      unfold D at h ⊢
      linarith only [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_square (hr : 0 < r) (hb : 0 < β) (hR : 0 < R)
    (hV : Continuous V) (hg : Continuous g) (hv : Strong r β V) (hl : Lip r R g)
    (hp : ∀ x ∈ ball 0 r, 0 ≤ g x)
    (hz : mass r V / 2 ≤ ∫ x in ball 0 r ∩ {x | g x = 0}, exp (-V x))
    (hK : 0 ≤ K) (hsmall : K * R ^ 2 / β ≤ 1/16) :
    (∫ x in ball 0 r, exp (-V x) * exp (K * g x ^ 2)) ≤
      mass r V * (1 + 64 * exp 2 * (K * R ^ 2 / β)) := by
  let c := √β / R
  have hc : c ^ 2 = β / R^2 := by unfold c; rw [div_pow, sq_sqrt hb.le]
  have hn (i : ℕ) : tilt r V g (i * c) ≤ 2 * mass r V * exp ((i:ℝ)^2) := by
    have e : ((i:ℝ) * c)^2 * R^2 / β = (i:ℝ)^2 := by
      rw [mul_pow, hc]
      field_simp
    simpa only [e] using tilt_of_zero hr hb hV hg hv hl hz (i*c)
  have he (x : Space t) : K * R^2 / β * (c * g x)^2 = K * g x^2 := by
    rw [mul_pow, hc]
    field_simp
  have h := mix_integral hr hV hg hn (by positivity) hsmall
    (fun x hx => mul_nonneg (show 0 ≤ c by unfold c; positivity) (hp x hx))
  simp_rw [he] at h
  exact h
end
end Bounty.Regular82.Convexity
end SourceConvexSquare
section SourceRoundMain
namespace Bounty.Regular82.Round82
open Real Matrix82 Bounty.Regular82.Convexity MeasureTheory Metric
noncomputable section
variable {t q m n : ℕ} {b r : ℝ} {Z : Fin t → Fin q → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outer_margin (h : Scale t q m n opConstant r) (hZ : Good b Z) :
    exp (-4*n*((q:ℝ)/20000)*r^2) ≤ mass r (potential Z n) / 4 := by
  have hc := opConstant_pos
  have hq := h.qpos
  apply h.outer.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [show (2:ℝ)/q = 2*(1/(q:ℝ)) by ring]
  apply mass_box h.rpos (potential_continuous Z n) (by positivity) h.cube
  intro v hv
  have hsum : ∑ i, (v i)^2 ≤ (t:ℝ) * (1/(q:ℝ))^2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (box_mem.mp hv i) 2)
    simpa using hh
  have hop := hZ.upper v
  rw [Fintype.card_fin] at hop
  have hm := hop.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  apply (potential_upper Z n v).trans
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 49 * π^2 * (n:ℝ))).trans_eq
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem annulus (hZ : Good b Z) (v : Fin t → ℝ) (hv : ∀ i, |v i| ≤ 1/2)
    (hn : 1/64 ≤ ∑ i, (v i)^2) :
    (q:ℝ)/20000 ≤ ∑ j, (td (form Z v j))^2 := by
  simpa using hZ.annulus v hv hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_lower (h : Scale t q m n opConstant r) (hb : 0 ≤ b)
    (hρ : 32*(momentConstant+1)*exp (-b)+(32*b+2)*2048*opConstant*r^2 ≤ rho)
    (hZ : Good b Z) {x : Fin q → ℝ} (hx : ∀ j, |x j| ≤ 1) :
    mass r (potential Z n) / 4 < (∫ v in ball 0 r, F Z x n v).re := by
  have hV := potential_continuous Z n
  have hs : Strong r (beta q n) (potential Z n) :=
    potential_strong Z n r (lower_homogeneous Z (annulus hZ))
  have hg := measure_good Z h hZ.bounded hs
  have hz : mass r (potential Z n) / 2 ≤
      ∫ v in ball 0 r ∩ {v | G Z v = 0}, exp (-potential Z n v) :=
    le_trans (by linarith [mass_pos h.rpos hV]) hg
  have hq := h.qpos
  have hpos := rho_pos
  have hc := exp_square h.rpos (beta_pos h)
    (by positivity : 0 < √(rho*q)) hV (G_cont Z) hs (restricted_lip hb hρ hZ)
    (fun _ _ => norm_nonneg _) hz (by unfold loss; positivity : 0 ≤ loss n)
    ((loss_fraction h).trans_le loss_small)
  unfold loss at hc
  rw [loss_fraction h, loss_budget] at hc
  have he : exp (Fintype.card (Fin q) * err n) ≤ 17/16 := by
    rw [Fintype.card_fin]
    exact h.central
  exact inside_lower hV (G_cont Z) (F_cont Z x n) h.rpos hg hc (pointwise Z hx h.large he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonzero_on_good (h : Scale t q m n opConstant r) (hb : 0 ≤ b)
    (hρ : 32*(momentConstant+1)*exp (-b)+(32*b+2)*2048*opConstant*r^2 ≤ rho)
    (hZ : Good b Z) {x : Fin q → ℝ} (hx : ∀ j, |x j| ≤ 1) :
    (∫ v in box (Fin t) (1/2), F Z x n v) ≠ 0 :=
  integral_nonzero (F_cont Z x n) h.rle (exp_pos _).le
    ((outer_margin h hZ).trans_lt (center_lower h hb hρ hZ hx))
    (outer_bound Z hx h (annulus hZ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rounding (h : Scale t q m n opConstant r) (hb : 0 ≤ b)
    (hρ : 32*(momentConstant+1)*exp (-b)+(32*b+2)*2048*opConstant*r^2 ≤ rho)
    (hZ : Good b Z) :
    ∀ d : Fin t → ℤ, (∑ i, (d i : ℝ)^2) ≤ (4*((q:ℝ)/20000))^2 →
      ∃ c : Fin q → ℤ, (∀ j, |c j| ≤ (m:ℤ)) ∧ ∀ i, ∑ j, Z i j * c j = d i := by
  intro d hd
  obtain ⟨x,hx,hreal⟩ := lift_annulus Z (by positivity : (0:ℝ) ≤ q/20000)
    (annulus hZ) (fun i => (d i : ℝ)) hd
  exact integral_extract Z x d hreal n m h.size (nonzero_on_good h hb hρ hZ hx)
end
end Bounty.Regular82.Round82
end SourceRoundMain
section SourceShiftBits
namespace Bounty.Regular82.Shift
open Finset Matrix82 Real
open scoped Classical
noncomputable section
variable {Y : Type} [Fintype Y] {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def readBit (s : Bool) (z : Coin) := if s then z.1 else z.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def word (A : Fin q → Col Y) (y : Y) (s : Bool) (j : Fin q) := readBit s (A j y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signBit (s : Bool) (z : Coin) : ℝ := 2 * (Bank.bit (readBit s z):ℝ) - 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def colSum (s : Bool) (a : Col Y) : ℝ := ∑ y, signBit s (a y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_bit_mgf (s : Bool) (r : ℝ) :
    av (fun z : Coin => exp (r * signBit s z)) ≤ exp (r^2/2) := by
  refine le_trans ?_ (cosh_le_exp_half_sq r)
  apply le_of_eq
  cases s <;> norm_num [av, Fintype.sum_prod_type, signBit, readBit, Bank.bit, cosh_eq] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem column_mgf (s : Bool) (r : ℝ) :
    av (fun a : Col Y => exp (r * colSum s a)) ≤ exp (Fintype.card Y * (r^2/2)) := by
  simp only [colSum, mul_sum, exp_sum]
  rw [av_prod (fun _ z => exp (r * signBit s z)), exp_nat_mul, prod_const, card_univ]
  exact pow_le_pow_left₀ (by unfold av; positivity) (single_bit_mgf _ _) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_projection (j : Fin q) (f : Col Y → ℝ) :
    av (fun A : Fin q → Col Y => f (A j)) = av f := by
  have h := av_prod (fun k : Fin q => if k = j then f else fun _ => (1:ℝ))
  simp only [ite_apply, apply_ite av, av_const, prod_ite_eq', mem_univ, ↓reduceIte] at h
  convert h using 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tail (s : Bool) (a r : ℝ) (z : Col Y) :=
  exp (-r*a) * (exp (r * colSum s z) + exp (-r * colSum s z))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_point (s : Bool) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) (hr : 0 ≤ r)
    (z : Col Y) (hz : a^2 ≤ (colSum s z)^2) :
    1 ≤ tail s a r z := by
  have hm := sq_le_sq.mp hz
  rw [abs_of_nonneg ha] at hm
  unfold tail
  rw [mul_add, ← exp_add, ← exp_add]
  rcases le_total 0 (colSum s z) with h | h
  · rw [abs_of_nonneg h] at hm
    exact le_add_of_le_of_nonneg (one_le_exp_iff.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hm hr])) (exp_pos _).le
  · rw [abs_of_nonpos h] at hm
    exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp_iff.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hm hr]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_av (s : Bool) (a r : ℝ) :
    av (tail (Y := Y) s a r) ≤ 2 * exp (-r*a + Fintype.card Y * (r^2/2)) := by
  unfold tail
  rw [av_mul, av_add, exp_add]
  have h := column_mgf (Y := Y) s (-r)
  rw [neg_sq] at h
  rw [mul_left_comm, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (column_mgf s r) h) (exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_sum_of {T : Type} [Fintype T] (f : T → ℝ) (hf : ∀ t, 0 ≤ f t)
    (i : T) (hi : 1 ≤ f i) : 1 ≤ ∑ j, f j :=
  hi.trans (single_le_sum (f := f) (fun j _ => hf j) (mem_univ i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem simultaneous {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (P : (Fin q → Col Y) → Prop)
    (hp : ∀ A, ¬P A → ∃ s j, a^2 ≤ (colSum s (A j))^2) :
    av (fun A => if P A then (0:ℝ) else 1) ≤
      4 * q * exp (-r*a + Fintype.card Y * (r^2/2)) := by
  let f := fun (p : Bool × Fin q) (A : Fin q → Col Y) => tail p.1 a r (A p.2)
  have hf (p A) : 0 ≤ f p A := by unfold f tail; positivity
  refine le_trans (b := av (fun A => ∑ p, f p A)) (av_le ?_) ?_
  · intro A
    split
    · exact sum_nonneg fun p _ => hf p A
    · rename_i h
      obtain ⟨s, j, ht⟩ := hp A h
      refine one_le_sum_of (fun p => f p A) (fun p => hf p A) (s,j) ?_
      exact tail_point s ha r hr (A j) ht
  · rw [av_sum _ f]
    have hb (p : Bool × Fin q) :
        av (f p) ≤ 2 * exp (-r*a + Fintype.card Y * (r^2/2)) := by
      unfold f
      rw [av_projection p.2 (tail (Y := Y) p.1 a r)]
      exact tail_av _ _ _
    refine (sum_le_sum (s := univ) fun p _ => hb p).trans ?_
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem colSum_eq (he : Even (Fintype.card Y)) (A : Fin q → Col Y) (s : Bool) (j : Fin q) :
    colSum s (A j) = 2 * ((∑ y, Bank.bit (word A y s j)) - (Fintype.card Y : ℤ) / 2 : ℤ) := by
  have hh : 2 * ((Fintype.card Y:ℤ) / 2) = Fintype.card Y := by
    obtain ⟨k, hk⟩ := he
    omega
  have hh' : (2:ℝ) * (((Fintype.card Y:ℤ) / 2 : ℤ):ℝ) = Fintype.card Y := by
    exact_mod_cast hh
  simp only [colSum, signBit, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_one, word, Int.cast_sub, Int.cast_sum, mul_sub, hh']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem saddle {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ∃ a r : ℝ, 0 ≤ a ∧ 0 ≤ r ∧ a^2 = 40*t*L ∧ -r*a + t*(r^2/2) = -20*L := by
  let a := √(40*t*L)
  have ha : a^2 = 40*t*L := Real.sq_sqrt (by positivity)
  refine ⟨a, a/t, by unfold a; positivity, by unfold a; positivity, ha, ?_⟩
  field_simp
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_failure (hq : 2 ≤ q) (hy : 0 < Fintype.card Y) (he : Even (Fintype.card Y)) :
    av (fun A : Fin q → Col Y => if Bank.Balanced (word A)
      ⌊10 * (Fintype.card Y:ℝ) * Real.log q⌋ then (0:ℝ) else 1) ≤ 4 / (q:ℝ)^19 := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hpos : (0:ℝ) < q := by linarith
  obtain ⟨a, r, ha, hr, hs, ht⟩ := saddle (by exact_mod_cast hy : (0:ℝ) < Fintype.card Y)
    (log_pos hq').le
  refine (simultaneous ha hr
    (fun A : Fin q → Col Y => Bank.Balanced (word A) ⌊10 * (Fintype.card Y:ℝ) * Real.log q⌋) ?_).trans ?_
  · intro A h
    unfold Bank.Balanced at h
    push Not at h
    obtain ⟨s,j,hj⟩ := h
    refine ⟨s, j, ?_⟩
    rw [colSum_eq he, mul_pow, hs]
    have hl := Int.floor_lt.mp hj
    rw [Int.cast_pow] at hl
    linarith
  · rw [ht, neg_mul, exp_neg, show (20:ℝ) = (20:ℕ) by norm_num,
      exp_nat_mul, exp_log hpos]
    exact le_of_eq (by field_simp)
end
end Bounty.Regular82.Shift
end SourceShiftBits
section SourceShiftJoint
namespace Bounty.Regular82.Shift
open Matrix82
open scoped Classical
noncomputable section
variable {Y : Type} [Fintype Y] {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bitThreshold (t q : ℕ) : ℤ := ⌊10 * (t:ℝ) * Real.log q⌋
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Joint (b : ℝ) (A : Fin q → Col Y) : Prop :=
  Good b (entry A) ∧ Bank.Balanced (word A) (bitThreshold (Fintype.card Y) q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_av {Ω : Type} (f : Ω → ℝ) {I J : Fintype Ω} :
    @av Ω I ℝ _ f = @av Ω J ℝ _ f := by rw [Subsingleton.elim I J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_failure (hq : 2 ≤ q) (hy : 0 < Fintype.card Y) (he : Even (Fintype.card Y))
    (b : ℝ) :
    av (fun A : Fin q → Col Y => if Joint b A then (0:ℝ) else 1) ≤
      errorRate (Fintype.card Y) q b + 4 / (q:ℝ)^19 := by
  let f := fun A : Fin q → Col Y => if Good b (entry A) then (0:ℝ) else 1
  let g := fun A : Fin q → Col Y =>
    if Bank.Balanced (word A) (bitThreshold (Fintype.card Y) q) then (0:ℝ) else 1
  have hf : av f ≤ errorRate (Fintype.card Y) q b := by
    have hh := failure_bound (ι := Y) (κ := Fin q) b
    rw [Fintype.card_fin] at hh
    exact (change_av f).le.trans hh
  have hg : av g ≤ 4 / (q:ℝ)^19 := bit_failure hq hy he
  refine le_trans (b := av (fun A => f A + g A)) (av_le ?_) ?_
  · intro A
    unfold Joint f g
    by_cases hf' : Good b (entry A) <;>
      by_cases hg' : Bank.Balanced (word A) (bitThreshold (Fintype.card Y) q) <;>
        norm_num [hf', hg']
  · rw [av_add]
    exact add_le_add hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem word_failure (hq : 2 ≤ q) (hy : 0 < Fintype.card Y) (he : Even (Fintype.card Y))
    (b : ℝ) :
    av (fun w : Y → Bank.Word q => if Good b (fun y => Bank.delta (w y)) ∧
      Bank.Balanced w (bitThreshold (Fintype.card Y) q) then (0:ℝ) else 1) ≤
      errorRate (Fintype.card Y) q b + 4 / (q:ℝ)^19 := by
  rw [av_word]
  refine le_trans (av_le ?_) (joint_failure hq hy he b)
  intro A
  have hj : Joint b A ↔ Good b (fun y => Bank.delta (wordEquiv A y)) ∧
      Bank.Balanced (wordEquiv A) (bitThreshold (Fintype.card Y) q) := Iff.rfl
  by_cases h : Joint b A
  · simp only [ite_eq_left h, ite_eq_left (hj.mp h), le_refl]
  · simp only [ite_eq_right h, ite_eq_right (mt hj.mpr h), le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_good_words (hq : 2 ≤ q) (hy : 0 < Fintype.card Y) (he : Even (Fintype.card Y))
    {b : ℝ} (hr : errorRate (Fintype.card Y) q b + 4 / (q:ℝ)^19 < 1) :
    ∃ w : Y → Bank.Word q, Good b (fun y => Bank.delta (w y)) ∧
      Bank.Balanced w (bitThreshold (Fintype.card Y) q) := by
  have h : ∃ A : Fin q → Col Y, Joint b A := by
    by_contra! hn
    have hf := joint_failure hq hy he b
    simp only [hn, ↓reduceIte, av_const] at hf
    exact not_lt_of_ge hf hr
  obtain ⟨A, hA, hb⟩ := h
  exact ⟨word A, hA, hb⟩
end
end Bounty.Regular82.Shift
end SourceShiftJoint
section SourceScaleDefs
namespace Bounty.Regular82.Scale
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def raw (L : ℝ) (p : ℕ) := L / (log L) ^ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tol (A L : ℝ) := A * L / (log (A * L)) ^ 80
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def senders (L : ℝ) : ℕ := 2 * ⌈raw L 24 / 2⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_power (x : ℝ) : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n :=
  (pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)).imp (fun _ h => h.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def height (x : ℝ) := Nat.find (large_power x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dyadic (x : ℝ) : ℕ := 2 ^ height x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def width (L : ℝ) : ℕ := dyadic (raw L 8)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mult (L : ℝ) : ℕ := dyadic (20 * log (width L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senders_even (L : ℝ) : Even (senders L) := even_two_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senders_low (L : ℝ) : raw L 24 ≤ senders L := by
  unfold senders
  push_cast
  linarith only [Nat.le_ceil (raw L 24 / 2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senders_high {L : ℝ} (h : 2 ≤ raw L 24) : (senders L : ℝ) ≤ 2 * raw L 24 := by
  unfold senders
  push_cast
  linarith only [h, Nat.ceil_lt_add_one (show 0 ≤ raw L 24 / 2 by linarith only [h])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_low (x : ℝ) : x ≤ dyadic x := by
  unfold dyadic height
  push_cast
  exact Nat.find_spec (large_power x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_min {x : ℝ} {n : ℕ} (h : x ≤ (2 : ℝ) ^ n) : dyadic x ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide) (Nat.find_min' (large_power x) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_high {x : ℝ} (h : 1 ≤ x) : (dyadic x : ℝ) ≤ 2 * x := by
  unfold dyadic
  push_cast
  cases he : height x with
  | zero => rw [pow_zero]; linarith only [h]
  | succ n =>
    have hn : (2 : ℝ) ^ n < x :=
      lt_of_not_ge (Nat.find_min (large_power x) (show n < height x from he ▸ Nat.lt_succ_self _))
    rw [pow_succ]
    linarith only [hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_low (L : ℝ) : raw L 8 ≤ width L := dyadic_low _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_high {L : ℝ} (h : 1 ≤ raw L 8) : (width L : ℝ) ≤ 2 * raw L 8 := dyadic_high h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mult_low (L : ℝ) : 20 * log (width L) ≤ mult L := dyadic_low _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mult_min (L : ℝ) {n : ℕ} (h : 20 * log (width L) ≤ (2 : ℝ) ^ n) :
    mult L ≤ 2 ^ n := dyadic_min h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_power (L : ℝ) : ∃ n : ℕ, width L = 2 ^ n := ⟨_, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mult_power (L : ℝ) : ∃ n : ℕ, mult L = 2 ^ n := ⟨_, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_power (L : ℝ) : ∃ n : ℕ, mult L * width L = 2 ^ n := by
  obtain ⟨n, hn⟩ := width_power L
  obtain ⟨m, hm⟩ := mult_power L
  exact ⟨m + n, by rw [hn, hm, pow_add]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem raw_tendsto (p : ℕ) : Tendsto (fun L : ℝ => raw L p) atTop atTop := by
  apply ((tendsto_exp_div_pow_atTop p).comp tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply, exp_log hL, raw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senders_tendsto : Tendsto senders atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [(raw_tendsto 24).eventually (eventually_ge_atTop (a : ℝ))] with L h
  exact_mod_cast h.trans (senders_low L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_tendsto : Tendsto width atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [(raw_tendsto 8).eventually (eventually_ge_atTop (a : ℝ))] with L h
  exact_mod_cast h.trans (width_low L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_width_tendsto : Tendsto (fun L => log (width L)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp width_tendsto)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mult_tendsto : Tendsto mult atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [log_width_tendsto.eventually (eventually_ge_atTop ((a : ℝ) / 20))]
    with L h
  have h' : (a : ℝ) ≤ 20 * log (width L) := by linarith only [h]
  exact_mod_cast h'.trans (mult_low L)
end
end Bounty.Regular82.Scale
end SourceScaleDefs
section SourceScaleBank
namespace Bounty.Regular82.Scale
open Real Filter
variable {L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_le (hL : 0 < L) (he : 2 ≤ log L) (hw : 1 ≤ raw L 8) :
    (width L : ℝ) ≤ L := by
  have he' := he.trans (le_self_pow₀ (show 1 ≤ log L by linarith only [he])
    (by decide : 8 ≠ (0 : ℕ)))
  have hq : raw L 8 ≤ L / 2 := div_le_div_of_nonneg_left hL.le (by norm_num) he'
  linarith only [hq, width_high hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrix :
    ∀ᶠ L : ℝ in atTop, 0 < senders L ∧
    (senders L : ℝ) ≤ width L / (log (width L))^3 ∧ 20 * log (width L) ≤ mult L := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    log_width_tendsto.eventually (eventually_gt_atTop 0),
    (raw_tendsto 8).eventually (eventually_ge_atTop 1),
    (raw_tendsto 24).eventually (eventually_ge_atTop 2),
    width_tendsto.eventually (eventually_gt_atTop 0),
    senders_tendsto.eventually (eventually_gt_atTop 0)] with L hL he hq hw ht hwp htp
  have he0 : 0 < log L := by linarith only [he]
  have he' := he.trans (le_self_pow₀ (show 1 ≤ log L by linarith only [he])
    (by decide : 13 ≠ (0 : ℕ)))
  have hq' := log_le_log (show 0 < (width L : ℝ) by positivity) (width_le hL he hw)
  refine ⟨htp, (le_div_iff₀ (by positivity)).mpr ?_, mult_low L⟩
  calc
    _ ≤ 2 * raw L 24 * (log L)^3 := mul_le_mul (senders_high ht)
      (pow_le_pow_left₀ hq.le hq' _) (by positivity) (by linarith only [ht])
    _ ≤ (log L)^13 * raw L 24 * (log L)^3 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he' (by linarith only [ht])) (by positivity)
    _ = raw L 8 := by unfold raw; field_simp
    _ ≤ _ := width_low L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_bound {t q m : ℕ} (ht : 0 < t) (he : 32 ≤ log (q : ℝ))
    (h : (t : ℝ) ≤ q / (log q)^3) (hm : 20 * log (q : ℝ) ≤ m) :
    t ≤ q * m ∧ 32 * (⌊10 * (t : ℝ) * log q⌋ + 1) ≤ ((q * m : ℕ) : ℤ) := by
  have he0 : 0 < log (q : ℝ) := by linarith only [he]
  have he' := he.trans (le_self_pow₀ (show 1 ≤ log (q : ℝ) by linarith only [he])
    (by decide : 3 ≠ (0 : ℕ)))
  have ht' : 32 * (t : ℝ) ≤ q := (mul_comm _ _).le.trans
    ((mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg t)).trans ((le_div_iff₀ (by positivity)).mp h))
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hm' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg q)
  have he'' := mul_le_mul_of_nonneg_right ht' he0.le
  have hp : 32 ≤ (t : ℝ) * log q := he.trans (le_mul_of_one_le_left he0.le ht1)
  have hb : (t : ℝ) ≤ (q : ℝ) * m := by
    linarith only [hm', he'', hp, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t)]
  have hb' : (32 : ℝ) * ((⌊10 * (t : ℝ) * log q⌋ : ℝ) + 1) ≤ (q : ℝ) * m := by
    linarith only [hm', he'', hp, Int.floor_le (10 * (t : ℝ) * log q)]
  exact ⟨by exact_mod_cast hb, by exact_mod_cast hb'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bank (h₀ : ℕ) : ∀ᶠ L : ℝ in atTop,
    let t := senders L
    let q := width L
    let m := mult L
    let b := q * m
    0 < t ∧ Even t ∧ t ≤ b ∧ (∃ h : ℕ, 2 ≤ h ∧ h₀ ≤ h ∧ b = 2 ^ h) ∧
      32 * (⌊10 * (t : ℝ) * log q⌋ + 1) ≤ (b : ℤ) := by
  filter_upwards [matrix, log_width_tendsto.eventually (eventually_ge_atTop 32),
    senders_tendsto.eventually (eventually_ge_atTop (2 ^ max 2 h₀))] with L hw he hs
  obtain ⟨ht, ht', hm⟩ := hw
  obtain ⟨hb, hu⟩ := balanced_bound ht he ht' hm
  obtain ⟨h, hh⟩ := product_power L
  rw [mul_comm] at hh
  have h' : max 2 h₀ ≤ h := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    ((hs.trans hb).trans_eq hh)
  exact ⟨ht, senders_even L, hb, ⟨h, (le_max_left _ _).trans h',
    (le_max_right _ _).trans h', hh⟩, hu⟩
end Bounty.Regular82.Scale
end SourceScaleBank
section SourceMatrix82Finish
namespace Bounty.Regular82.Matrix82
open Finset Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_lift :
    ∃ b : ℝ, ∀ᶠ q : ℕ in atTop, ∀ t m : ℕ, 0 < t → (t:ℝ) ≤ q / (log q)^3 →
      20*log q ≤ (m:ℝ) → ∀ w : Fin t → Bank.Word q,
        Good b (fun i => Bank.delta (w i)) → Bank.Rounded w m (4*((q:ℝ)/20000)) := by
  obtain ⟨b,r,hb,hr,hr',hρ⟩ := choose_radius Round82.rho_pos
  refine ⟨b,?_⟩
  filter_upwards [eventually_scale opConstant r hr hr'] with q hq
  intro t m ht htq hm w h
  exact Round82.rounding (hq t m ht htq hm) hb hρ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rounded {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ t m : ℕ, 0 < t → (t:ℝ) ≤ q / (log q)^3 →
      20*log q ≤ (m:ℝ) → av (fun w : Fin t → Bank.Word q =>
        if Bank.Rounded w m (4*((q:ℝ)/20000)) then (0:ℝ) else 1) < δ := by
  obtain ⟨b,hb⟩ := eventual_lift
  filter_upwards [hb, eventually_good b hδ] with q hl hq
  intro t m ht htq hm
  have hu := hq t htq
  let P := fun w : Fin t → Bank.Word q => Bank.Rounded w m (4*((q:ℝ)/20000))
  let e : (Fin q → Col (Fin t)) ≃ (Fin t → Bank.Word q) := wordEquiv
  let f := fun w => if P w then (0:ℝ) else 1
  have he : av f = av (fun A => f (e A)) := by
    unfold av
    rw [Equiv.sum_comp e f, Fintype.card_congr e]
  change av f < δ
  rw [he]
  refine lt_of_le_of_lt (av_reindex_le ?_) hu
  intro A
  have himp : Good b (entry A) → P (e A) := hl t m ht htq hm (wordEquiv A)
  unfold f
  by_cases h : Good b (entry A)
  · rw [ite_eq_left h, ite_eq_left (himp h)]
  · rw [ite_eq_right h]
    split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_error {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, 4/(q:ℝ)^19 < δ := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop (4/δ)),eventually_ge_atTop (1:ℕ)]
    with q h hq
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq'' : (0:ℝ) < q := by linarith
  rw [div_lt_iff₀ (by positivity)]
  exact ((div_lt_iff₀ hδ).mp h).trans_le (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hq' (by decide)) hδ.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rounded_balanced {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ t m : ℕ, 0 < t → Even t → (t:ℝ) ≤ q / (log q)^3 →
      20*log q ≤ (m:ℝ) → av (fun w : Fin t → Bank.Word q =>
        if Bank.Rounded w m (4*((q:ℝ)/20000)) ∧ Bank.Balanced w (Shift.bitThreshold t q)
        then (0:ℝ) else 1) < δ := by
  obtain ⟨b,hb⟩ := eventual_lift
  have hd : 0 < δ/2 := by positivity
  filter_upwards [hb, eventually_error b hd, bit_error hd, eventually_ge_atTop (2:ℕ)]
    with q hl hq hbit hq'
  intro t m ht he htq hm
  have hw := Shift.word_failure (Y := Fin t) hq' (by simpa using ht) (by simpa using he) b
  rw [Fintype.card_fin] at hw
  have herr : errorRate t q b + 4/(q:ℝ)^19 < δ := by linarith [hq t htq]
  refine lt_of_le_of_lt (av_reindex_le ?_) (hw.trans_lt herr)
  intro w
  by_cases h : Good b (fun y => Bank.delta (w y)) ∧ Bank.Balanced w (Shift.bitThreshold t q)
  · have hg : Bank.Rounded w m (4*((q:ℝ)/20000)) ∧ Bank.Balanced w (Shift.bitThreshold t q) :=
      ⟨hl t m ht htq hm w h.1, h.2⟩
    rw [ite_eq_left h, ite_eq_left hg]
  · rw [ite_eq_right h]
    split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_failure {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) [DecidablePred P] :
    (Selection.Law.uniform Ω).prob (fun x => ¬P x) =
      av (fun x => if P x then (0:ℝ) else 1) := by
  simp only [Selection.Law.prob, Selection.Law.mean, Selection.Law.uniform, ← mul_sum,
    av, div_eq_inv_mul]
  congr 1
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_uniform_words {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ t m : ℕ, 0 < t → Even t → (t:ℝ) ≤ q / (log q)^3 →
      20*log q ≤ (m:ℝ) → (Selection.Law.uniform (Fin t → Bank.Word q)).prob
        (fun w => ¬(Bank.Rounded w m (4*((q:ℝ)/20000)) ∧
          Bank.Balanced w (Shift.bitThreshold t q))) < δ := by
  filter_upwards [eventually_rounded_balanced hδ] with q hq
  intro t m ht he htq hm
  rw [uniform_failure]
  exact hq t m ht he htq hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_words {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop,
      (Selection.Law.uniform (Fin (Scale.senders L) → Bank.Word (Scale.width L))).prob
        (fun w => ¬(Bank.Rounded w (Scale.mult L) (4*((Scale.width L:ℝ)/20000)) ∧
          Bank.Balanced w (Shift.bitThreshold (Scale.senders L) (Scale.width L)))) < δ := by
  filter_upwards [Scale.matrix, Scale.width_tendsto.eventually (eventually_uniform_words hδ)]
    with L hL h
  exact h (Scale.senders L) (Scale.mult L) hL.1 (Scale.senders_even L) hL.2.1 hL.2.2
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Finish
section SourceScaleCost
namespace Bounty.Regular82.Scale
variable {L t k u α β D ε R : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tiny_term (hL : 16 ≤ L) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / L ^ 6)
    {z : ℝ} (hz : z ≤ L ^ 5) : z * ε ≤ 1 / 16 := by
  have hp : 0 < L := by linarith only [hL]
  calc
    _ ≤ L ^ 5 * (1 / L ^ 6) := mul_le_mul hz hε' hε (by positivity)
    _ = 1 / L := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem failure_terms (hL : 16 ≤ L) (ht : 0 ≤ t) (ht' : t ≤ L)
    (hk : 0 ≤ k) (hk' : k ≤ L ^ 2 / 16) (hu : u ≤ L ^ 3)
    (hα : α ≤ 1 / 8) (hβ : β ≤ 1 / L ^ 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / L ^ 6) :
    α + u * ε + k * (2 * β + t * ε) ≤ 1 / 2 := by
  have h1 : 1 ≤ L := by linarith only [hL]
  have hp : 0 < L := by linarith only [hL]
  have hk2 : k ≤ L ^ 2 := by linarith only [hk, hk']
  have h1' := tiny_term hL hε hε' (hu.trans (pow_le_pow_right₀ h1 (by decide : 3 ≤ 5)))
  have h2 : k * t ≤ L ^ 5 := by
    calc
      _ ≤ L ^ 2 * L := mul_le_mul hk2 ht' ht (by positivity)
      _ = L ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have h3 : k * β ≤ 1 / 16 := by
    calc
      _ ≤ k * (1 / L ^ 2) := mul_le_mul_of_nonneg_left hβ hk
      _ ≤ L ^ 2 / 16 * (1 / L ^ 2) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = _ := by field_simp
  linarith only [hα, h1', h3, tiny_term hL hε hε' h2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem variance_terms (hL : 16 ≤ L) (ht : 0 ≤ t) (ht' : t ≤ L)
    (hk : 0 ≤ k) (hk' : k ≤ L ^ 2 / 16) (hR : 0 < R)
    (hR' : 128 ≤ R ^ 2) (hkt : 128 * (k * t) ≤ R ^ 2)
    (hD : D ≤ R ^ 2 / 128) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / L ^ 6) :
    (2 * ((D + t ^ 3 * (3 * ε)) + t * (k + k ^ 2 * (3 * ε)))) / (R / 2) ^ 2 < 1 / 2 := by
  have h1 : 1 ≤ L := by linarith only [hL]
  have hp : 0 < L := by linarith only [hL]
  have hk2 : k ≤ L ^ 2 := by linarith only [hk, hk']
  have h2 : t * k ^ 2 ≤ L ^ 5 := by
    calc
      _ ≤ L * (L ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : t ^ 3 ≤ L ^ 5 := (pow_le_pow_left₀ ht ht' _).trans (pow_le_pow_right₀ h1 (by decide))
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hR', hkt, hD, tiny_term hL hε hε' h2, tiny_term hL hε hε' h3]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_lt (hL : 16 ≤ L) (ht : 0 ≤ t) (ht' : t ≤ L)
    (hk : 0 ≤ k) (hk' : k ≤ L ^ 2 / 16) (hu : u ≤ L ^ 3) (hR : 0 < R)
    (hR' : 128 ≤ R ^ 2) (hkt : 128 * (k * t) ≤ R ^ 2)
    (hα : α ≤ 1 / 8) (hβ : β ≤ 1 / L ^ 2)
    (hD : D ≤ R ^ 2 / 128) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / L ^ 6) :
    Moment.cost t k u α β D ε (R / 2) < 1 := by
  unfold Moment.cost
  linarith only [failure_terms hL ht ht' hk hk' hu hα hβ hε hε',
    variance_terms hL ht ht' hk hk' hR hR' hkt hD hε hε']
end Bounty.Regular82.Scale
end SourceScaleCost
section SourceScaleRatios
namespace Bounty.Regular82.Scale
open Real Filter
variable {A L k c : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_power_large (p : ℕ) (hp : p ≠ 0) (x : ℝ) :
    ∀ᶠ L : ℝ in atTop, x ≤ log L ^ p := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (max x 1))]
    with L h
  exact (le_max_left _ _).trans (h.trans (le_self_pow₀ ((le_max_right _ _).trans h) hp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tol_le (hA : 1 ≤ A) (hL : 0 < L) (he : 0 < log L) :
    tol A L ≤ A * raw L 80 := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have he' := Real.log_le_log hL (le_mul_of_one_le_left hL.le hA)
  unfold tol raw
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ he.le he' _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem window (hA : 1 ≤ A) (hL : 0 < L) (he : 0 < log L) (he' : 4 ≤ log L ^ 80)
    (hk : |k - A * L| ≤ tol A L) : A / 2 * L < k ∧ k ≤ 2 * A * L := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have h1 : tol A L ≤ A * L / 4 := by
    apply le_trans (tol_le hA hL he)
    rw [raw, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) he'
  have hp : 0 < A * L := by positivity
  obtain ⟨hm, hp'⟩ := abs_le.mp hk
  constructor <;> linarith only [hm, hp', h1, hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem t_small (hL : 0 < L) (hraw : 2 ≤ raw L 24) (he : 8 ≤ log L ^ 24) :
    4 * (senders L : ℝ) ≤ L := by
  have hs := senders_high hraw
  have hr : raw L 24 ≤ L / 8 :=
    div_le_div_of_nonneg_left hL.le (by norm_num) he
  linarith only [hs, hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_tolerance (hA : 1 ≤ A) (hL : 0 < L) (he : 0 < log L)
    (hraw : 1 ≤ raw L 80) (he' : 4 * A ^ 2 ≤ log L ^ 32)
    (hk : k ≤ 2 * A * L) :
    k * (1 + tol A L) ≤ (senders L : ℝ) ^ 2 := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have ht : 0 ≤ tol A L := by unfold tol; positivity
  have h1 : 1 + tol A L ≤ 2 * A * raw L 80 := by
    have ham := (one_le_mul_of_one_le_of_one_le hA hraw)
    linarith only [tol_le hA hL he, ham]
  calc
    _ ≤ 2 * A * L * (2 * A * raw L 80) := mul_le_mul hk h1 (by positivity) (by positivity)
    _ = (4 * A ^ 2) * (L ^ 2 / log L ^ 80) := by unfold raw; ring
    _ ≤ log L ^ 32 * (L ^ 2 / log L ^ 80) :=
      mul_le_mul_of_nonneg_right he' (by positivity)
    _ = raw L 24 ^ 2 := by unfold raw; field_simp
    _ ≤ _ := pow_le_pow_left₀ (by unfold raw; positivity) (senders_low L) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_ratio (hA : 1 ≤ A) (hL : 0 < L) (he : 0 < log L)
    (hraw : 2 ≤ raw L 24) (hk : k ≤ 2 * A * L) :
    k * senders L * log L ^ 8 ≤ 4 * A * (width L : ℝ) ^ 2 := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  calc
    _ ≤ 2 * A * L * (2 * raw L 24) * log L ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hk (senders_high hraw)
        (by positivity) (by positivity)) (by positivity)
    _ = 4 * A * raw L 8 ^ 2 := by unfold raw; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold raw; positivity) (width_low L) _) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_small (hA : 1 ≤ A) (hc : 0 < c) (hL : 0 < L) (he : 0 < log L)
    (hraw : 2 ≤ raw L 24) (hk : k ≤ 2 * A * L) (hk0 : 0 ≤ k)
    (he' : 512 * A / c ^ 2 ≤ log L ^ 8) :
    128 * (k * senders L) ≤ (c * width L) ^ 2 := by
  have hm := moment_ratio hA hL he hraw hk
  have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp he')
    (show 0 ≤ k * senders L by positivity)
  have h2 := mul_le_mul_of_nonneg_right hm (sq_nonneg c)
  have ha := lt_of_lt_of_le zero_lt_one hA
  apply le_of_mul_le_mul_left _ ha
  linarith only [h1, h2]
end Bounty.Regular82.Scale
end SourceScaleRatios
section SourceScaleBudget
namespace Bounty.Regular82.Scale
open Real Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_tolerance {L k A : ℝ} (hA : 1 ≤ A) (hL : 0 < L)
    (ht : 0 < (senders L : ℝ)) (ht' : 4 * (senders L : ℝ) ≤ L)
    (hk : A / 2 * L < k) (hs : k * (1 + tol A L) ≤ (senders L : ℝ)^2) :
    1 + tol A L < (senders L : ℝ)/2 := by
  have hk' : 2 * (senders L : ℝ) < k := by
    linarith only [ht', hk, le_mul_of_one_le_left hL.le hA]
  have hδ : 0 < 1 + tol A L := by
    have ha := zero_lt_one.trans_le hA
    unfold tol
    positivity
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hs, mul_lt_mul_of_pos_right hk' hδ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_strict (A c : ℝ) (hA : 1 ≤ A) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (k u : ℕ) (α β D ε : ℝ),
      |(k : ℝ) - A * L| ≤ tol A L → (u : ℝ) ≤ L ^ 3 →
      α ≤ 1 / 8 → β ≤ 1 / L ^ 2 → D ≤ (c * width L) ^ 2 / 128 →
      0 ≤ ε → ε ≤ 1 / L ^ 6 →
      0 < senders L ∧ 0 < c * width L ∧ (A / 2) * L < k ∧
      1 + tol A L < (senders L : ℝ) / 2 ∧
      (k : ℝ) * (1 + tol A L) ≤ (senders L : ℝ)^2 ∧
      4 * (senders L : ℝ) ≤ (c * width L)^2 ∧
      Moment.cost (senders L) k u α β D ε (c * width L / 2) < 1 := by
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (32 * A),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    log_power_large 80 (by decide) 4, log_power_large 24 (by decide) 8,
    log_power_large 32 (by decide) (4 * A ^ 2),
    log_power_large 8 (by decide) (512 * A / c ^ 2),
    (raw_tendsto 24).eventually (eventually_ge_atTop 2),
    (raw_tendsto 80).eventually (eventually_ge_atTop 1),
    width_tendsto.eventually (eventually_gt_atTop 0)] with
      L hL hLA he he80 he24 he32 he8 hr24 hr80 hq
  intro k u α β D ε hk hu hα hβ hD hε hε'
  have hp : 0 < L := by linarith only [hL]
  have ht : 0 < (senders L : ℝ) := lt_of_lt_of_le (by linarith only [hr24]) (senders_low L)
  have ht' := t_small hp hr24 he24
  have htL : (senders L : ℝ) ≤ L := by linarith only [ht, ht']
  have hR : 0 < c * width L := by positivity
  obtain ⟨hk1, hk2⟩ := window hA hp he he80 hk
  have hk' : (k : ℝ) ≤ L ^ 2 / 16 := by
    linarith only [hk2, mul_le_mul_of_nonneg_right hLA hp.le]
  have hk0 : 1 ≤ (k : ℝ) := by
    linarith only [hk1, hL, le_mul_of_one_le_left hp.le hA]
  have hs := count_tolerance hA hp he hr80 he32 hk2
  have hkt := ratio_small hA hc hp he hr24 hk2 (Nat.cast_nonneg k) he8
  have hkt' := le_mul_of_one_le_left ht.le hk0
  have hR' : 128 ≤ (c * width L)^2 := by
    linarith only [hkt, hkt', hr24, senders_low L]
  exact ⟨by exact_mod_cast ht, hR, hk1, half_tolerance hA hp ht ht' hk1 hs, hs,
    by linarith only [hkt, hkt', ht],
    cost_lt hL ht.le htL (Nat.cast_nonneg k) hk' hu hR hR' hkt hα hβ hD hε hε'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget (A c : ℝ) (hA : 1 ≤ A) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (k u : ℕ) (α β D ε : ℝ),
      |(k : ℝ) - A * L| ≤ tol A L → (u : ℝ) ≤ L ^ 3 →
      α ≤ 1 / 8 → β ≤ 1 / L ^ 2 → D ≤ (c * width L) ^ 2 / 128 →
      0 ≤ ε → ε ≤ 1 / L ^ 6 →
      0 < senders L ∧ 0 < c * width L ∧ (A / 2) * L < k ∧
      1 + tol A L ≤ (senders L : ℝ) / 2 ∧
      (k : ℝ) * (1 + tol A L) ≤ (senders L : ℝ)^2 ∧
      4 * (senders L : ℝ) ≤ (c * width L)^2 ∧
      Moment.cost (senders L) k u α β D ε (c * width L / 2) < 1 := by
  filter_upwards [budget_strict A c hA hc] with L hw
  intro k u α β D ε hk hu hα hβ hD hε hε'
  obtain ⟨ht, hR, hk', hd, hs⟩ := hw k u α β D ε hk hu hα hβ hD hε hε'
  exact ⟨ht, hR, hk', hd.le, hs⟩
end Bounty.Regular82.Scale
end SourceScaleBudget
section SourceScaleError
namespace Bounty.Regular82.Scale
open Real Filter
variable {L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_edit (hL : 0 < L) (he : 4 ≤ log L) :
    exp (-(log L)^1098 / 2) ≤ 1 / L ^ 2 := by
  have h1 := he.trans (le_self_pow₀ (show 1 ≤ log L by linarith only [he])
    (by decide : 1097 ≠ (0 : ℕ)))
  calc
    _ ≤ exp (-(2 * log L)) := by
      apply exp_le_exp.mpr
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ log L by linarith only [he])]
    _ = _ := by rw [exp_neg, two_mul, exp_add, exp_log hL, sq, one_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edit_scales :
    ∀ᶠ L : ℝ in atTop, exp (-(log L)^1098) ≤ 1 / 8 ∧
      exp (-(log L)^1098 / 2) ≤ 1 / L ^ 2 := by
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 4)] with L hL he
  have he' := exp_edit (show 0 < L by linarith only [hL]) he
  refine ⟨?_, he'⟩
  calc
    _ ≤ exp (-(log L)^1098 / 2) := by
      apply exp_le_exp.mpr
      have hs : 0 ≤ log L ^ 1098 := by positivity
      linarith only [hs]
    _ ≤ _ := he'.trans (one_div_le_one_div_of_le (by norm_num)
      (hL.trans (le_self_pow₀ (by linarith only [hL]) (by decide))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_bound :
    ∀ᶠ L : ℝ in atTop, ((senders L * senders L + senders L : ℕ) : ℝ) ≤ L ^ 3 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    (raw_tendsto 24).eventually (eventually_ge_atTop 2)] with L hL he ht
  have hp : 0 < L := by linarith only [hL]
  have h1 := he.trans (le_self_pow₀ (show 1 ≤ log L by linarith only [he])
    (by decide : 24 ≠ (0 : ℕ)))
  have hs : raw L 24 ≤ L / 2 := div_le_div_of_nonneg_left hp.le (by norm_num) h1
  have ht' : (senders L : ℝ) ≤ L := by linarith only [senders_high ht, hs]
  have hh := mul_le_mul ht' ht' (Nat.cast_nonneg _) hp.le
  push_cast
  linarith only [ht', hh, mul_le_mul_of_nonneg_right hL (sq_nonneg L),
    le_self_pow₀ (show 1 ≤ L by linarith only [hL]) (by decide : 2 ≠ (0 : ℕ))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem errors {η ε σ : ℝ} (hL : 5 ≤ L)
    (hη : η ≤ 1 / L ^ 7) (hε : ε ≤ 1 / L ^ 7) (hσ : σ ≤ 1 / L ^ 7) :
    η < 1 ∧ η + ε + 3 * σ ≤ 1 / L ^ 6 := by
  have hp : 0 < L := by linarith only [hL]
  have h1 := hL.trans (le_self_pow₀ (show 1 ≤ L by linarith only [hL])
    (by decide : 7 ≠ (0 : ℕ)))
  constructor
  · exact hη.trans_lt ((div_lt_one (by positivity)).mpr (by linarith only [h1]))
  · have h2 : 5 * (1 / L ^ 7) ≤ 1 / L ^ 6 := by
      calc
        _ ≤ L * (1 / L ^ 7) := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = _ := by field_simp
    linarith only [hη, hε, hσ, h2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem variance_small (M d : ℝ) (hM : 0 ≤ M) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, (senders L : ℝ)^2 +
      (senders L : ℝ)^3 * (M * ((log L)^4 / L)) ≤ d * (width L : ℝ)^2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4 * (1 + M) / d)),
    (raw_tendsto 24).eventually (eventually_ge_atTop 2)] with L hL he he' ht
  have he1 : 1 ≤ log L := by linarith only [he]
  have hep : 0 < log L := zero_lt_one.trans_le he1
  have h1 : (senders L : ℝ) * ((log L)^4 / L) ≤ 1 := by
    calc
      _ ≤ 2 * raw L 24 * ((log L)^4 / L) :=
        mul_le_mul_of_nonneg_right (senders_high ht) (by positivity)
      _ = 2 / (log L)^20 := by unfold raw; field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr
        (he.trans (le_self_pow₀ he1 (by decide)))
  have h2 : (senders L : ℝ) * (log L)^16 ≤ 2 * width L := by
    calc
      _ ≤ 2 * raw L 24 * (log L)^16 :=
        mul_le_mul_of_nonneg_right (senders_high ht) (by positivity)
      _ = 2 * raw L 8 := by unfold raw; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (width_low L) (by norm_num)
  have h3 := (div_le_iff₀ hd).mp (he'.trans (le_self_pow₀ he1 (by decide : 32 ≠ (0 : ℕ))))
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M * (senders L : ℝ)^2 by positivity)
  linarith only [h5, mul_le_mul_of_nonneg_left h4 hd.le,
    mul_le_mul_of_nonneg_right h3 (sq_nonneg (senders L : ℝ))]
end Bounty.Regular82.Scale
end SourceScaleError
section SourceScaleFinish
namespace Bounty.Regular82.Scale
open Real Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_budget (A c : ℝ) (hA : 1 ≤ A) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (α β D η ε σ : ℝ),
      |(k : ℝ) - A * L| ≤ tol A L →
      α ≤ exp (-(log L)^1098) → β ≤ exp (-(log L)^1098 / 2) →
      D ≤ (c * width L)^2 / 128 →
      0 ≤ η → η ≤ 1 / L^7 → 0 ≤ ε → ε ≤ 1 / L^7 → 0 ≤ σ → σ ≤ 1 / L^7 →
      0 < senders L ∧ 0 < c * width L ∧ (A / 2) * L < k ∧
      1 + tol A L < (senders L : ℝ) / 2 ∧
      (k : ℝ) * (1 + tol A L) ≤ (senders L : ℝ)^2 ∧
      4 * (senders L : ℝ) ≤ (c * width L)^2 ∧ η < 1 ∧
      Moment.cost (senders L) k (senders L * senders L + senders L : ℕ)
        α β D (η + ε + 3 * σ) (c * width L / 2) < 1 := by
  filter_upwards [budget_strict A c hA hc, edit_scales, test_bound, eventually_ge_atTop (5 : ℝ)]
    with L hbudget hedge hu hl
  intro k α β D η ε σ hk hα hβ hD hη hη' hε hε' hσ hσ'
  obtain ⟨hm, ht⟩ := errors hl hη' hε' hσ'
  obtain ⟨hp, hR, hk', hd, hs, hR', hcost⟩ := hbudget k _ α β D (η + ε + 3 * σ)
    hk hu (hα.trans hedge.1) (hβ.trans hedge.2) hD (by positivity) ht
  exact ⟨hp, hR, hk', hd, hs, hR', hm, hcost⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_cost {I J : Type} [Fintype I] [Fintype J] {L c α β D η ε σ : ℝ}
    (ht : Fintype.card I = senders L)
    (hcost : Moment.cost (senders L) (Fintype.card J)
      (senders L * senders L + senders L : ℕ) α β D (η + ε + 3 * σ) (c * width L / 2) < 1) :
    Moment.cost (Fintype.card I) (Fintype.card J) (Fintype.card ((I × I) ⊕ I))
      α β D (η + ε + 3 * σ) (c * width L / 2) < 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, ht]
  exact hcost
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_balance (A M : ℝ) (hA : 1 ≤ A) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (p : ℤ), |(p : ℝ) - (k : ℝ)/2| ≤ M * tol A L →
      |2 * p - (k : ℤ)| ≤ 2 * ((mult L * width L : ℕ) : ℤ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    log_power_large 72 (by decide) (M * A),
    mult_tendsto.eventually (eventually_ge_atTop 1)] with L hL he hm hm'
  intro k p h
  have h1 : M * tol A L ≤ (mult L : ℝ) * width L := by
    calc
      _ ≤ M * (A * raw L 80) := mul_le_mul_of_nonneg_left (tol_le hA hL he) hM
      _ = M * A * raw L 80 := (mul_assoc _ _ _).symm
      _ ≤ (log L)^72 * raw L 80 :=
        mul_le_mul_of_nonneg_right hm (by unfold raw; positivity)
      _ = raw L 8 := by unfold raw; field_simp
      _ ≤ _ := (width_low L).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hm'))
  have h2 : |2 * (p : ℝ) - (k : ℝ)| ≤ 2 * ((mult L : ℝ) * width L) := by
    obtain ⟨hn, hp⟩ := abs_le.mp (h.trans h1)
    apply abs_le.mpr
    constructor <;> linarith only [hn, hp]
  exact_mod_cast h2
end Bounty.Regular82.Scale
end SourceScaleFinish
section SourcePostScaled
namespace Bounty.Regular82.Post
open Bank Selection Assembly Filter Real Scale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Y (L : ℝ) := Fin (senders L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Words (L : ℝ) := Y L → Word (width L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wordOK (L : ℝ) {I : Type} [Fintype I] (w : I → Word (width L)) :=
  Rounded w (mult L) (4*((width L : ℝ)/20000)) ∧
  Balanced w (Shift.bitThreshold (senders L) (width L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fair : ∀ᶠ L : ℝ in atTop,
    (Law.uniform (Words L)).prob (fun w => ¬wordOK L w) ≤ 1/16 := by
  filter_upwards [Matrix82.scaled_words (by norm_num : (0:ℝ) < 1/16)] with L h
  exact h.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def numeric (A L : ℝ) : Prop :=
  ∀ (k : ℕ) (α β H η ε σ : ℝ),
    |(k : ℝ) - A * L| ≤ tol A L →
    α ≤ exp (-(log L)^1098) → β ≤ exp (-(log L)^1098 / 2) →
    H ≤ ((1/5000 : ℝ) * width L)^2 / 128 →
    0 ≤ η → η ≤ 1 / L^7 → 0 ≤ ε → ε ≤ 1 / L^7 → 0 ≤ σ → σ ≤ 1 / L^7 →
    0 < senders L ∧ 0 < (1/5000 : ℝ) * (width L : ℝ) ∧ (A / 2) * L < k ∧
    1 + tol A L < (senders L : ℝ) / 2 ∧
    (k : ℝ) * (1 + tol A L) ≤ (senders L : ℝ)^2 ∧
    4 * (senders L : ℝ) ≤ ((1/5000 : ℝ) * width L)^2 ∧ η < 1 ∧
    Moment.cost (senders L) k (senders L * senders L + senders L : ℕ)
      α β H (η + ε + 3 * σ) ((1/5000 : ℝ) * width L / 2) < 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_numeric {A : ℝ} (hA : 1 ≤ A) : ∀ᶠ L : ℝ in atTop, numeric A L :=
  Scale.finish_budget A (1/5000) hA (by norm_num)
variable {V S X I : Type} [Fintype I] [Fintype V] [Fintype S] [Fintype X]
  {A L : ℝ} {G : SimpleGraph V} {D : Design (width L) S}
  {Q : Bool → Finset V} {P W : Finset V} {a : Vertex S → V} {word : V → Word (width L)}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {x : X → V} {o : X → Bool} {w : I → Word (width L)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Accurate (L : ℝ) (G : SimpleGraph V) (B : Bool → V → V → ZMod 2) (o : X → Bool)
    (x : X → V) (μ : Law (I → V)) (sendEdit : V → Prop) : Prop :=
  ∃ η ε σ : ℝ, 0 ≤ η ∧ η ≤ 1 / L^7 ∧ 0 ≤ ε ∧ ε ≤ 1 / L^7 ∧ 0 ≤ σ ∧ σ ≤ 1 / L^7 ∧
    Estimates G B o x μ sendEdit η ε σ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem at_scale {B : Bool → V → V → ZMod 2} {μ : Law (I → V)} {p α β H : ℝ}
    (hu : numeric A L) (hcY : Fintype.card I = senders L)
    (ht : Trace.Sites G D Q P W a word ordEdit sendEdit)
    (hQP : ∀ u, Disjoint (Q u) P) (hQW : ∀ u, Disjoint (Q u) W) (hPW : Disjoint P W)
    (hk : |(Fintype.card X : ℝ) - A*L| ≤ tol A L)
    (hx : ∀ j, x j ∈ Q (o j)) (hxi : Function.Injective x)
    (hclean : ∀ j, ¬ordEdit (o j) (x j)) (hxe : Parity.ok G x)
    (hnear : ∀ j, |(Parity.deg G x j : ℝ) - (Fintype.card X : ℝ)/2| ≤ tol A L)
    (hequi : |2 * Bank.count o true - Fintype.card X| ≤ 2 * ((mult L * width L : ℕ) : ℤ))
    (hsupp : ∀ y, 0 < μ.wt y → ∀ i, y i ∈ P ∧ word (y i) = w i)
    (hrare : ∑ u, μ.prob (Moment.fault (I := I) sendEdit u) ≤ α)
    (hedit : ∀ j, ∑ i, μ.prob (edit G B o x j i) ≤ β)
    (hinit : μ.mean (fun y => Moment.intErr (yAdj G id y) p) ≤ H)
    (hp : p ∈ Set.Icc 0 1) (hw : wordOK L w)
    (hsmall : 32 * (Shift.bitThreshold (senders L) (width L)+1) ≤ ((mult L * width L : ℕ) : ℤ))
    (hc : CanCorrect D (mult L) (senders L))
    (hα : α ≤ exp (-(log L)^1098)) (hβ : β ≤ exp (-(log L)^1098 / 2))
    (hH : H ≤ ((1/5000 : ℝ) * width L)^2 / 128)
    (han : Accurate L G B o x μ sendEdit) : HasSample G (A / 2 * L) := by
  obtain ⟨η,ε,σ,hη,hη',hε,hε',hσ,hσ',hes⟩ := han
  obtain ⟨htp,hR,hb,hδ,hrow,hr,hh,hcost⟩ :=
    hu (Fintype.card X) α β H η ε σ hk hα hβ hH hη hη' hε hε' hσ hσ'
  have hround : Rounded w (mult L) ((1/5000 : ℝ) * width L) := by
    rw [show (1/5000 : ℝ) * width L = 4 * ((width L:ℝ)/20000) by ring]
    exact hw.1
  refine realize ht hQP hQW hPW hx hxi hclean hxe hnear hequi hsupp hrare hedit hinit hp
    hround hw.2 hsmall ?_ hes hb ?_ ?_ ?_ ?_ hR hε hh hσ ?_
  · rwa [hcY]
  · rwa [hcY]
  · rw [hcY]; exact hδ.le
  · rwa [hcY]
  · rwa [hcY]
  · rwa [hcY]
end
end Bounty.Regular82.Post
end SourcePostScaled
section SourceBankGraph
namespace Bounty.Regular82.Bank
open Finset
open scoped Classical
noncomputable section
variable {S : Type} [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed (S : Type) [Fintype S] (k : ℕ) (hk : k < Fintype.card S) :
    ∃ A : S → S → ℤ, (∀ i j, Binary (A i j)) ∧ (∀ i, A i i = 0) ∧
      (∀ i, ∑ j, A i j = k) ∧ (∀ j, ∑ i, A i j = k) := by
  let n := Fintype.card S
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  let : NeZero n := ⟨hn.ne'⟩
  let e : S ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  obtain ⟨T, hs, ht⟩ := exists_subset_card_eq
    (s := (univ : Finset (ZMod n)).erase 0) (n := k)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega)
  let f := fun x => if x ∈ T then (1:ℤ) else 0
  have hf : ∑ x, f x = k := by simp [f, ht]
  have h0 : (0 : ZMod n) ∉ T := fun h => notMem_erase _ _ (hs h)
  refine ⟨fun i j => f (e i - e j), ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [f]
    split <;> norm_num [Binary]
  · intro i
    simp [f, h0]
  · intro i
    exact ((e.trans (Equiv.subLeft (e i))).sum_comp f).trans hf
  · intro j
    exact ((e.trans (Equiv.subRight (e j))).sum_comp f).trans hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deletion (S : Type) [Fintype S] (he : Even (Fintype.card S))
    (k : ℕ) (hk : 2*k < Fintype.card S) :
    ∃ A : S → S → ℤ, (∀ i j, Binary (A i j)) ∧ (∀ i, A i i = 0) ∧
      (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = k) := by
  obtain ⟨n, hn⟩ := he
  let e : S ≃ Bool × Fin n := Fintype.equivOfCardEq
    (by simp [hn, two_mul])
  obtain ⟨B, hb, -, hl, hr⟩ := mixed (Fin n) k (by rw [Fintype.card_fin]; omega)
  let A (p q : Bool × Fin n) :=
    if p.1 = q.1 then (0:ℤ) else if p.1 then B p.2 q.2 else B q.2 p.2
  have ha (p : Bool × Fin n) : ∑ q, A p q = k := by
    rw [Fintype.sum_prod_type]
    rcases p with ⟨_ | _, i⟩ <;> simp [A, hl, hr]
  refine ⟨fun i j => A (e i) (e j), ?_, ?_, ?_, fun i => (e.sum_comp _).trans (ha _)⟩
  · intro i j
    dsimp only [A]
    split
    · norm_num [Binary]
    · split <;> exact hb _ _
  · intro i
    simp [A]
  · intro i j
    dsimp only [A]
    cases (e i).1 <;> cases (e j).1 <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def offset (l : Layout) (a : Bool) : ℤ :=
  (l.1.val : ℤ) - 1 - (if a then 0 else bit l.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Internal (S : Type) where
  adj : Pair S → Pair S → ℤ
  binary : ∀ p p', Binary (adj p p')
  symm : ∀ p p', adj p p' = adj p' p
  loopless : ∀ p, adj p p = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem internal_exists (S : Type) [Fintype S] (he : Even (Fintype.card S))
    (r k : ℕ) (hr : r < Fintype.card S) (hk : 2*k < Fintype.card S) :
    ∃ A : Internal S, ∀ p : Pair S, ∑ x, A.adj p x =
      (Fintype.card S : ℤ) - 1 + r - (if p.2 then 0 else (k : ℤ)) := by
  obtain ⟨B, hb, -, hbl, hbr⟩ := mixed S r hr
  obtain ⟨C, hc, hc0, hcs, hcl⟩ := deletion S he k hk
  let A (p q : Pair S) : ℤ :=
    if p.2 = q.2 then
      (1 - (if p.1 = q.1 then 1 else 0)) - (if p.2 then 0 else C p.1 q.1)
    else if p.2 then B p.1 q.1 else B q.1 p.1
  have ha (p q : Pair S) : Binary (A p q) := by
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    have h : 0 ≤ C i j ∧ C i j ≤ 1 := hc i j
    by_cases hij : i = j
    · subst j
      cases a <;> cases b <;> simp [A, hc0] <;> first | exact hb _ _ | norm_num [Binary]
    · cases a <;> cases b <;> simp [A, hij] <;>
        first | exact hb _ _ | (unfold Binary; omega)
  have has (p q : Pair S) : A p q = A q p := by
    rcases p with ⟨a, s⟩
    rcases q with ⟨b, t⟩
    by_cases heq : a = b
    · subst b
      cases s <;> cases t <;> simp [A]
    · cases s <;> cases t <;> simp [A, heq, Ne.symm heq, hcs a b]
  have ha0 (p : Pair S) : A p p = 0 := by simp [A, hc0]
  refine ⟨⟨A, ha, has, ha0⟩, ?_⟩
  rintro ⟨i,a⟩
  change ∑ p, A (i,a) p = _
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  cases a <;> simp [A, sum_sub_distrib, hbl, hbr, hcl] <;> ring
end
end Bounty.Regular82.Bank
end SourceBankGraph
section SourceBankJoin
namespace Bounty.Regular82.Bank
open Finset
noncomputable section
variable {q : ℕ} {S T U : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def leftV (v : Vertex S) : Vertex (S ⊕ T) := (Sum.inl v.1, v.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rightV (v : Vertex T) : Vertex (S ⊕ T) := (Sum.inr v.1, v.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def casesV {α : Type} (l : Vertex S → α) (r : Vertex T → α) : Vertex (S ⊕ T) → α
  | (.inl i, v) => l (i, v)
  | (.inr j, v) => r (j, v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Wire (S T : Type) where
  cross : Vertex S → Vertex T → ℤ
  binary : ∀ v w, Binary (cross v w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Wire.rev (J : Wire S T) : Wire T S := ⟨flip J.cross, fun v w => J.binary w v⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Wire.blank (S T : Type) : Wire S T :=
  ⟨fun v w => side v.2.2 w.2.2, fun _ _ => side_bounds _ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Wire.cat (J : Wire S T) (K : Wire S U) : Wire S (T ⊕ U) where
  cross v := casesV (J.cross v) (K.cross v)
  binary v := by
    rintro ⟨i|j, w⟩
    · exact J.binary v (i,w)
    · exact K.binary v (j,w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def join (D : Design q S) (E : Design q T) (J : Wire S T) : Design q (S ⊕ T) where
  edge := casesV (fun v => casesV (D.edge v) (J.cross v))
    (fun w => casesV (fun v => J.cross v w) (E.edge w))
  hit a := casesV (D.hit a) (E.hit a)
  edge_binary := by
    rintro ⟨i|j, v⟩ ⟨k|l, w⟩
    · exact D.edge_binary (i,v) (k,w)
    · exact J.binary (i,v) (l,w)
    · exact J.binary (k,w) (j,v)
    · exact E.edge_binary (j,v) (l,w)
  hit_binary a := by
    rintro ⟨i|j, v⟩
    · exact D.hit_binary a (i,v)
    · exact E.hit_binary a (j,v)
  symm := by
    rintro ⟨i|j, v⟩ ⟨k|l, w⟩
    · exact D.symm (i,v) (k,w)
    · rfl
    · rfl
    · exact E.symm (j,v) (l,w)
  loopless := by
    rintro ⟨i|j, v⟩
    · exact D.loopless (i,v)
    · exact E.loopless (j,v)
variable [Fintype S] [Fintype T] [Fintype U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def leftP (p : Pair S) : Pair (S ⊕ T) := (Sum.inl p.1, p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rightP (p : Pair T) : Pair (S ⊕ T) := (Sum.inr p.1, p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_pairs (F : Pair (S ⊕ T) → ℤ) :
    ∑ p, F p = (∑ p, F (leftP p)) + ∑ p, F (rightP p) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gain (D : Design q S) (f : S → State) (w : Word q) : ℤ :=
  (∑ p : Pair S, D.hit w (lift f p)) - Fintype.card S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loadAt (D : Design q S) (f : S → State) {Y : Type} [Fintype Y] (w : Y → Word q)
    (p : Pair S) : ℤ :=
  (∑ y, D.hit (w y) (lift f p)) +
    (∑ p' : Pair S, D.edge (lift f p) (lift f p')) - Fintype.card S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flow (J : Wire S T) (f : S → State) (g : T → State) (p : Pair S) : ℤ :=
  (∑ p' : Pair T, J.cross (lift f p) (lift g p')) - Fintype.card T
variable (D : Design q S) (E : Design q T) (J : Wire S T) (K : Wire S U)
  (f : S → State) (g : T → State) (h : U → State)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gain_join (a : Word q) :
    gain (join D E J) (Sum.elim f g) a = gain D f a + gain E g a := by
  rw [gain, sum_pairs, Fintype.card_sum, Nat.cast_add]
  simp only [gain, lift, join, leftP, rightP, Sum.elim_inl, Sum.elim_inr, casesV]
  ring
variable {Y : Type} [Fintype Y] (w : Y → Word q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_left (p : Pair S) :
    loadAt (join D E J) (Sum.elim f g) w (leftP p) = loadAt D f w p + flow J f g p := by
  rw [loadAt, sum_pairs, Fintype.card_sum, Nat.cast_add]
  simp only [loadAt, flow, lift, join, leftP, rightP, Sum.elim_inl, Sum.elim_inr, casesV]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_right (p : Pair T) :
    loadAt (join D E J) (Sum.elim f g) w (rightP p) = loadAt E g w p + flow J.rev g f p := by
  rw [loadAt, sum_pairs, Fintype.card_sum, Nat.cast_add]
  simp only [loadAt, flow, lift, join, leftP, rightP, Sum.elim_inl, Sum.elim_inr, casesV,
    Wire.rev, flip]
  ring
omit [Fintype S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_cat (p : Pair S) :
    flow (J.cat K) f (Sum.elim g h) p = flow J f g p + flow K f h p := by
  rw [flow, sum_pairs, Fintype.card_sum, Nat.cast_add]
  simp only [flow, lift, Wire.cat, leftP, rightP, Sum.elim_inl, Sum.elim_inr, casesV]
  ring
omit [Fintype T] [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_left (p : Pair T) :
    flow (J.cat K).rev (Sum.elim g h) f (leftP p) = flow J.rev g f p := rfl
omit [Fintype T] [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_right (p : Pair U) :
    flow (J.cat K).rev (Sum.elim g h) f (rightP p) = flow K.rev h f p := rfl
omit [Fintype S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_blank (p : Pair S) : flow (Wire.blank S T) f g p = 0 :=
  sub_eq_zero.mpr (ordinary_correct T p.2)
omit [Fintype T] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_blank_rev (p : Pair T) : flow (Wire.blank S T).rev g f p = 0 := by
  unfold flow
  rw [sub_eq_zero]
  refine Eq.trans ?_ (ordinary_correct S p.2)
  exact sum_congr rfl fun p' _ => by simp [lift, Wire.rev, Wire.blank, flip, side, eq_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def impulse (x : Step) (s t : Bool) : ℤ :=
  match x with
  | none => side s t
  | some b => side b t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Wire.common (S T : Type) : Wire S T where
  cross v w := impulse v.2.1.2.1 v.2.2 w.2.2
  binary v w := by
    cases v.2.1.2.1 <;> exact side_bounds _ _
omit [Fintype S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_common (p : Pair S) : flow (Wire.common S T) f g p = 0 := by
  have he (x : Step) (s : Bool) : (∑ t, impulse x s t) = 1 := by
    rcases x with _ | (_ | _) <;> cases s <;> simp [impulse, side]
  rw [flow, Fintype.sum_prod_type]
  simp only [Wire.common, lift, he]
  simp
omit [Fintype T] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_common_rev (p : Pair T) :
    flow (Wire.common S T).rev g f p = sgn p.2 * ∑ i, step (f i).2.1 := by
  have he (x : Step) (t : Bool) : (∑ s, impulse x s t) = 1 + sgn t * step x := by
    rcases x with _ | (_ | _) <;> cases t <;> simp [impulse, side, sgn, step]
  rw [flow, Fintype.sum_prod_type]
  simp only [Wire.rev, flip, Wire.common, lift, he, sum_add_distrib, ← mul_sum]
  simp
end
end Bounty.Regular82.Bank
end SourceBankJoin
section SourceBankBase
namespace Bounty.Regular82.Bank
open Finset
open scoped Classical
noncomputable section
variable {q t : ℕ} {S : Type} [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def basic (x : Step) (s : Bool) : ℤ :=
  match x with
  | none => bit s
  | some b => bit b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basic_pair (x : Step) : ∑ s, basic x s = 1 + step x := by
  rcases x with _ | (_ | _) <;> simp [basic, bit, step, sgn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ordinaryLoad (l : Layout) (t : ℕ) (s : Bool) : ℤ := offset l s + t * bit s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def key (a : State) : Layout × Step := (a.1, a.2.2.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_internal (he : Even (Fintype.card S))
    (hg : 2*t + 2 < Fintype.card S) (l : Layout) (x : Step) :
    ∃ A : Internal S, ∀ p : Pair S,
      t * basic x p.2 + (∑ p', A.adj p p') - Fintype.card S = ordinaryLoad l t p.2 := by
  let u := if x = some false then t else 0
  let v := if x = none then 0 else t
  have hu : u ≤ t := by unfold u; split <;> omega
  have hv : v ≤ t := by unfold v; split <;> omega
  have hε : l.2.toNat ≤ 1 := by cases l.2 <;> decide
  obtain ⟨A, ha⟩ := internal_exists S he (l.1.val + u) (l.2.toNat + v)
    (by omega) (by omega)
  refine ⟨A, fun p => ?_⟩
  rw [ha]
  unfold ordinaryLoad offset
  rcases x with _ | (_ | _) <;> cases p.2 <;> simp [basic, bit, u, v] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def block (A : Layout × Step → Internal S) (q : ℕ) : Design q S where
  edge v w :=
    if key v.2.1 = key w.2.1 then (A (key v.2.1)).adj (v.1,v.2.2) (w.1,w.2.2) else 0
  hit _ v := basic (key v.2.1).2 v.2.2
  edge_binary v w := by
    split
    · exact Internal.binary _ _ _
    · norm_num [Binary]
  hit_binary w v := by
    unfold basic
    split <;> exact bit_bounds _
  symm v w := by
    by_cases h : key v.2.1 = key w.2.1
    · simp only [h, ↓reduceIte]
      exact Internal.symm _ _ _
    · simp only [if_neg h, if_neg (Ne.symm h)]
  loopless v := by simp [Internal.loopless]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_exists (q : ℕ) (he : Even (Fintype.card S)) (hg : 2*t + 2 < Fintype.card S) :
    ∃ D : Design q S, ∀ (l : Layout) (x : Step) (f : S → State),
      (∀ i, key (f i) = (l,x)) →
      (∀ w, gain D f w = (Fintype.card S : ℤ) * step x) ∧
      ∀ {Y : Type} [Fintype Y], Fintype.card Y = t → ∀ (w : Y → Word q) p,
        loadAt D f w p = ordinaryLoad l t p.2 := by
  choose A ha using fun a : Layout × Step => block_internal he hg a.1 a.2
  refine ⟨block A q, ?_⟩
  intro l x f hf
  constructor
  · intro w
    rw [gain, Fintype.sum_prod_type]
    simp only [block, lift, hf, basic_pair]
    simp
    ring
  · intro Y _ ht w p
    rw [loadAt]
    simp only [block, lift, hf, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, ht]
    exact ha (l,x) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layout_exists {X : Type} [Fintype X] (o : X → Bool)
    (d : ℤ) (b : ℕ) (hb : 1 ≤ b) (ht : t ≤ b) (he : Even t)
    (ho : |2 * count o true - Fintype.card X| ≤ 2 * (b : ℤ))
    (hd : |2*d - (Fintype.card X + (t:ℤ))| ≤ 2) :
    ∃ (l : Layout) (u v : ℤ), |u| ≤ 4 * (b:ℤ) ∧ |v| ≤ 4 * (b:ℤ) ∧
      (∀ s, count o s + ordinaryLoad l t s + sgn s * u = d) ∧
      ∀ s, count o s + offset l s + (t:ℤ)/2 + sgn s * v = d := by
  let K : ℤ := Fintype.card X + t
  let r := d + 1 - K/2
  have hK : K = Fintype.card X + (t:ℤ) := rfl
  rw [abs_le] at ho hd
  have hr : 0 ≤ r ∧ r < 3 := by unfold r; omega
  let ε := decide ((K % 2) = 1)
  have hε : bit ε = (K % 2) := by
    by_cases h : (K % 2) = 1
    · simp [bit, ε, h]
    · simp [bit, ε, h]
      omega
  let l : Layout := (⟨r.toNat,by omega⟩, ε)
  let u := K/2 - count o true - t
  let v := K/2 - count o true - (t:ℤ)/2
  have hp : offset l true = r - 1 := by simp [offset, l, Int.toNat_of_nonneg hr.1]
  have hm : offset l false = r - 1 - (K % 2) := by
    simp [offset, l, Int.toNat_of_nonneg hr.1, hε]
  have hsum := count_total o
  have hte := Int.even_iff.mp ((Int.even_coe_nat _).mpr he)
  refine ⟨l, u, v, ?_, ?_, ?_, ?_⟩
  · unfold u
    rw [abs_le]
    omega
  · unfold v
    rw [abs_le]
    omega
  · intro s
    cases s <;> simp [ordinaryLoad, hp, hm, sgn, bit, u] <;> unfold r <;> omega
  · intro s
    cases s <;> simp [hp, hm, sgn, v] <;> unfold r <;> omega
end
end Bounty.Regular82.Bank
end SourceBankBase
section SourceShift
namespace Bounty.Regular82.Shift
open Finset
variable {R : Type} [Fintype R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Transfers (K h : ℕ) (R : Type) [Fintype R] : Prop :=
  ∃ n : ℕ, n ≤ K * 2^h * (h+1)^2 ∧ ∃ v : Fin n → R → ℤ,
    (∀ j i, |v j i| ≤ 1) ∧ (∀ j, ∑ i, v j i = 0) ∧
    ∀ d : R → ℤ, (∑ i, d i) = 0 → 4 * (∑ i, d i ^ 2) ≤ ((2:ℤ)^h)^2 →
      ∃ c : Fin n → ℤ, (∀ j, |c j| ≤ 1) ∧ ∀ i, ∑ j, c j * v j i = d i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halve (z : R → ℤ) (s : ℤ) (hz : ∑ i, z i = 2 * s) :
    ∃ a : R → ℤ, (∑ i, a i) = s ∧ ∀ i, |z i - 2 * a i| ≤ 1 := by
  classical
  let f := fun i => z i / 2
  let S := univ.filter fun i => z i % 2 = 1
  let t := s - ∑ i, f i
  have he : (S.card : ℤ) = 2 * t := by
    have hsum : (∑ i, (z i - 2 * f i)) = (S.card : ℤ) := by
      calc
        _ = ∑ i, if z i % 2 = 1 then (1:ℤ) else 0 := by
          apply sum_congr rfl
          intro i _
          dsimp [f]
          split <;> omega
        _ = _ := by simp [S]
    rw [sum_sub_distrib, ← mul_sum, hz] at hsum
    unfold t
    linarith
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := S)
    (n := t.toNat) (by omega)
  refine ⟨fun i => f i + if i ∈ T then (1:ℤ) else 0, ?_, ?_⟩
  · rw [sum_add_distrib, ← sum_filter]
    have ht' : (T.card : ℤ) = t := by omega
    have hts : t = s - ∑ i, f i := rfl
    simp [ht']
    omega
  · intro i
    dsimp [f]
    rw [abs_le]
    by_cases hi : i ∈ T
    · have hm := (mem_filter.mp (hT hi)).2
      rw [if_pos hi]
      omega
    · rw [if_neg hi]
      omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem control (b : ℕ) (hcard : Fintype.card R = 2*b) (v : R → ℤ)
    (hv : ∀ i, |v i| ≤ 1) (hz : ∑ i, v i = 0) (c : ℤ) (hc : |c| ≤ 1) :
    ∃ edge : Bool → R → Bool,
      (∀ a, ∑ i, ((edge a i).toNat : ℤ) = b) ∧
      ∀ i, ∑ a, ((edge a i).toNat : ℤ) = 1 + c * v i := by
  let z := fun i => 1 + c * v i
  have sz : (∑ i, z i) = 2 * (b : ℤ) := by
    simp [z, sum_add_distrib, ← mul_sum, hz, hcard]
  obtain ⟨a, ha, he⟩ := halve z b sz
  let m := fun (k : Bool) i => if k then a i else z i - a i
  have hm (k i) : (((decide (m k i = 1)).toNat) : ℤ) = m k i := by
    have hw : |c * v i| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul hc (hv i) (abs_nonneg _) zero_le_one
    have h := abs_le.mp (he i)
    rw [abs_le] at hw
    have hr : 0 ≤ z i ∧ z i ≤ 2 := by unfold z; omega
    by_cases hk : m k i = 1
    · simp [hk]
    · have hk' : m k i = 0 := by
        cases k <;> simp only [m, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;> omega
      simp [hk']
  refine ⟨fun k i => decide (m k i = 1), ?_, ?_⟩
  · intro k
    simp only [hm]
    cases k <;> simp [m, sum_sub_distrib, sz, ha] <;> ring
  · intro i
    simp only [hm]
    simp [m, z]
end Bounty.Regular82.Shift
end SourceShift
section SourceShiftFamily
namespace Bounty.Regular82.Shift
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem family (R : Type) [Fintype R] {K h : ℕ}
    (hR : Fintype.card R = 2 * 2^h) (ht : Transfers K h R)
    {S : Type} (a : S → ℤ) (ha : ∀ s, |a s| ≤ 1)
    (he : ∀ z : ℤ, |z| ≤ 1 → ∃ s, a s = z) :
    ∃ n : ℕ, n ≤ K * 2^h * (h+1)^2 ∧
      ∃ edge : Fin n → S → Bool → R → Bool,
        (∀ j s b, ∑ i, ((edge j s b i).toNat : ℤ) = (2:ℤ)^h) ∧
        ∀ d : R → ℤ, (∑ i, d i) = 0 → 4 * (∑ i, d i ^ 2) ≤ ((2:ℤ)^h)^2 →
          ∃ f : Fin n → S, ∀ i, ∑ p : Fin n × Bool,
            ((edge p.1 (f p.1) p.2 i).toNat : ℤ) = n + d i := by
  obtain ⟨n, hn, v, hv, hz, hd⟩ := ht
  choose edge send receive using fun (j : Fin n) (s : S) =>
    control (2^h) hR (v j) (hv j) (hz j) (a s) (ha s)
  refine ⟨n, hn, edge, ?_, ?_⟩
  · exact fun j s b => by simpa using send j s b
  · intro d hs hb
    obtain ⟨c, hc, hx⟩ := hd d hs hb
    choose f hf using fun j => he (c j) (hc j)
    refine ⟨f, ?_⟩
    intro i
    rw [Fintype.sum_prod_type]
    simp_rw [receive, hf]
    simp [sum_add_distrib, hx]
end Bounty.Regular82.Shift
end SourceShiftFamily
section SourceBankWire
namespace Bounty.Regular82.Bank
open Finset
noncomputable section
variable {P H : Type} [Fintype P] [Fintype H] {K h : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def helperState (l : Layout) (x : Step) : State := (l,x,none,false)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absorb (x : H → Step) (z : ℤ) (b : ℕ) (hz : |z| ≤ 4 * (b:ℤ)) :
    ∃ y : Fin (Fintype.card H + 4*b) → Step,
      (∑ i, step (x i)) + (∑ j, step (y j)) = z := by
  have hx : |∑ i, step (x i)| ≤ Fintype.card H := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he := sum_le_sum (s := univ) fun i _ => step_bounds (x i)
    simpa using he
  have hm : |z - ∑ i, step (x i)| ≤
      Fintype.card (Fin (Fintype.card H + 4*b)) := by
    rw [abs_le] at hx hz ⊢
    rw [Fintype.card_fin]
    omega
  obtain ⟨y, hy⟩ := step_sum _ _ hm
  exact ⟨y, by rw [hy]; omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Operates (J : Wire P H) (b : ℕ) : Prop :=
  ∀ (l : Layout) (u v : ℤ), |u| ≤ 4 * (b : ℤ) → |v| ≤ 4 * (b : ℤ) →
    ∀ d : Pair P → ℤ, (∑ p, d p) = 0 → 4 * (∑ p, (d p)^2) ≤ (b:ℤ)^2 →
      ∃ f : H → State, (∀ i, (f i).1 = l ∧ (f i).2.2.1 = none) ∧
        (∑ i, step (f i).2.1) = u ∧
        ∀ g : P → State, (∀ p, flow J g f p = sgn p.2 * v + d p) ∧
          (∀ p, flow J.rev f g p = 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_wire (hp : Fintype.card P = 2^h)
    (ht : Shift.Transfers K h (Pair P)) :
    ∃ n : ℕ, n ≤ K * 2^h * (h+1)^2 ∧ ∃ J : Wire P (Fin n),
      (∀ (f : Fin n → State) (g : P → State) p, flow J.rev f g p = 0) ∧
      ∀ d : Pair P → ℤ, (∑ p, d p) = 0 → 4 * (∑ p, (d p)^2) ≤ ((2:ℤ)^h)^2 →
        ∃ x : Fin n → Step, ∀ (l : Layout) (g : P → State) p,
          flow J g (helperState l ∘ x) p = d p := by
  have hc : Fintype.card (Pair P) = 2 * 2^h := by simp [Pair, hp, mul_comm]
  obtain ⟨n, hn, B, row, col⟩ :=
    Shift.family (Pair P) hc ht step step_bounds realize_step
  let J : Wire P (Fin n) :=
    ⟨fun v w => bit (B w.1 w.2.1.2.1 w.2.2 (v.1,v.2.2)), fun _ _ => bit_bounds _⟩
  refine ⟨n,hn,J,?_,?_⟩
  · intro f g p
    rw [flow, sub_eq_zero, hp]
    push_cast
    exact row p.1 (f p.1).2.1 p.2
  · intro d hd hn'
    obtain ⟨x,hx⟩ := col d hd hn'
    refine ⟨x,?_⟩
    intro l g p
    rw [flow, Fintype.card_fin, sub_eq_iff_eq_add, add_comm]
    exact hx p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem operated_wire {b : ℕ} (hp : Fintype.card P = 2^h) (hb : b = 2^h)
    (ht : Shift.Transfers K h (Pair P)) :
    ∃ (H : Type) (_ : Fintype H) (J : Wire P H), Even (Fintype.card H) ∧
      12*b ≤ Fintype.card H ∧ Fintype.card H ≤ 12*b + 2*(K * 2^h * (h+1)^2) ∧
      Operates J b := by
  obtain ⟨n, hn, J, hJ, hs⟩ := transfer_wire hp ht
  let A := Fin (4*b) ⊕ Fin n
  let B := Fin (Fintype.card A + 4*b)
  let I : Wire P A := (Wire.common (Fin (4*b)) P).rev.cat J
  have hc : Fintype.card (A ⊕ B) = 12*b + 2*n := by
    simp only [A, B, Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨A ⊕ B, inferInstance, I.cat (Wire.blank P B), ?_, by omega, by omega, ?_⟩
  · rw [Nat.even_iff, hc]
    omega
  intro l u v hu hv d hd hd'
  have hnorm : 4 * (∑ p, (d p)^2) ≤ ((2:ℤ)^h)^2 := by
    simpa [hb] using hd'
  obtain ⟨x, hx⟩ := hs d hd hnorm
  obtain ⟨r, hr⟩ := step_sum (Fin (4*b)) v (by simpa using hv)
  obtain ⟨y, hy⟩ := absorb (Sum.elim r x) u b hu
  let f := Sum.elim (helperState l ∘ r) (helperState l ∘ x)
  let g := helperState l ∘ y
  refine ⟨Sum.elim f g, ?_, ?_, ?_⟩
  · rintro ((i|j)|k) <;> exact ⟨rfl,rfl⟩
  · rw [Fintype.sum_sum_type] at hy
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact hy
  · intro a
    constructor
    · intro p
      change flow (((Wire.common _ _).rev.cat J).cat _) a
        (Sum.elim (Sum.elim (helperState l ∘ r) (helperState l ∘ x)) g) p = _
      rw [flow_cat, flow_cat, flow_common_rev, hx, flow_blank]
      simp only [Function.comp_apply, helperState, hr, add_zero]
    · rintro ⟨(i|j)|k,s⟩
      · exact flow_common (helperState l ∘ r) a (i,s)
      · exact hJ (helperState l ∘ x) a (j,s)
      · exact flow_blank_rev a g (k,s)
end
end Bounty.Regular82.Bank
end SourceBankWire
section SourceBankLayers
namespace Bounty.Regular82.Bank
open Finset
noncomputable section
variable {q t : ℕ} {H P W Y : Type}
  [Fintype H] [Fintype P] [Fintype W] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Triple (H : Type) := H ⊕ H ⊕ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def three (D : Design q H) : Design q (Triple H) :=
  let C := Wire.common H H
  join D (join D D C) (C.cat C.rev)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeat3 (f : H → State) : Triple H → State := Sum.elim f (Sum.elim f f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hub (J : Wire P H) : Wire P (Triple H) := J.cat (Wire.blank _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_cases {S T : Type} {F : Pair (S ⊕ T) → Prop}
    (l : ∀ p, F (leftP p)) (r : ∀ p, F (rightP p)) : ∀ p, F p := by
  rintro ⟨i|j,s⟩
  · exact l (i,s)
  · exact r (j,s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_gain (D : Design q H) (f : H → State) (a : Word q) (h : gain D f a = 0) :
    gain (three D) (repeat3 f) a = 0 := by
  simp only [three, repeat3, gain_join, h, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_load (D : Design q H) (f : H → State) (w : Y → Word q)
    (l : Layout) (u : ℤ) (hf : ∑ i, step (f i).2.1 = u)
    (h : ∀ p, loadAt D f w p = ordinaryLoad l t p.2) :
    ∀ p, loadAt (three D) (repeat3 f) w p = ordinaryLoad l t p.2 + sgn p.2 * u := by
  unfold three repeat3
  dsimp only
  apply pair_cases
  · intro p
    rw [load_left, flow_cat, flow_common, flow_common_rev, hf, h, zero_add] <;> rfl
  · apply pair_cases
    · intro p
      rw [load_right, load_left, flow_common, flow_left, flow_common_rev, hf, h, add_zero] <;> rfl
    · intro p
      rw [load_right, load_right, flow_common_rev, flow_right, hf, h]
      change _ + flow (Wire.common H H) f f p = _
      rw [flow_common, add_zero] <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_hub (J : Wire P H) (f : H → State) (g : P → State) (p : Pair P) :
    flow (hub J) g (repeat3 f) p = flow J g f p := by
  rw [hub, repeat3, flow_cat, flow_blank, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flow_hub_zero (J : Wire P H) (f : H → State) (g : P → State)
    (hz : ∀ p, flow J.rev f g p = 0) :
    ∀ p, flow (hub J).rev (repeat3 f) g p = 0 := by
  apply pair_cases
  · exact hz
  · exact fun p => flow_blank_rev g (Sum.elim f f) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slots (P W H : Type) := P ⊕ W ⊕ Triple H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def whole (A : Design q P) (B : Design q W) (D : Design q H) (J : Wire P H) :
    Design q (Slots P W H) :=
  join A (join B (three D) (hub (Wire.common H W).rev))
    ((Wire.blank P W).cat (hub J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def assign (a : P → State) (b : W → State) (f : H → State) :
    Slots P W H → State := Sum.elim a (Sum.elim b (repeat3 f))
variable (A : Design q P) (B : Design q W) (D : Design q H) (J : Wire P H)
  (a : P → State) (b : W → State) (f : H → State)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem whole_gain (w : Word q) (h : gain D f w = 0) :
    gain (whole A B D J) (assign a b f) w = gain A a w + gain B b w := by
  rw [whole, assign, gain_join, gain_join, three_gain D f w h, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem whole_load (w : Y → Word q) (l : Layout) (u : ℤ)
    (hf : ∑ i, step (f i).2.1 = u) (hJ : ∀ p, flow J.rev f a p = 0)
    (hD : ∀ p, loadAt D f w p = ordinaryLoad l t p.2)
    (hB : ∀ p, loadAt B b w p = ordinaryLoad l t p.2)
    {X : Type} [Fintype X] (o : X → Bool) (d : ℤ)
    (ho : ∀ s, count o s + ordinaryLoad l t s + sgn s * u = d)
    (hA : ∀ p, count o p.2 + loadAt A a w p + flow J a f p = d) :
    ∀ p, count o p.2 + loadAt (whole A B D J) (assign a b f) w p = d := by
  unfold whole assign
  apply pair_cases
  · intro p
    rw [load_left, flow_cat, flow_blank, flow_hub, zero_add, ← add_assoc]
    exact hA p
  · apply pair_cases
    · intro p
      rw [load_right, flow_left, flow_blank_rev, load_left, flow_hub,
        flow_common_rev, hf, hB, add_zero, ← add_assoc]
      exact ho p.2
    · intro p
      have hc : ∀ p, flow (hub (Wire.common H W).rev).rev (repeat3 f) b p = 0 :=
        flow_hub_zero _ f b (flow_common f b)
      rw [load_right, flow_right, flow_hub_zero J f a hJ, load_right, hc,
        three_load D f w l u hf hD, add_zero, add_zero, ← add_assoc]
      exact ho p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complete_of_load {X S : Type} [Fintype X] [Fintype S] {E : Design q S}
    {g : S → State} {w : Y → Word q} {o : X → Bool} {d : ℤ} {z : Y → ℤ}
    (ha : ∀ y, gain E g (w y) = z y)
    (hb : ∀ p, count o p.2 + loadAt E g w p = d) : Correct E g o w z d := by
  constructor
  · intro y
    have h := ha y
    unfold gain at h
    omega
  · intro p
    have h := hb p
    unfold loadAt at h
    omega
end
end Bounty.Regular82.Bank
end SourceBankLayers
