import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Energy
import Conjectures.Goldbach.Ogp05DiskAll.Boundary

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def blockSize (L : ℝ) := exp (400*L)

theorem block_sqrt (L : ℝ) : √(blockSize L) = exp (200*L) := by
  have he : blockSize L = exp (200*L)^2 := by
    rw [blockSize,sq,← exp_add,show 400*L=200*L+200*L by ring]
  rw [he,sqrt_sq (exp_pos _).le]

theorem block_lower {L : ℝ} (hl : 1000 ≤ L) :
    blockSize L ≤ ((disk (blockSize L)).card : ℝ) :=
  disk_lower (exp_pos _).le (by rw [block_sqrt]; linarith [Real.add_one_le_exp (200*L)])

theorem block_upper {L : ℝ} (hl : 1000 ≤ L) :
    ((disk (blockSize L)).card : ℝ) ≤ exp (415*L) := by
  apply (disk_le (one_le_exp (by linarith : 0 ≤ 400*L))).trans
  have he : 47 ≤ exp (15*L) := by linarith [Real.add_one_le_exp (15*L)]
  exact (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq
    (by rw [← exp_add,show 15*L+400*L=415*L by ring])

theorem sqrt_room {X L : ℝ} (hl : 1000 ≤ L) (hx : exp (L^200000 / 2) ≤ X) :
    exp (500*L) ≤ √X := by
  rw [← sq_le_sq₀ (exp_pos _).le (sqrt_nonneg _),sq_sqrt ((exp_pos _).le.trans hx),
    sq,← exp_add]
  refine le_trans ?_ ((large_room hl).trans hx)
  apply exp_le_exp.mpr
  have h0 : 0 ≤ L := by linarith
  have h1 : 1000 ≤ L^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 h0]

theorem sample_bound {X L : ℝ} (hl : 1000 ≤ L) (hx : exp (L^200000 / 2) ≤ X)
    {h : G} (hh : ‖ι h‖ ≤ exp (52*L)) {F : G → ℂ} (hf : ∀ t, ‖F t‖ ≤ exp L) :
    ‖sample X (blockSize L) h F - (disk (blockSize L)).card * (∑ t ∈ disk X, F t)‖ ≤
      2 * exp (-(119*L)) * X * (disk (blockSize L)).card := by
  have hL : 0 < L := by linarith
  have hX : 1 ≤ X := (one_le_exp (by positivity)).trans hx
  have hX0 := zero_le_one.trans hX
  have hs := sqrt_room hl hx
  have hd : exp (52*L) ≤ √(blockSize L) := by rw [block_sqrt]; gcongr; norm_num
  have hy : √(blockSize L) ≤ √X := by
    rw [block_sqrt]
    exact le_trans (exp_le_exp.mpr (by linarith)) hs
  apply (sample_error hX (exp_pos _).le (one_le_exp (by positivity)) hd hy hh (exp_pos _).le hf).trans
  have hb : 200*√(blockSize L)*exp L ≤ exp (-(119*L))*√X := by
    rw [block_sqrt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (exp_pos _).le)
    have h2 : 200 ≤ exp (180*L) := by linarith [Real.add_one_le_exp (180*L)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
      (exp_pos _).le).trans_eq (by rw [← exp_add,← exp_add,← exp_add]; ring_nf)
  have hc : 4700*exp (52*L)*exp L ≤ exp (-(119*L))*√(blockSize L) := by
    have h2 : 4700 ≤ exp (28*L) := by linarith [Real.add_one_le_exp (28*L)]
    rw [block_sqrt]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
      (exp_pos _).le).trans_eq (by rw [← exp_add,← exp_add,← exp_add]; ring_nf)
  let Y := blockSize L
  let Z := ((disk Y).card : ℝ)
  have he1 : Z * (200*√Y*√X*exp L) ≤ exp (-(119*L))*X*Z := by
    calc
      _ = (200*√Y*exp L)*√X*Z := by ring
      _ ≤ (exp (-(119*L))*√X)*√X*Z := by gcongr
      _ = _ := by rw [mul_assoc _ (√X) (√X),← sq,sq_sqrt hX0]
  have he2 : 100*exp (52*L)*√Y * (47*X*exp L) ≤ exp (-(119*L))*X*Z := by
    calc
      _ = (4700*exp (52*L)*exp L)*√Y*X := by ring
      _ ≤ (exp (-(119*L))*√Y)*√Y*X := by gcongr
      _ = exp (-(119*L))*X*Y := by
        rw [mul_assoc _ (√Y) (√Y),← sq,sq_sqrt (show 0 ≤ Y from (exp_pos _).le)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (block_lower hl) (by positivity)
  exact (add_le_add he1 he2).trans_eq (by dsimp [Z,Y]; ring)

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

theorem step_le (hl : 1000 ≤ L) (d : u.Label) {q : G} (hq : q ∈ u.Q) :
    ‖ι (u.h*q*u.tuple d)‖ ≤ exp (52*L) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (exp_pos _).le,← N_sq,N_mul,N_mul,
    N_nat,N_nat,N_nat,sq,← exp_add]
  have hm := mul_le_mul u.hh (u.qlim q hq) (by positivity) (exp_pos _).le
  exact (mul_le_mul hm (u.dlim d) (by positivity) (by positivity)).trans
    (by rw [← exp_add,← exp_add]; exact exp_le_exp.mpr (by linarith))

end ShiftGraph

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

def retained (a : Amplitude) (X : ℝ) (f g : G → ℂ) :=
  ∑ d : u.Label, ∑ q ∈ u.Q, ∑ n ∈ disk X, u.term a f g (u.tuple d) q n

lemma samples (a : Amplitude) (X Y : ℝ) (f g : G → ℂ) :
    ∑ t ∈ disk X, u.blockSum a (disk Y) t f g =
      ∑ d : u.Label, ∑ q ∈ u.Q, sample X Y (u.h*q*u.tuple d) (u.term a f g (u.tuple d) q) := by
  unfold blockSum sample
  rw [sum_comm]
  trans ∑ i ∈ disk Y, ∑ d : u.Label, ∑ q ∈ u.Q, ∑ t ∈ disk X,
    if i + u.h*q*u.tuple d ∈ disk Y then u.term a f g (u.tuple d) q (i+t) else 0
  · apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma average_error (hl : 1000 ≤ L) (hlog : 1000 * log L ≤ L)
    {X : ℝ} (hx : exp (L^200000 / 2) ≤ X)
    {a : Amplitude} (ha : PhaseBound a) {f g : G → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    L * ‖(∑ t ∈ disk X, u.blockSum a (disk (blockSize L)) t f g) -
        (disk (blockSize L)).card * u.retained a X f g‖ ≤ X * (disk (blockSize L)).card := by
  have hx0 := (exp_pos _).le.trans hx
  have hL : 0 ≤ L := by linarith
  rw [u.samples]
  unfold retained
  rw [mul_sum,←sum_sub_distrib]
  simp_rw [mul_sum (s:=u.Q),← sum_sub_distrib]
  have he := u.family_bound hl
    (fun d q => sample X (blockSize L) (u.h*q*u.tuple d) (u.term a f g (u.tuple d) q) -
      (disk (blockSize L)).card * ∑ t ∈ disk X, u.term a f g (u.tuple d) q t)
    (C := 2 * exp (-(119*L)) * X * (disk (blockSize L)).card) (by positivity)
    (fun d q hq => sample_bound hl hx (u.step_le hl d hq) (u.term_le hl hlog ha hf hg _ _))
  refine (mul_le_mul_of_nonneg_left he hL).trans ?_
  have ht : 2 * L ≤ exp (14*L) := by linarith [Real.add_one_le_exp (14*L)]
  calc
    _ = 2 * L * (exp (105*L) * exp (-(119*L))) * X * (disk (blockSize L)).card := by ring
    _ ≤ exp (14*L) * (exp (105*L) * exp (-(119*L))) * X * (disk (blockSize L)).card := by
      gcongr
    _ = _ := by
      rw [← exp_add,← exp_add,show 14*L+(105*L+ -(119*L)) = 0 by ring,exp_zero,one_mul]

theorem eventually_retained :
    ∀ᶠ L : ℝ in atTop, ∀ (u : ShiftGraph L) (X : ℝ), exp (L ^ 200000 / 2) ≤ X →
      ∀ (a : Amplitude), PhaseBound a → ∀ f g : G → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      L * ‖u.retained a X f g‖ ≤ 143 * (threshold u.J : ℝ) * X * padMass u.data.Q := by
  filter_upwards [eventually_block,eventually_log_thousand,eventually_ge_atTop (1000:ℝ)]
    with L hb hlog hl
  intro u X hx a ha f g hf hg
  let S := disk (blockSize L)
  have hS : 0 < (S.card:ℝ) := (exp_pos _).trans_le (block_lower hl)
  have hL : 0 ≤ L := by linarith
  have hx0 := (exp_pos _).le.trans hx
  have he := u.average_error hl hlog hx ha hf hg
  have hm := hb u X hx S (block_upper hl) a ha f g hf hg
  have hd' := norm_sub_norm_le ((S.card:ℂ)*u.retained a X f g)
    (∑ t ∈ disk X, u.blockSum a S t f g)
  rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at hd'
  have he' := (mul_le_mul_of_nonneg_left hd' hL).trans he
  have hsmall : X * (S.card:ℝ) ≤ (threshold u.J : ℝ) * X * padMass u.data.Q * (S.card:ℝ) := by
    apply mul_le_mul_of_nonneg_right _ hS.le
    have h1 := le_mul_of_one_le_left hx0 (threshold_one u.J)
    exact h1.trans (le_mul_of_one_le_right (hx0.trans h1) (padMass_one _))
  apply le_of_mul_le_mul_right _ hS
  linarith only [he',hm,hsmall]

end ShiftGraph
