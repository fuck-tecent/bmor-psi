import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.PrimeBudget
import Conjectures.Goldbach.C1SmoothMellinTransfer.Growth

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


def steps (l : ℝ) := ⌊log l / 16⌋₊
def height (B l : ℝ) := B + log (8*l)

lemma tendsto_steps : Tendsto steps atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<16))
lemma tendsto_scale : Tendsto scaleH atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<200))

lemma room_large {l : ℝ} (hl : 10^6 ≤ l) (hh : 1000 ≤ log l) :
    exp (100*steps l) ≤ scaleH l := by
  have hp : 0 < l := by linarith
  have hs := Nat.floor_le (by linarith : 0 ≤ log l/16)
  have h1 := root_log hp hh
  have h2 : 100*√l ≤ l := by
    nlinarith [Real.sq_sqrt hp.le]
  rw [scaleH,Real.exp_le_exp,steps]
  linarith

lemma height_high {B l : ℝ} (hl : 10^6 ≤ l) (hb : B ≤ l) :
    height B l ≤ scaleH l := by
  have hp : 0 < l := by linarith
  have hi := Real.pow_div_factorial_le_exp (l/200) (by positivity) 2
  norm_num [Nat.factorial] at hi
  rw [height,scaleH]
  nlinarith [Real.log_le_self (by positivity : (0:ℝ) ≤ 8*l)]

lemma height_low {B l : ℝ} (hp : 0 < l) (hb : 1 ≤ B) :
    log l ≤ height B l := by
  rw [height]
  linarith [Real.log_le_log hp (by linarith : l ≤ 8*l)]

lemma speed_small {B l : ℝ} (hp : 0 < l) (hh : 10000 ≤ log l) (hb : 1 ≤ B)
    (t : ℝ) (ht : height B l ≤ |t|) :
    speed (steps l) t ≤ 1/scaleH l^8000 := by
  have hm : (steps l:ℝ) ≤ log l/16 := Nat.floor_le (by linarith)
  have ha : 80*l ≤ exp (3*|t|-63/2*(steps l:ℝ)) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_self (by norm_num : 0 ≤ (80:ℝ)),height_low hp hb]
  rw [speed,scaleH,← Real.exp_nat_mul,one_div (exp _),← Real.exp_neg,Real.exp_le_exp]
  push_cast
  linarith only [ha]

lemma stage_eventual {w : ℝ → ℝ} (hw : Valid w) {B : ℝ} (hb : 1 ≤ B) :
    ∀ᶠ l : ℝ in atTop, ∀ N : ℕ, 0 < N → log N = exp l →
      Stage w N (steps l) (scaleH l) (height B l) := by
  filter_upwards [eventually_ge_atTop ((10:ℝ)^6),eventually_ge_atTop B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10000),
    tendsto_scale.eventually big_eventual,tendsto_steps.eventually hw.large,
    tendsto_scale.eventually fit_atTop] with l hl hB hh b h fit
  intro N hN eL
  have hp : 0 < l := by linarith
  have hu := height_low hp hb
  have hm : (steps l:ℝ) ≤ log l/16 := Nat.floor_le (by linarith)
  exact ⟨h _ b (room_large hl (by linarith)),fit,hN,eL.trans (pow_scale l).symm,
    by linarith,height_high hl hB,by linarith,speed_small hp hh hb⟩

end SmoothCOne
