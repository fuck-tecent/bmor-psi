import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TierCost
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SExclude

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open OAI.NumberTheory.Beal.Cyclic
open scoped Matrix BigOperators Classical
open Finset
open Step672 (mass mass_nonneg deposit deposit_nonneg metric size metric_det size_pos)

open Step672 (comparison_fee frame_spectral)
open Tier

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma spec_right (b : Tier) {n : ℕ} (hn : 12 ≤ n) (L : ℝ) :
    let T := b.window n
    let I := freq T (b.window_gt (by omega))
    I.width * (2*L - log ((n:ℝ)/2) + 2*I.len + 4*theta I) ≤
      2*((T-1)*(L-b.save) + log n/2 + 2.68) := by
  let T := b.window n
  let I := freq T (b.window_gt (by omega))
  have ht : 1<T := b.window_gt (by omega)
  have hle : log T ≤ 1.68+log n/2 := by
    have g : 0 < b.rate := by linarith [b.rate_bounds.1]
    unfold T window
    rw [log_mul g.ne' (by positivity),log_sqrt (by positivity)]
    exact add_le_add_left (le_trans (log_le_log g b.rate_bounds.2) Step672.log163.le) _
  have hw : I.width = T-1 := by simp [I,Band.width,freq]
  have hl : I.len = log T := by simp [I,Band.len,freq]
  have hθ : 4 * theta I =
      2*(T/(T-1)*log T-log (T-1) - (eulerMascheroniConstant+log (2*π))) := by
    have hlog : log (2*π*exp 1) = log (2*π) + 1 := by
      rw [log_mul (by positivity) (by positivity), log_exp]
    simp only [theta,I,freq,one_div,inv_inv,hlog]
    ring
  change I.width * (2*L - _ + 2*I.len + 4*theta I) ≤ _
  rw [hw,hl,hθ]
  have h := mul_le_mul_of_nonneg_left (b.scale (show 10≤n by omega)) (sub_pos.mpr ht).le
  unfold T at *
  linarith only [h, hle, comparison_fee ht]

namespace AP
variable (P : AP)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem local_tier (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : b.bound ≤ q)
    (hn : 12 ≤ P.n) (p : ℕ) (hp : p ∈ P.base) :
    let F := P.mark b p
    2*((1+bonus P.n (P.idx p))*P.wt p-b.charge P.n p) ≤
      F.psi (freq (b.window P.n) (b.window_gt (by omega))) -
        F.w * F.fee (metric P.n (size P.a P.d P.n)) := by
  dsimp only
  unfold mark
  split
  · next h =>
      let F := b.active p (P.e p) (P.idx p)
      have t := Tier.two_layers F (b.window_bounds (show 10≤P.n by omega)).1
        (b.window_gt (by omega)) (b.depth_bounds (P.e p)).1 (b.depth_bounds _).2 rfl rfl
      rw [b.fee_log _ _ (by omega)] at t
      have c := P.active_cost b hw hq hp h.2
      have a := fee_bonus F (i:=P.idx p) rfl rfl P.n_pos (P.idx_le p)
        (size_pos P.a P.d P.n)
      have r := mul_le_mul_of_nonneg_left a F.w_nonneg
      change 2*P.wt p ≤ F.psi _ - 2*P.wt p*(log P.n/2-log (b.feeRatio (P.e p))) at t
      change 2*P.wt p * _ ≤ 2*P.wt p * _ at r
      change _ ≤ F.psi _ - 2*P.wt p*_
      linarith only [t,c,r]
  · next h =>
      have hu : ¬ 2 ≤ P.e p := fun h' => h ⟨hp,h'⟩
      have he : P.e p = 1 := by have := P.e_pos hp;omega
      have hl := P.idle_cost b hw hq hn hp he
      have hz : P.idle.Null := ⟨rfl,rfl,rfl⟩
      rw [hz.psi_eq_zero,hz.1,zero_mul]
      linarith only [hl]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem tier_necessary (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : b.bound ≤ q)
    (hb : P.BigFactor) (hn : 12 ≤ P.n) (hu : P.n ≤ 255) (h9 : 9 ≤ P.ht) :
    (1.2*P.n-0.02)*P.ht - (21/16)*P.n*log P.n - b.cost*P.n ≤
      (b.window P.n - 1)*(P.ht-b.save) + log P.n/2 + 2.68 := by
  let I := freq (b.window P.n) (b.window_gt (by omega))
  have hl := sum_le_sum (s:=P.base) (P.local_tier b hw hq hn)
  rw [← mul_sum, sum_sub_distrib] at hl
  have hh := frame_spectral (@Spectral.inequality) P.a P.d P.n P.hd (by omega) P.cop
    I P.base (P.mark b) P.prime (P.mark_null b)
      (P.balanced b hw (b.two.trans hq) hb hn hu h9) (P.mark_fits b)
  rw [← P.cast_top] at hh
  have h := (hl.trans hh).trans (spec_right b hn P.ht)
  exact le_trans (sub_le_sub (P.weighted_mass (by omega))
    (charge_total b _ P.prime hu)) (le_of_mul_le_mul_left h (by norm_num))

end AP
end Next672
end

end

section

noncomputable section
namespace Next672
open Real

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma xlog109 {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hu : x ≤ 109) :
    x*log x - m*log m ≤ 5.7*(x-m) := by
  have hl := mul_le_mul_of_nonneg_left (Step672.log_inc hm hx) hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at hl
  have hh := (log_le_log (hm.trans_le hx) hu).trans Step672.log109.le
  linarith only [hl, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hx)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def GapRoom (t h c b x : ℝ) : Prop :=
    (t*√x-1)*(h-b) + log x/2 + 2.68 <
      (1.2*x-0.02)*h - (21/16)*x*log x - c*x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma tier_point {m t h c b s u v x L : ℝ}
    (hm : 0 < m) (hx : m ≤ x) (hupp : x ≤ 109) (ht : 0 ≤ t) (hb : b ≤ h)
    (hs : 0 < s) (hs' : s^2 ≤ m) (hu : 0 ≤ u) (hu' : m ≤ u^2) (hv : log m ≤ v)
    (hmass : t*u-1 ≤ 1.2*m-0.02) (hh : t ≤ 2.4*s)
    (hstart : (t*u-1)*(h-b)+v/2+2.68 < (1.2*m-0.02)*h-(21/16)*m*v-c*m)
    (hslope : (21/16)*5.7+1/(2*m)+t*(h-b)/(2*s) ≤ 1.2*h-c)
    (hL : h ≤ L) : GapRoom t L c b x := by
  have lt : 0 ≤ t*(L-b) := mul_nonneg ht (by linarith)
  have start : (t*√m-1)*(L-b)+log m/2+2.68 <
      (1.2*m-0.02)*L-(21/16)*m*log m-c*m := by
    have sm := sqrt_le_iff.mpr (show 0 ≤ u ∧ m ≤ u^2 from ⟨hu,hu'⟩)
    linarith only [hstart,hv,mul_le_mul_of_nonneg_left sm lt,mul_le_mul_of_nonneg_left hv hm.le,
      mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr hL)]
  have slope : (21/16)*5.7+1/(2*m)+t*(L-b)/(2*s) ≤ 1.2*L-c := by
    have e : t*(L-h)/(2*s) ≤ 1.2*(L-h) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hL)]
    rw [show t*(L-b)=t*(h-b)+t*(L-h) by ring,add_div]
    linarith only [hslope,e]
  have hsec : 2*s*(√x-√m) ≤ x-m := by
    have hs0 : s ≤ √m := (le_sqrt hs.le hm.le).mpr hs'
    have hsm : √m ≤ √x := sqrt_le_sqrt hx
    have h' := mul_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr hsm)
    nlinarith only [h',sq_nonneg (√x-√m),sq_sqrt hm.le,sq_sqrt (hm.trans_le hx).le]
  have hq : t*(L-b)*(√x-√m) ≤ t*(L-b)/(2*s)*(x-m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsec lt]
  have hl : log x/2-log m/2 ≤ 1/(2*m)*(x-m) := by
    rw [div_mul_eq_mul_div,one_mul,←sub_div,div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (Step672.log_inc hm hx) (by norm_num)
  have hst := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr hx)
  unfold GapRoom
  linarith only [start,xlog109 hm hx hupp,hl,hq,hst]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem AP.room (P : AP) (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : b.bound ≤ q)
    (hb : P.BigFactor) (hn : 12 ≤ P.n) (hu : P.n ≤ 109) (h9 : 9 ≤ P.ht)
    (ok : GapRoom b.rate P.ht b.cost b.save P.n) : False :=
  ok.not_ge (P.tier_necessary b hw hq hb hn (by omega) h9)
end Next672
end

end
