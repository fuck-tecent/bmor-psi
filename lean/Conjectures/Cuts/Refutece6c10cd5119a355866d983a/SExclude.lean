import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SNecessary
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma log_inc {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) :
    log x - log m ≤ (x-m)/m := by
  have h := log_le_sub_one_of_pos (div_pos (hm.trans_le hx) hm)
  rw [log_div (hm.trans_le hx).ne' hm.ne'] at h
  rwa [sub_div,div_self hm.ne']

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma xlog_inc {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hu : x ≤ 256) :
    x*log x - m*log m ≤ 7*(x-m) := by
  have hl := mul_le_mul_of_nonneg_left (log_inc hm hx) hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at hl
  have hh := (log_le_log (hm.trans_le hx) hu).trans log256.le
  linarith only [hl, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hx)]

namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma rank_start {q r : ℕ} (hw : P.IsPower q) (hb : P.BigFactor)
    (hq : 1 < q) (hr : q*r ≤ (q-1)*P.n) :
    r < P.base.card := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.n_pos
  have h1 := P.ht_gt hw hb (by omega)
  by_contra! hh
  have he : q*P.base.card ≤ (q-1)*P.n :=
    le_trans (Nat.mul_le_mul_left q hh) hr
  have he' : (q:ℝ)*(P.base.card:ℝ) ≤ ((q:ℝ)-1)*P.n := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.le,Nat.cast_one] at hh
    exact hh
  linarith only [mul_lt_mul_of_pos_left h1 hn,
    mul_le_mul_of_nonneg_right he' P.ht_pos.le,
    mul_le_mul_of_nonneg_left P.card_lower hq'.le]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma rank_next {r : ℕ} {m h : ℝ}
    (hm : 0 < m) (hmin : m ≤ P.n) (hu : P.n ≤ 255)
    (h₀ : 7 ≤ h) (hL : h ≤ P.ht) (hr : (r:ℝ) ≤ m) (ht : m*log m < (m-r)*h) :
    r < P.base.card := by
  have hlog := xlog_inc hm hmin (by exact_mod_cast (show P.n ≤ 256 by omega))
  by_contra! hh
  have hcard : (P.base.card:ℝ) ≤ r := by exact_mod_cast hh
  have h1 := mul_le_mul_of_nonneg_right hcard P.ht_pos.le
  have h2 := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ (P.n:ℝ)-r by linarith)
  have h3 := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hmin)
  linarith only [h1,h2,h3,P.card_lower,hlog,ht]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem square_height (hw : P.IsPower 2) (hb : P.BigFactor)
    (hm : 109 ≤ P.n) (hu : P.n ≤ 255) : 11.4 ≤ P.ht := by
  have h0 := P.rank_start (r:=54) hw hb (by norm_num) (by omega)
  have h1 := P.rank_ht (z:=257) hw hb (by norm_num) (by norm_num) (by rw [primeCount256]; exact h0)
  norm_num at h1
  have h2 : 11 ≤ P.ht := by linarith [log257]
  have h3 := P.rank_next (r:=62) (m:=109) (by norm_num) (by exact_mod_cast hm) hu
    (by norm_num) h2 (by norm_num) (by norm_num; linarith [log109])
  have h4 := P.rank_ht (z:=307) hw hb (by norm_num) (by norm_num) (by rw [primeCount306]; exact h3)
  norm_num at h4
  linarith [log307]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem cube_height (hw : P.IsPower 3) (hb : P.BigFactor)
    (hm : 38 ≤ P.n) (hu : P.n ≤ 255) : 14 ≤ P.ht := by
  have h0 := P.rank_start (r:=25) hw hb (by norm_num) (by omega)
  have h1 := P.rank_ht (z:=101) hw hb (by norm_num) (by norm_num) (by rw [primeCount100]; exact h0)
  norm_num at h1
  have h2 : 13.8 ≤ P.ht := by linarith [log101]
  have h3 := P.rank_next (r:=27) (m:=38) (by norm_num) (by exact_mod_cast hm) hu
    (by norm_num) h2 (by norm_num) (by norm_num; linarith [log38])
  have h4 := P.rank_ht (z:=107) hw hb (by norm_num) (by norm_num) (by rw [primeCount106]; exact h3)
  norm_num at h4
  linarith [log107]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem high_height {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor)
    (hq : 5 ≤ q) : 17.5 ≤ P.ht := by
  have h1 : log 34 ≤ log P.n := log_le_log (by norm_num) (by exact_mod_cast P.hn)
  have h2 : (5:ℝ) ≤ q := by exact_mod_cast hq
  linarith only [P.ht_gt hw hb (by omega), log34low,h1,
    mul_le_mul_of_nonneg_right h2 (log_natCast_nonneg P.n)]

end AP
end Step672
end

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma endpoint {m t h c b s u v x : ℝ}
    (hm : 0 < m) (hmx : m ≤ x) (hx : x ≤ 256) (ht : 0 ≤ t) (hb : b ≤ h)
    (hs : 0 < s) (hs' : s^2 ≤ m) (hu : 0 ≤ u) (hu' : m ≤ u^2) (hv : log m ≤ v)
    (hstart : (t*u-1)*(h-b) + v + 1 < m*(h-v-c))
    (hslope : 7 + 1/m + t*(h-b)/(2*s) ≤ h-c) :
    (t*√x-1)*(h-b)+log x+1 < x*(h-log x-c) := by
  have ht' : 0 ≤ t*(h-b) := mul_nonneg ht (sub_nonneg.mpr hb)
  have h0 : (t*√m-1)*(h-b)+log m+1 < m*(h-log m-c) := by
    have hsm : √m ≤ u := (sqrt_le_iff.mpr ⟨hu,hu'⟩)
    linarith only [hv,hstart,mul_le_mul_of_nonneg_left hsm ht',
      mul_le_mul_of_nonneg_left hv hm.le]
  have hl := log_inc hm hmx
  rw [div_eq_inv_mul] at hl
  have hsec : 2*s*(√x-√m) ≤ x-m := by
    have hs0 : s ≤ √m := (le_sqrt hs.le hm.le).mpr hs'
    have hsm : √m ≤ √x := sqrt_le_sqrt hmx
    have h' := mul_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr hsm)
    nlinarith only [h',sq_nonneg (√x-√m),sq_sqrt hm.le,sq_sqrt (hm.trans_le hmx).le]
  have hq : t*(h-b)*(√x-√m) ≤ t*(h-b)/(2*s)*(x-m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsec ht']
  rw [one_div] at hslope
  have hst := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hmx)
  linarith only [h0,xlog_inc hm hmx hx,hl,hq,hst]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma square_endpoint {x : ℝ} (hm : 109 ≤ x) (hx : x ≤ 256) :
    (rate false * √x - 1) * (11.4 - saving false) + log x + 1 <
      x*(11.4-log x-smallCost false) := by
  apply endpoint (s:=10) (u:=10.5) (v:=4.7) (by norm_num) hm hx <;>
    first | exact log109.le | norm_num [rate, saving, smallCost]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma cube_endpoint {x : ℝ} (hm : 38 ≤ x) (hx : x ≤ 256) :
    (rate true * √x - 1) * (14 - saving true) + log x + 1 <
      x*(14-log x-smallCost true) := by
  apply endpoint (s:=6) (u:=6.17) (v:=3.64) (by norm_num) hm hx <;>
    first | exact log38.le | norm_num [rate, saving, smallCost]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma high_endpoint {x : ℝ} (hm : 34 ≤ x) (hx : x ≤ 256) :
    (rate true * √x - 1) * (17.5 - saving true) + log x + 1 <
      x*(17.5-log x-smallCost true) := by
  apply endpoint (s:=5.5) (u:=5.9) (v:=3.55) (by norm_num) hm hx <;>
    first | exact log34.le | norm_num [rate, saving, smallCost]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma long_endpoint (b : Bool) {n : ℕ} (hn : 256 ≤ n) :
    (limitT b n - 1) * (2*log n - saving b) + log n + 1 <
      n * (2*log n - log n - log 4) := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 34 ≤ n := by omega
  have hlog : 4*log 4 ≤ log n := by
    have h : (4:ℝ)^4 ≤ n := by norm_num; exact hn
    have h' := log_le_log (by norm_num) h
    rw [log_pow] at h'
    norm_num at h'
    exact h'
  have hl := logn_lower hu
  have hs : 16 ≤ √(n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have ht : 2 * limitT b n < (3/4)*(n:ℝ) := by
    have ht' := mul_le_mul_of_nonneg_right (rate_bounds b).2 (sqrt_nonneg (n:ℝ))
    unfold limitT
    nlinarith [sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  have hp := mul_nonneg (sub_nonneg.mpr (limit_gt b hu).le) (saving_ge b)
  linarith only [hl,hp,mul_lt_mul_of_pos_right ht (show 0 < log n by linarith),
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ) by positivity)]

end Step672
end

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma contradiction (b : Bool) {q : ℕ} (hw : P.IsPower q)
    (hq : 2 ≤ q) (hb : P.BigFactor) (ho : b = true → 3 ≤ q)
    {H c : ℝ} (hH : H ≤ P.ht) (hc : P.cost b ≤ c * P.n)
    (hg : (limitT b P.n - 1) * (H-saving b) + log P.n + 1 <
      P.n * (H-log P.n-c)) : False := by
  have h := P.necessary (@Spectral.inequality) b hw hq hb ho
  have hm : 0 ≤ (P.n:ℝ) - (limitT b P.n - 1) := by linarith [(limit_bounds b P.hn).2]
  linarith only [h,hc,hg,mul_nonneg hm (sub_nonneg.mpr hH)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem excluded {q : ℕ} (hb : P.BigFactor) (hq : 2 ≤ q)
    (cases : (q = 2 ∧ 109 ≤ P.n) ∨ (q = 3 ∧ 38 ≤ P.n) ∨ 5 ≤ q) :
    ¬ P.IsPower q := by
  intro hw
  by_cases ht : 256 ≤ P.n
  · exact P.contradiction false hw hq hb (by simp) (P.ht_ge_two hw hb hq)
      (P.total_cost false) (long_endpoint false ht)
  have hu : P.n ≤ 255 := by omega
  have hx : (P.n:ℝ) ≤ 256 := by exact_mod_cast (show P.n ≤ 256 by omega)
  rcases cases with (⟨rfl,hmin⟩|⟨rfl,hmin⟩|hmin)
  · exact P.contradiction false hw hq hb (by simp) (P.square_height hw hb hmin hu)
      (P.small_cost false hu) (square_endpoint (by exact_mod_cast hmin) hx)
  · exact P.contradiction true hw hq hb (by simp) (P.cube_height hw hb hmin hu)
      (P.small_cost true hu) (cube_endpoint (by exact_mod_cast hmin) hx)
  · exact P.contradiction true hw hq hb (fun _ => by omega) (P.high_height hw hb hmin)
      (P.small_cost true hu) (high_endpoint (by exact_mod_cast P.hn) hx)

end AP
end Step672
end

end
