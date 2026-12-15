import Mathlib
import Main
import Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds
import Conjectures.Goldbach.RhSchoenfeldPiAssembly

/- We bound the two side intervals together. Beyond 2^20, prime ranks and
reverse ranks put all pairs in two triangular strips. Up to that threshold,
a dyadic partition uses a certified sieve and upper bounds for each slice.
The finite computation is reduced in the kernel. -/

namespace Band
open Real
noncomputable def lin (x : ℝ) := (∫ u in (2 : ℝ)..x, 1 / Real.log u) + (Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)))
noncomputable def pc (x:ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊:ℝ)
def sch : Prop := ∀ x : ℝ, 2657 ≤ x → |pc x - lin x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi)

def ros : Prop := ∀ n : ℕ, 17 ≤ n → (n:ℝ)/Real.log n < (Nat.primeCounting n:ℝ) ∧ (Nat.primeCounting n:ℝ) < 1.25506*((n:ℝ)/Real.log n)
end Band

namespace Band
open Finset

theorem ros_ok : ros := by
  intro n hn
  let _ := Classical.propDecidable
  have h := Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds n hn
  have he : ((Finset.Icc 2 n).filter Nat.Prime).card = n.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    congr 1
    ext p
    rw [mem_filter,mem_Icc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
  rw [he] at h
  rw [show (1.25506:ℝ) = 125506 / 100000 by norm_num]
  exact h

end Band

namespace Band

theorem sch_ok : sch := by
  intro x hx
  have h := Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re x hx
  have he : ((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card =
      Nat.primeCounting ⌊x⌋₊ := Nat.primesLE_card_eq_primeCounting _
  rw [he] at h
  exact h

end Band

namespace Band
open Real

theorem large_size {N : ℝ} (hn : 1048576 ≤ N) :
    70000 ≤ N / Real.log N ∧ 13.8 ≤ Real.log N ∧
      ∀ x : ℝ, 2657 ≤ x → x ≤ N →
        Real.sqrt x * Real.log x / (8 * Real.pi) ≤ 0.008 * (N / Real.log N) := by
  have h : 0 < N := by linarith
  have hL : 20 * log 2 ≤ log N := by
    simpa using log_le_log (by norm_num : (0:ℝ) < 2^20) (by norm_num; exact hn : (2:ℝ)^20 ≤ N)
  have hl : 13.8 ≤ log N := by linarith [log_two_gt_d9]
  have hp : 0 < log N := by linarith
  have hs : 1024 ≤ √N := by
    simpa using sqrt_le_sqrt (show (1024:ℝ)^2 ≤ N by norm_num; exact hn)
  have ht : 32 ≤ √(√N) := by
    simpa using sqrt_le_sqrt (show (32:ℝ)^2 ≤ √N by norm_num; exact hs)
  have hu := log_le_sub_one_of_pos (show 0 < √(√N)/2^5 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_sqrt (by positivity),log_sqrt h.le] at hu
  norm_num at hu
  have hb : log N ≤ 14 * √(√N)/32 := by linarith [log_two_lt_d9]
  have hv := sq_sqrt (sqrt_nonneg N)
  have hw := sq_sqrt h.le
  refine ⟨(le_div_iff₀ hp).mpr ?_,hl,?_⟩
  · nlinarith only [hb, ht, hv, hw, hs]
  intro x hx hxN
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (sqrt_le_sqrt hxN) (log_le_log (by linarith) hxN)
      (log_nonneg (by linarith)) (sqrt_nonneg N)) (by positivity))
  have hd : (log N)^2 ≤ 0.064 * π * √N := by
    nlinarith only [sq_le_sq₀ hp.le (by positivity) |>.mpr hb, hv,
      mul_le_mul_of_nonneg_right pi_gt_three.le (sqrt_nonneg N)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hd (sqrt_nonneg N),
    congrArg (fun y => π*y) hw]
end Band

namespace Band
open Real

private noncomputable def primLi (u : ℝ) : ℝ :=
  u / log u + u / log u ^ 2 + 2 * (u / log u ^ 3) + 12 * (u / log u ^ 4)

private lemma log_anchor : 8.3 ≤ log 4096 ∧ log 4096 ≤ 8.4 := by
  rw [show (4096:ℝ) = 2^12 by norm_num, log_pow]
  norm_num
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

private lemma anchor_li (hs : sch) (hr : ros) : lin 4096 ≤ primLi 4096 + 100 := by
  have hp := (hr 4096 (by decide)).2
  have hpi : pc 4096 ≤ 620 := by
    unfold pc
    rw [show ⌊(4096:ℝ)⌋₊ = 4096 by norm_num]
    rw [Nat.cast_ofNat] at hp
    have hb : (4096:ℝ) / log 4096 ≤ 4096 / 8.3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) log_anchor.1
    linarith
  have he : lin 4096 - pc 4096 ≤ 23 := by
    rw [← neg_sub]
    refine le_trans (neg_le_abs _) ((hs _ (by norm_num)).trans ?_)
    rw [show Real.sqrt 4096 = 64 by norm_num]
    have hp' : (3:ℝ) < Real.pi := Real.pi_gt_three
    apply (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).mpr
    linarith only [hp',log_anchor.2]
  have h : 0 < log 4096 := by linarith [log_anchor.1]
  have h1 : (4096:ℝ)/8.4 ≤ 4096/log 4096 := div_le_div_of_nonneg_left
    (by norm_num) h log_anchor.2
  have h2 : (4096:ℝ)/8.4^2 ≤ 4096/(log 4096)^2 := div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_left₀ h.le log_anchor.2 2)
  unfold primLi
  linarith only [he,hpi,h1,h2,
    show 0 ≤ (4096:ℝ)/log 4096^3 by positivity,show 0 ≤ (4096:ℝ)/log 4096^4 by positivity]

private lemma primLi_deriv {u : ℝ} (hu : 1 < u) :
    HasDerivAt primLi (1/log u + (6*log u-48)/log u^5) u := by
  have h₁ := Real.log_pos hu
  have h₀ : 0 < u := by linarith
  have hd (k : ℕ) := (hasDerivAt_id' u).div ((Real.hasDerivAt_log h₀.ne').pow k)
    (pow_ne_zero k h₁.ne')
  convert (((hd 1).add (hd 2)).add ((hd 3).const_mul 2)).add ((hd 4).const_mul 12) using 1
  · ext; simp [primLi]
  · norm_num
    field_simp
    ring

private lemma primLi_bound (x : ℝ) (hx : 4096 ≤ x) :
    lin x - lin 4096 ≤ primLi x - primLi 4096 := by
  let f := fun u : ℝ => 1/log u
  let g := fun u : ℝ => 1/log u + (6*log u-48)/log u^5
  have hf {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) : ContinuousOn f (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hb]
    intro u hu
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith [hu.1]))
      (Real.log_pos (ha.trans_le hu.1)).ne').continuousWithinAt
  have hg : ContinuousOn g (Set.uIcc 4096 x) := by
    rw [Set.uIcc_of_le hx]
    intro u hu
    have h : 1 < u := by linarith only [hu.1]
    have hl := Real.continuousAt_log (by linarith : u ≠ 0)
    have hp := (Real.log_pos h).ne'
    exact ((continuousAt_const.div hl hp).add
      (((continuousAt_const.mul hl).sub continuousAt_const).div (hl.pow 5)
        (pow_ne_zero _ hp))).continuousWithinAt
  have he : (∫ t in (4096:ℝ)..x, g t) = primLi x - primLi 4096 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hg.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact fun t ht => primLi_deriv (by linarith [ht.1])
  have h₁ := (hf (show (1:ℝ) < 4096 by norm_num) hx).intervalIntegrable (μ := MeasureTheory.volume)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf (a := 2) (by norm_num) (by norm_num)).intervalIntegrable h₁
  have hz : lin x - lin 4096 = ∫ t in (4096:ℝ)..x, f t := by
    unfold lin; unfold f at *
    linarith only [ha]
  rw [hz,← he]
  refine intervalIntegral.integral_mono_on hx h₁ hg.intervalIntegrable fun u hu => ?_
  have hl := log_anchor.1.trans (Real.log_le_log (by norm_num) hu.1)
  exact le_add_of_nonneg_right (div_nonneg (by linarith) (pow_nonneg (by linarith) _))

private lemma li_scale {x : ℝ} (hx : 1048576 ≤ x) :
    13.8 ≤ log x ∧ 5000 ≤ x / (log x)^2 := by
  let a := log 1048576
  have ha : 13.8 ≤ a ∧ a ≤ 14 := by
    unfold a
    rw [show (1048576:ℝ) = 2^20 by norm_num, log_pow]
    norm_num
    constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]
  have hal : a ≤ log x := log_le_log (by norm_num) hx
  have h₁ := ha.1.trans hal
  have h₂ : log x ≤ a * exp ((log x - a)/2) := by
    nlinarith only [hal,ha.1, mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp ((log x - a)/2)) (by linarith [ha.1] : 0 ≤ a)]
  have h₃ : log x ^ 2 ≤ 14^2 * (x / 1048576) := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ log x)
      (h₂.trans (mul_le_mul_of_nonneg_right ha.2 (exp_pos _).le)) 2
    rw [mul_pow, sq (exp _), ← exp_add, show (log x-a)/2+(log x-a)/2 = log x-a by ring,
      exp_sub, exp_log (by linarith : 0 < x), show exp a = 1048576 by
        unfold a; rw [exp_log (by norm_num : (0:ℝ) < 1048576)]] at h
    exact h
  refine ⟨h₁, (le_div_iff₀ (pow_pos (by linarith : 0 < log x) _)).mpr ?_⟩
  linarith

theorem mean_upper (hs : sch) (hr : ros) (x : ℝ) (hx : 1048576 ≤ x) :
    lin x ≤ (1+1.23/Real.log x)*(x/Real.log x) := by
  obtain ⟨hl,hsz⟩ := li_scale hx
  have hp : 0 < log x := by linarith
  have hc : 2 / log x + 12 / log x ^ 2 ≤ 0.21 := by
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num) hl
    have h₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 12)
      (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13.8) hl 2)
    linarith only [h₂,h₃]
  have hu := mul_le_mul_of_nonneg_right hc (show 0 ≤ x / log x ^ 2 by linarith)
  have h₁ : primLi x = x/log x + (1+(2/log x+12/log x^2))*(x/log x^2) := by
    unfold primLi; ring
  have h₂ : (1 + 1.23/log x)*(x/log x) = x/log x + 1.23*(x/log x^2) := by ring
  linarith only [anchor_li hs hr,primLi_bound x (by linarith),h₁,h₂,hu,hsz]

end Band

namespace Band
open Real intervalIntegral

private lemma intrec {x N : ℝ} (hx : 2 ≤ x) (hu : x ≤ N) :
    IntervalIntegrable (fun t => 1/log t) MeasureTheory.volume x N := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  have ht' : 1 < t := by linarith [ht.1]
  exact (continuousAt_const.div (continuousAt_log (by linarith))
    (log_pos ht').ne').continuousWithinAt

private lemma lin_diff {x N : ℝ} (hx : 2 ≤ x) (hu : x ≤ N) :
    lin N - lin x = ∫ t in x..N, 1/log t := by
  unfold lin
  rw [← integral_add_adjacent_intervals (intrec le_rfl hx) (intrec hx hu)]
  ring

theorem high_int {N x : ℝ} (hn : 1048576 ≤ N) (hx : N/2 ≤ x) (hu : x ≤ N) :
    (N-x)/log N ≤ lin N - lin x ∧ lin N - lin x ≤ 1.054*(N-x)/log N := by
  have ht : 2 ≤ x := by linarith
  rw [lin_diff ht hu]
  have hl : 20 * log 2 ≤ log N := by
    simpa using log_le_log (by norm_num : (0:ℝ) < 2^20) (by norm_num; exact hn : (2:ℝ)^20 ≤ N)
  constructor
  · have h : (∫ _ in x..N, 1/log N) ≤ ∫ t in x..N, 1/log t := by
      refine integral_mono_on hu intervalIntegrable_const (intrec ht hu) fun t h => ?_
      exact one_div_le_one_div_of_le (log_pos (by linarith [h.1])) (log_le_log (by linarith [h.1]) h.2)
    rw [integral_const,smul_eq_mul,mul_one_div] at h
    exact h
  · have h : (∫ t in x..N, 1/log t) ≤ ∫ _ in x..N, 1.054/log N := by
      refine integral_mono_on hu (intrec ht hu) intervalIntegrable_const fun t h => ?_
      have hh := log_le_log (by linarith : 0 < N/2) (hx.trans h.1)
      rw [log_div (by linarith) (by norm_num)] at hh
      apply (div_le_div_iff₀ (log_pos (by linarith [h.1])) (log_pos (by linarith))).mpr
      linarith [log_two_gt_d9]
    rw [integral_const,smul_eq_mul,← mul_div_assoc,mul_comm _ (1.054:ℝ)] at h
    exact h

private lemma low_one {x N : ℝ} (hx : 2657 ≤ x) (hu : x ≤ N) :
    (N-x)*log N + 0.75*N - 1.39*x ≤ (log N)^2 * (lin N - lin x) := by
  have hx' : 2 ≤ x := by linarith
  have h : (∫ t in x..N, 2*log N-log t) ≤ ∫ t in x..N, (log N)^2*(1/log t) := by
    refine integral_mono_on hu (intervalIntegrable_const.sub intervalIntegrable_log')
      ((intrec hx' hu).const_mul _) fun t ht => ?_
    rw [mul_one_div]
    apply (le_div_iff₀ (log_pos (by linarith [ht.1]))).mpr
    linarith only [sq_nonneg (log N-log t)]
  rw [integral_sub intervalIntegrable_const intervalIntegrable_log', integral_const,
    smul_eq_mul, integral_log,integral_const_mul,← lin_diff hx' hu] at h
  have hxp : 0 < x := by linarith
  have hnp : 0 < N := by linarith
  have hb := log_le_sub_one_of_pos (show 0 < (N/4)/x by positivity)
  rw [log_div (by positivity) hxp.ne',log_div hnp.ne' (by norm_num)] at hb
  have h4 : log 4 ≤ 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  replace hb := mul_le_mul_of_nonneg_right hb hxp.le
  rw [sub_mul ((N/4)/x), div_mul_cancel₀ _ hxp.ne'] at hb
  linarith only [h,hb,mul_le_mul_of_nonneg_right h4 hxp.le]

theorem low_int {N x y : ℝ} (hn : 1048576 ≤ N) (hx : 2657 ≤ x) (hy : 2657 ≤ y)
    (hxy : x+y ≤ 0.503*N) :
    1.497*(N/log N) + 0.8*(N/log N)/log N ≤ 2*lin N - lin x - lin y := by
  have hL := log_pos (by linarith : 1 < N)
  field_simp
  linarith only [low_one hx (show x ≤ N by linarith), low_one hy (show y ≤ N by linarith),
    mul_le_mul_of_nonneg_right hxy hL.le, hn, hxy]

end Band

namespace Band
open Real

private theorem rough_rank (hr : ros) {N p : ℕ} (hp : p ≤ N) (hl : 1 ≤ log N) :
    (p:ℝ)/log N ≤ (p.primeCounting:ℝ)+17 := by
  by_cases he : 17 ≤ p
  · have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
    have hb := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) p) (log_pos h)
      (log_le_log (by linarith) (Nat.cast_le.mpr hp))
    linarith only [hb,(hr p he).1]
  · have h : (p:ℝ) < 17 := by exact_mod_cast lt_of_not_ge he
    linarith only [div_le_self (Nat.cast_nonneg (α := ℝ) p) hl,h,
      Nat.cast_nonneg (α := ℝ) p.primeCounting]

private theorem precise_rank (hs : sch) {N p : ℕ} (hn : 1048576 ≤ (N:ℝ))
    (hp : p ≤ N) (hl : 2657 ≤ p) :
    |(p.primeCounting:ℝ) - lin p| ≤ 0.008*((N:ℝ)/log N) := by
  have hup : 2657 ≤ (p:ℝ) := by exact_mod_cast hl
  have h := (hs p hup).trans ((large_size hn).2.2 p hup (Nat.cast_le.mpr hp))
  rwa [pc,Nat.floor_natCast] at h

theorem low_rank (hs : sch) (hr : ros) {N p q : ℕ} (hn : 1048576 ≤ N)
    (hp : p ≤ N) (hq : q ≤ N) (he : N ≤ 4*(p+q)) (hf : 2*(p+q) ≤ N) :
    let T := (N:ℝ)/Real.log N
    let s : ℝ := (p.primeCounting:ℝ)+q.primeCounting
    0.249*T < s ∧ s ≤ 1.35*lin N - 0.831*T := by
  have hn' : 1048576 ≤ (N:ℝ) := by exact_mod_cast hn
  obtain ⟨ht,hl,_⟩ := large_size hn'
  have h₁ : 1 ≤ log N := by linarith
  have h₀ : 0 < log N := by linarith
  dsimp only
  constructor
  · have ht' : (N:ℝ)/log N ≤ 4*((p:ℝ)/log N+(q:ℝ)/log N) := by
      rw [← add_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast he) h₀.le
    linarith only [rough_rank hr hp h₁,rough_rank hr hq h₁,ht',ht]
  · let x := max p 2657
    let y := max q 2657
    have hx : 2657 ≤ x := le_max_right _ _
    have hy : 2657 ≤ y := le_max_right _ _
    have hx' : x ≤ N := max_le hp (by omega)
    have hy' : y ≤ N := max_le hq (by omega)
    have hxy : (x:ℝ)+y ≤ 0.503*N := by
      have h : 1000*(x+y) ≤ 503*N := by unfold x y;omega
      have h' : (1000:ℝ)*(x+y) ≤ 503*N := by exact_mod_cast h
      linarith only [h']
    have hi := low_int hn' (by exact_mod_cast hx) (by exact_mod_cast hy) hxy
    have hxpc : (p.primeCounting:ℝ) ≤ x.primeCounting :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting (le_max_left _ _))
    have hypc : (q.primeCounting:ℝ) ≤ y.primeCounting :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting (le_max_left _ _))
    have hu := mean_upper hs hr N hn'
    rw [add_mul,one_mul,div_mul_eq_mul_div] at hu
    rw [mul_div_assoc (0.8:ℝ)] at hi
    rw [mul_div_assoc (1.23:ℝ)] at hu
    linarith only [hi,hu,hxpc,hypc,(abs_le.mp (precise_rank hs hn' hx' hx)).2,
      (abs_le.mp (precise_rank hs hn' hy' hy)).2,
      div_nonneg (by linarith : 0 ≤ (N:ℝ)/log N) h₀.le]

theorem high_rank (hs : sch) (_hr : ros) {N p q : ℕ} (hn : 1048576 ≤ N)
    (hp : p ≤ N) (hq : q ≤ N) (he : 3*N ≤ 2*(p+q)) (hf : 4*(p+q) ≤ 7*N) :
    let T := (N:ℝ)/Real.log N
    let s : ℝ := (p.primeCounting:ℝ)+q.primeCounting
    let u := 2*((N.primeCounting:ℝ)+1)-s
    0.2339*T+2*((N.primeCounting:ℝ)-lin N) < u ∧
      u ≤ 0.5431*T+2*((N.primeCounting:ℝ)-lin N) := by
  have hn' : 1048576 ≤ (N:ℝ) := by exact_mod_cast hn
  obtain ⟨ht,hl,_⟩ := large_size hn'
  have h₀ : 0 < log N := by linarith
  have he' : 3*(N:ℝ) ≤ 2*(p+q:ℝ) := by exact_mod_cast he
  have hf' : 4*(p+q:ℝ) ≤ 7*N := by exact_mod_cast hf
  have hp' : (p:ℝ) ≤ N := Nat.cast_le.mpr hp
  have hq' : (q:ℝ) ≤ N := Nat.cast_le.mpr hq
  obtain ⟨pa,pb⟩ := high_int hn' (by linarith) hp'
  obtain ⟨qa,qb⟩ := high_int hn' (by linarith) hq'
  obtain ⟨pc1,pc2⟩ := abs_le.mp (precise_rank hs hn' hp (by omega))
  obtain ⟨qc1,qc2⟩ := abs_le.mp (precise_rank hs hn' hq (by omega))
  dsimp only
  constructor
  · have h : 0.25*((N:ℝ)/log N) ≤ ((N:ℝ)-p)/log N + ((N:ℝ)-q)/log N := by
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hf']) h₀.le
    linarith only [h,ht,pa,qa,pc2,qc2]
  · have h : 1.054*((N:ℝ)-p)/log N + 1.054*((N:ℝ)-q)/log N ≤
        0.527*((N:ℝ)/log N) := by
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [he']) h₀.le
    linarith only [h,ht,pb,qb,pc1,qc1]

end Band

namespace Band

theorem side_algebra {T A P : ℝ} (ht : 70000 ≤ T) (ha : 0.992*T ≤ A) (ha' : A ≤ 1.09*T)
    (hp : |P-A| ≤ 0.008*T) :
    let a := 1.35*A-0.831*T
    let b := 0.249*T
    let c := 0.5431*T+2*(P-A)
    let d := 0.2339*T+2*(P-A)
    0 ≤ b ∧ 0 ≤ d ∧ b ≤ a ∧ d ≤ c ∧ a^2+c^2-b^2-d^2+3*(b+d) ≤ 0.499*P^2 := by
  dsimp only
  obtain ⟨hlo,hhi⟩ := abs_le.mp hp
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  have ht' : 0 ≤ T := by linarith
  have hu := sub_nonneg.mpr ha'
  have hv := sub_nonneg.mpr hhi
  have hw : 0 ≤ 0.1*T-(1.09*T-A) := by linarith only [ht,ha]
  have h : 0 ≤ (T-70000)*T := mul_nonneg (sub_nonneg.mpr ht) ht'
  linarith only [h,sq_nonneg T, mul_nonneg hu ht', mul_nonneg hv ht',
    mul_nonneg hu hw, mul_nonneg hu hv, sq_nonneg (0.008*T-(P-A)),hv]

end Band

namespace Band
open Finset

theorem prime_bij (N : ℕ) :
    Set.BijOn Nat.primeCounting (↑((Finset.range (N+1)).filter Nat.Prime) : Set ℕ)
       (↑(Finset.Icc 1 ((Finset.range (N+1)).filter Nat.Prime).card) : Set ℕ) := by
  let P := (range (N+1)).filter Nat.Prime
  have ht : P.card = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
  have hs : P.image Nat.primeCounting ⊆ Icc 1 P.card := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    have h := hq.two_le
    rw [mem_Icc,ht]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (fun he => by have := Nat.primeCounting_eq_zero_iff.mp he;omega),
      Nat.monotone_primeCounting (Nat.le_of_lt_succ (mem_range.mp hp))⟩
  have hlt (p q : ℕ) (h : p < q) (hq : q ∈ P) : p.primeCounting < q.primeCounting := by
    have hi := Nat.monotone_primeCounting' h
    have hpq := (mem_filter.mp hq).2
    rw [Nat.primeCounting,Nat.primeCounting]
    apply lt_of_le_of_lt hi
    simp [Nat.primeCounting', Nat.count_succ,hpq]
  have hj : Set.InjOn Nat.primeCounting (P : Set ℕ) := by
    intro p hp q hq h
    rcases lt_trichotomy p q with h'|h'|h'
    · exact ((hlt p q h' hq).ne h).elim
    · exact h'
    · exact ((hlt q p h' hp).ne h.symm).elim
  have he := eq_of_subset_of_card_le hs (by rw [card_image_of_injOn hj,Nat.card_Icc];omega)
  refine ⟨fun _ hp => hs (mem_image_of_mem _ hp),hj,?_⟩
  intro i hi
  have hi' : i ∈ Icc 1 P.card := hi
  rw [← he] at hi'
  exact mem_image.mp hi'

private def triangle (a : ℕ) :=
  ((Icc 1 a) ×ˢ (Icc 1 a)).filter fun x => x.1+x.2 ≤ a

private theorem triangle_mem {a i j : ℕ} :
    (i,j) ∈ triangle a ↔ 1 ≤ i ∧ 1 ≤ j ∧ i+j ≤ a := by
  rw [triangle,mem_filter,mem_product,mem_Icc,mem_Icc]
  omega

private theorem triangle_card (a : ℕ) :
    2 * (triangle a).card = a*(a-1) := by
  have he : (triangle a).card = ∑ i ∈ Icc 1 a, (a-i) := by
    rw [triangle,card_filter,sum_product]
    refine sum_congr rfl fun i _ => ?_
    have h : (Icc 1 a).filter (fun j => i+j ≤ a) = Icc 1 (a-i) := by
      ext
      simp only [mem_filter,mem_Icc]
      omega
    change (∑ j ∈ Icc 1 a, if i+j ≤ a then 1 else 0) = a-i
    rw [← card_filter,h,Nat.card_Icc]
    omega
  have hi : Icc 1 a = Ico 1 (a+1) := by ext; simp
  rw [he,hi,sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_comm, ← sum_range_id_mul_two]
  congr 1
  simp_rw [← Nat.sub_sub]
  exact sum_range_reflect (fun x => x) a

private theorem strip_card {P : Finset ℕ} {a b : ℕ} {r : ℕ → ℕ}
    (hr : Set.InjOn r (P : Set ℕ)) (hpos : ∀ p ∈ P, 1 ≤ r p)
    (hb : b ≤ a) :
    2*((P.product P).filter (fun x => b < r x.1 + r x.2 ∧ r x.1 + r x.2 ≤ a)).card +
      b*(b-1) ≤ a*(a-1) := by
  have hs : triangle b ⊆ triangle a := by
    rintro ⟨p,q⟩ hp
    rw [triangle_mem] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.trans hb⟩
  rw [← triangle_card b,← triangle_card a,← card_sdiff_add_card_eq_card hs,mul_add]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn (fun x => (r x.1,r x.2)) ?_ ?_
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hlo,hhi⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hp
    exact mem_sdiff.mpr ⟨triangle_mem.mpr ⟨hpos p hp,hpos q hq,hhi⟩,fun hm =>
      hlo.not_ge (triangle_mem.mp hm).2.2⟩
  · rintro ⟨p,q⟩ h ⟨u,v⟩ h' he
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp h').1
    exact Prod.ext (hr hp hu (congrArg Prod.fst he)) (hr hq hv (congrArg Prod.snd he))

theorem pairs {P H : Finset ℕ} {N a b c d : ℕ} {r : ℕ → ℕ}
    (hr : Set.BijOn r (↑P : Set ℕ) (↑(Finset.Icc 1 P.card) : Set ℕ))
    (hb : b ≤ a) (hd : d ≤ c)
    (h : ∀ p ∈ P, ∀ q ∈ P, Nat.dist (p+q) N ∈ H →
       ((b < r p + r q ∧ r p+r q ≤ a) ∨
        (d < (P.card+1-r p)+(P.card+1-r q) ∧ (P.card+1-r p)+(P.card+1-r q) ≤ c))) :
    2*((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H)).card +
      b*(b-1)+d*(d-1) ≤ a*(a-1)+c*(c-1) := by
  let f : ℕ → ℕ := fun p => P.card+1-r p
  have hr' (p) (hp : p ∈ P) : 1 ≤ r p ∧ r p ≤ P.card := mem_Icc.mp (hr.mapsTo hp)
  have hf : Set.InjOn f (P : Set ℕ) := by
    intro p hp q hq he
    apply hr.injOn hp hq
    unfold f at he
    have hp' := hr' p hp
    have hq' := hr' q hq
    omega
  let s := (P.product P).filter (fun x => b < r x.1 + r x.2 ∧ r x.1 + r x.2 ≤ a)
  let t := (P.product P).filter (fun x => d < f x.1 + f x.2 ∧ f x.1 + f x.2 ≤ c)
  have hs : 2*s.card + b*(b-1) ≤ a*(a-1) :=
    strip_card hr.injOn (fun p hp => (hr' p hp).1) hb
  have ht : 2*t.card + d*(d-1) ≤ c*(c-1) :=
    strip_card hf (fun p hp => by unfold f;have := hr' p hp;omega) hd
  have hu : (P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H) ⊆ s ∪ t := by
    rintro ⟨p,q⟩ he
    obtain ⟨hm,hbnd⟩ := mem_filter.mp he
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    rcases h p hp q hq hbnd with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h'⟩)
  have hv := (card_le_card hu).trans (card_union_le s t)
  omega

end Band

namespace Band
open Finset

private lemma rank_floor {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    ((⌊a⌋₊*(⌊a⌋₊-1):ℕ):ℝ) - ((⌊b⌋₊*(⌊b⌋₊-1):ℕ):ℝ) ≤ a^2 - b^2 + 3*b := by
  have hu : ((⌊a⌋₊*(⌊a⌋₊-1):ℕ):ℝ) ≤ a^2 := by
    rw [sq,Nat.cast_mul]
    have ht := Nat.floor_le (hb.trans h)
    exact mul_le_mul ht ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans ht) (by positivity) (hb.trans h)
  have h1 := Nat.floor_le hb
  have h2 : b - ⌊b⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one b]
  have h3 : (⌊b⌋₊:ℝ) ≤ ((⌊b⌋₊-1:ℕ):ℝ)+1 := by exact_mod_cast (show ⌊b⌋₊ ≤ ⌊b⌋₊-1+1 by omega)
  rw [Nat.cast_mul ⌊b⌋₊]
  linarith only [hu, h1, mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ b + ⌊b⌋₊),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) ⌊b⌋₊)]

theorem real_pairs {N : ℕ} {a b c d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hba : b ≤ a) (hdc : d ≤ c)
    (h : ∀ p ∈ (Finset.range (N+1)).filter Nat.Prime, ∀ q ∈ (Finset.range (N+1)).filter Nat.Prime,
      Nat.dist (p+q) N ∈ Finset.Icc (N/2+1) (3*N/4) →
        let s : ℝ := (p.primeCounting:ℝ) + q.primeCounting
        let u : ℝ := 2*((N.primeCounting:ℝ)+1)-s
        (b < s ∧ s ≤ a) ∨ (d < u ∧ u ≤ c)) :
    let P := (Finset.range (N+1)).filter Nat.Prime
    let H := Finset.Icc (N/2+1) (3*N/4)
    2*((((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H)).card):ℝ) ≤
      a^2 + c^2 - b^2 - d^2 + 3*(b+d) := by
  intro P H
  have hc : P.card = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
  have hh := pairs (N := N) (H := H) (prime_bij N)
    (Nat.floor_mono hba) (Nat.floor_mono hdc) (by
      intro p hp q hq hm
      rcases h p hp q hq hm with ⟨hl,hu⟩|⟨hl,hu⟩
      · left
        rw [Nat.floor_lt hb,Nat.le_floor_iff (hb.trans hba),Nat.cast_add]
        exact ⟨hl,hu⟩
      · right
        have hp' := Nat.monotone_primeCounting (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1))
        have hq' := Nat.monotone_primeCounting (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1))
        rw [Nat.floor_lt hd,Nat.le_floor_iff (hd.trans hdc),Nat.cast_add,show ((range (N+1)).filter Nat.Prime).card = N.primeCounting from hc,
          Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
        constructor <;> linarith only [hl,hu])
  have hi : 2*((((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H)).card):ℝ) +
      ((⌊b⌋₊*(⌊b⌋₊-1):ℕ):ℝ)+((⌊d⌋₊*(⌊d⌋₊-1):ℕ):ℝ) ≤
      ((⌊a⌋₊*(⌊a⌋₊-1):ℕ):ℝ)+((⌊c⌋₊*(⌊c⌋₊-1):ℕ):ℝ) := by exact_mod_cast hh
  linarith only [hi,rank_floor hb hba,rank_floor hd hdc]
end Band

namespace Band
open Real Finset

theorem side_large (hs : sch) (hr : ros) {N : ℕ} (hn : 1048576 ≤ N) :
    let P := (Finset.range (N+1)).filter Nat.Prime
    let H := Finset.Icc (N/2+1) (3*N/4)
    N * ((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H)).card ≤ H.card*P.card^2 := by
  intro P H
  let T := (N:ℝ) / log N
  have hn' : 1048576 ≤ (N:ℝ) := by exact_mod_cast hn
  obtain ⟨hT,hl,he⟩ := large_size hn'
  have hd : |(N.primeCounting:ℝ)-lin N| ≤ 0.008*T := by
    have h := (hs N (by linarith)).trans (he N (by linarith) le_rfl)
    simpa only [pc,Nat.floor_natCast] using h
  have hup : lin N ≤ 1.09*T := by
    apply (mean_upper hs hr _ hn').trans
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.23) (by norm_num) hl
    linarith
  have hlo : 0.992*T ≤ lin N := by
    have hlo := (hr N (by omega)).1
    unfold T
    linarith [(abs_le.mp hd).2]
  obtain ⟨hb,hd',hba,hdc,hcomp⟩ := side_algebra hT hlo hup hd
  have hcount := real_pairs (N := N) hb hd' hba hdc (by
    intro p hp q hq hm
    have h₁ := (Nat.mem_primesLE (n := N)).mp hp
    have h₂ := (Nat.mem_primesLE (n := N)).mp hq
    rw [mem_Icc,Nat.dist] at hm
    by_cases h : p+q ≤ N
    · exact Or.inl (low_rank hs hr hn h₁.1 h₂.1 (by omega) (by omega))
    · exact Or.inr (high_rank hs hr hn h₁.1 h₂.1 (by omega) (by omega)))
  have hc : P.card = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
  have hhh : 499*N ≤ 2000*H.card := by unfold H;rw [Nat.card_Icc];omega
  let B := ((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H)).card
  have hsize : 2000*B ≤ 499*P.card^2 := by
    have hb' : 2*(B:ℝ) ≤ 0.499*(N.primeCounting:ℝ)^2 := hcount.trans hcomp
    rw [← hc] at hb'
    exact_mod_cast (show (2000:ℝ)*B ≤ 499*(P.card:ℝ)^2 by linarith only [hb'])
  have ha := Nat.mul_le_mul_left N hsize
  have hz := Nat.mul_le_mul_right (P.card^2) hhh
  change N * B ≤ _
  nlinarith only [ha,hz]

end Band

namespace Band

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
    rw [step,Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i-p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

private def strike (b p : ℕ) : ℕ :=
  (((1 <<< (p * ((b - p * p) / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (p * p)

private theorem strike_spec (b p i : ℕ) (hp : 0 < p) (hi : i < b) :
    (strike b p).testBit i = true ↔ p ≤ i.sqrt ∧ p ∣ i := by
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,Nat.le_sqrt]
  refine and_congr_right fun hi' => ?_
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (Nat.sub_le_sub_right hi.le _) (Nat.lt_mul_div_succ _ hp)),
      Nat.dvd_sub_iff_left hi' (dvd_mul_right p p)]

private def composites (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | n+1 =>
    let c := composites b n
    if c.testBit (n+2) then c else c ||| strike b (n+2)

private theorem composites_spec (b i n : ℕ) (hi : i < b) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n+1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i with
  | zero =>
    have hthree : (3:ℕ) = 2^2-1 := by decide
    rw [composites,hthree,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p,hp,_,_,h⟩;omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih i hi]
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,hw⟩
        exact ⟨p,by omega,hw⟩
      · rintro ⟨p,hp,hle,hd,hp2⟩
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact ⟨p,by omega,hle,hd,hp2⟩
        have hlt := lt_of_le_of_lt (hle.trans (Nat.sqrt_le_self _)) hi
        obtain hbad|⟨q,hq,hqle,hqd,hq2⟩ := (ih _ hlt).mp h
        · omega
        · exact ⟨q,hq,(hqle.trans (Nat.sqrt_le_self _)).trans hle,dvd_trans hqd hd,hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true,ih i hi, strike_spec b _ i (by omega) hi]
      constructor
      · rintro ((h|⟨p,hp,h⟩)|⟨hs,hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p,by omega,h⟩
        · exact Or.inr ⟨n+2,le_rfl,hs,hd,by omega⟩
      · rintro (h|⟨p,hp,hs,hd,hp2⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact Or.inl (Or.inr ⟨p,by omega,hs,hd,hp2⟩)
        · exact Or.inr ⟨hs,hd⟩

def primeMask (b : ℕ) : ℕ :=
  ((1 <<< b) - 1) ^^^ (composites b b.sqrt % (1 <<< b))

theorem is_prime (b i : ℕ) (hi : i < b) :
    (primeMask b).testBit i = true ↔ Nat.Prime i := by
  simp only [primeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and, Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,composites_spec b i b.sqrt hi,Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt),?_⟩
    intro m hm hmi hd
    exact h (Or.inr ⟨m,by have := Nat.sqrt_le_sqrt hi.le;omega,hmi,hd,hm⟩)
  · rintro ⟨hi',h⟩ (hl|⟨p,_,hle,hd,hp⟩)
    · omega
    · exact h p hp hle hd

theorem primeMask_lt (b : ℕ) : primeMask b < 2^b := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  simp [primeMask,Nat.shiftLeft_eq,Nat.testBit_xor,not_lt_of_ge hi] at he

end Band

namespace Band
open Finset

private theorem low_bits (x g : ℕ) :
    x % (2 ^ g) = ∑ i ∈ range g, if x.testBit i then 2 ^ i else 0 := by
  induction g with
  | zero => simp [Nat.mod_one]
  | succ g ih =>
    rw [pow_succ, Nat.mod_mul, sum_range_succ, ih]
    by_cases h : x.testBit g = true
    · have hh : x / 2^g % 2 = 1 := by
        rw [Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, zero_add]
        exact h
      simp [hh,h]
    · have hh : x / 2^g % 2 ≠ 1 := by
        rw [ne_eq,Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, zero_add]
        exact h
      simp [show x / 2^g % 2 = 0 by omega,h]

private def lane (g r : ℕ) : ℕ :=
  (((1 <<< (16 * (g/16+1))) - 1) / 65535) <<< r

private theorem lane_spec {g i r : ℕ} (hi : i < g) (hr : r < 16) :
    (lane g r).testBit i = true ↔ i % 16 = r := by
  have hb : i-r < 16 * (g/16+1) := by omega
  unfold lane
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul]
  change r ≤ i ∧ ((2 ^ (16 * (g/16+1)) - 1) / (2^16-1)).testBit (i-r) = true ↔ _
  rw [maskBits _ _ _ (by decide) hb, Nat.dvd_iff_mod_eq_zero]
  omega

private def laneSum (x g r : ℕ) : ℕ :=
  (((x &&& lane g r) % (1 <<< g)) <<< (16-r)) % 65535

private theorem laneSum_spec (x g r : ℕ) (hg : g < 65535) (hr : r < 16) :
    laneSum x g r =
      ∑ i ∈ range g, if x.testBit i = true ∧ i % 16 = r then 1 else 0 := by
  have hu : (∑ i ∈ range g, if x.testBit i = true ∧ i % 16 = r then 1 else 0 : ℕ) < 65535 := by
    rw [sum_boole, Nat.cast_id]
    exact lt_of_le_of_lt ((card_filter_le _ _).trans_eq (card_range g)) hg
  unfold laneSum
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq,one_mul, low_bits,Finset.sum_mul]
  refine Eq.trans ?_ (Nat.mod_eq_of_lt hu)
  apply Nat.ModEq.sum
  intro i hi
  simp only [Nat.testBit_and,Bool.and_eq_true,lane_spec (mem_range.mp hi) hr]
  split
  · rename_i h
    rw [← pow_add]
    obtain ⟨q,hq⟩ : 16 ∣ i+(16-r) := by omega
    rw [hq, pow_mul]
    simpa only [one_pow] using (show 2^16 ≡ 1 [MOD 65535] by decide).pow q
  · rw [zero_mul]

private def numBitsAux (x g : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => numBitsAux x g r + laneSum x g r

private theorem numBits_spec (x g : ℕ) (hg : g < 65535) :
    numBitsAux x g 16 =
      ∑ i ∈ range g, if x.testBit i then 1 else 0 := by
  have ha (r : ℕ) : numBitsAux x g r = ∑ j ∈ range r, laneSum x g j := by
    induction r with
    | zero => simp [numBitsAux]
    | succ r ih => rw [numBitsAux,ih,sum_range_succ]
  rw [ha]
  calc
    _ = ∑ r ∈ range 16, ∑ i ∈ range g,
          if x.testBit i = true ∧ i % 16 = r then 1 else 0 :=
      sum_congr rfl (fun r hr => laneSum_spec _ _ _ hg (mem_range.mp hr))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : x.testBit i = true
      · simp [hi, Nat.mod_lt i (by decide : 0 < 16)]
      · simp [hi]

private def packBits (x g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let old := packBits x g j
    let v := (x >>> (j*g+1)) % (1 <<< g)
    let n := old % 4294967296 + numBitsAux v g 16
    n + (old <<< 32)

def table (g m : ℕ) : ℕ := packBits (primeMask (m*g+1)) g m

def look (tab j m : ℕ) : ℕ := (tab >>> (32*(m-j))) % 4294967296

def counts (g m j : ℕ) : ℕ :=
  if g < 65535 ∧ m*g+1 < 4294967296 then look (table g m) j m
  else Nat.primeCounting (j*g)

private theorem numPrimes {g m j : ℕ} (hg : g < 65535) (hj : j+1 ≤ m) :
    Nat.primeCounting (j*g) +
      numBitsAux ((primeMask (m*g+1) >>> (j*g+1)) % (1 <<< g)) g 16 =
        Nat.primeCounting ((j+1)*g) := by
  have hsum (n : ℕ) : Nat.primeCounting n =
      ∑ i ∈ range (n+1), if Nat.Prime i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id,← Nat.count_eq_card_filter_range]
    rfl
  rw [hsum,hsum, show (j+1)*g+1 = j*g+1+g by ring,sum_range_add _ (j*g+1) g]
  rw [numBits_spec _ _ hg]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hlt : j*g+1+i < m*g+1 := by
    have := Nat.mul_le_mul_right g hj
    rw [Nat.succ_mul] at this
    have := mem_range.mp hi
    omega
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,mem_range.mp hi,decide_true,
    Bool.true_and,Nat.testBit_shiftRight,is_prime _ _ hlt]

private theorem look_step {p c j n : ℕ} (h : c < 4294967296) (hj : j ≤ n) :
    look (c + (p <<< 32)) j (n+1) = look p j n := by
  unfold look
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    show 32*(n+1-j) = 32 + 32*(n-j) by omega,pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_comm p,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (show c < 2^32 from h),zero_add]

private theorem look_self (p j : ℕ) : look p j j = p % 4294967296 := by
  simp [look]

set_option maxHeartbeats 600000 in
theorem look_eq {g m j : ℕ} (hg : g < 65535) (hb : m*g+1 < 4294967296) (hj : j ≤ m) :
    look (table g m) j m = Nat.primeCounting (j*g) := by
  let x := primeMask (m*g+1)
  have hl (n : ℕ) (hn : n ≤ m) :
      ∀ j ≤ n, look (packBits x g n) j n = Nat.primeCounting (j*g) := by
    induction n with
    | zero =>
      intro j hj
      have : j = 0 := by omega
      rw [this,look_self, zero_mul,Nat.primeCounting_zero]
      change 0 % 4294967296 = 0
      exact Nat.mod_eq_of_lt (by decide)
    | succ n ih =>
      let p := packBits x g n
      have hold : p % 4294967296 = Nat.primeCounting (n*g) :=
        (look_self p n).symm.trans (ih (by omega) n le_rfl)
      have hbd : Nat.primeCounting ((n+1)*g) < 4294967296 := by
        change Nat.count Nat.Prime ((n+1)*g+1) < _
        rw [Nat.count_eq_card_filter_range]
        refine lt_of_le_of_lt ((card_filter_le _ _).trans_eq (card_range _)) ?_
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right g hn) 1) hb
      intro j hj
      change look (p % 4294967296 +
        numBitsAux ((primeMask (m*g+1) >>> (n*g+1)) % (1 <<< g)) g 16 + (p <<< 32)) j (n+1) = Nat.primeCounting (j*g)
      rw [hold,numPrimes hg hn]
      rcases lt_or_eq_of_le hj with h|rfl
      · rw [look_step hbd (by omega)]
        exact ih (by omega) _ (by omega)
      · rw [look_self,Nat.shiftLeft_eq,Nat.mul_comm p]
        change (Nat.primeCounting ((n+1)*g) + 4294967296*p) % 4294967296 = _
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hbd]
  exact hl m le_rfl j hj

theorem counts_eq {g m j : ℕ} (_hg : 0 < g) (hj : j ≤ m) :
    counts g m j = Nat.primeCounting (j*g) := by
  unfold counts
  split
  · rename_i h
    exact look_eq h.1 h.2 hj
  · rfl

end Band

namespace Band
open Finset

def slice (f : ℕ → ℕ) (k i : ℕ) : ℕ :=
  (f (i+1) - f i) * ((f ((k+2)/2-i) - f (k/4-i-2)) +
    (f (min (k+1) ((7*(k+1)+3)/4-i)) - f (min (k+1) (3*k/2-i-1))))

private def piece (g a b : ℕ) := (b*g).primesLE \ (a*g).primesLE

private theorem piece_in {g a b p : ℕ} (hp : p.Prime) (hl : a*g < p) (hu : p ≤ b*g) :
    p ∈ piece g a b :=
  mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,
    fun h => hl.not_ge (Nat.mem_primesLE.mp h).1⟩

private theorem piece_card (g a b : ℕ) (h : a ≤ b) :
    (piece g a b).card = (b*g).primeCounting - (a*g).primeCounting := by
  have hs : (a*g).primesLE ⊆ (b*g).primesLE := by
    intro p hp
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.mul_le_mul_right _ h),hp⟩
  rw [piece,card_sdiff_of_subset hs,Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private theorem slice_ineq {N g k i p q : ℕ} (_hg : 0 < g) (hl : k*g ≤ N)
    (hu : N ≤ (k+1)*g) (hp : i*g < p) (hp' : p ≤ (i+1)*g)
    (hq : 0 < q) (hq' : q ≤ N) (hx : Nat.dist (p+q) N ∈ Icc (N/2+1) (3*N/4)) :
    ((k/4-i-2)*g < q ∧ q ≤ ((k+2)/2-i)*g) ∨
    (min (k+1) (3*k/2-i-1)*g < q ∧ q ≤ min (k+1) ((7*(k+1)+3)/4-i)*g) := by
  rw [mem_Icc,Nat.dist] at hx
  rw [Nat.add_mul,one_mul] at hp'
  by_cases he : p+q ≤ N
  · left
    have ha := Nat.mul_le_mul_right g (show 4*(k/4) ≤ k by omega)
    have hb := Nat.mul_le_mul_right g (show k+1 ≤ 2*((k+2)/2) by omega)
    rw [mul_assoc] at ha hb
    rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_mul]
    omega
  · right
    have ha := Nat.mul_le_mul_right g (show 2*(3*k/2) ≤ 3*k by omega)
    have hb := Nat.mul_le_mul_right g (show 7*(k+1) ≤ 4*((7*(k+1)+3)/4) by omega)
    rw [mul_assoc,mul_assoc] at ha hb
    rw [min_mul_of_nonneg _ _ (Nat.zero_le g),min_mul_of_nonneg _ _ (Nat.zero_le g),
      Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,one_mul]
    omega

theorem slice_bound {N g k : ℕ} (hg : 0 < g) (hl : k*g ≤ N) (hu : N ≤ (k+1)*g) (i : ℕ) :
    let P := (Finset.range (N+1)).filter Nat.Prime
    let H := Finset.Icc (N/2+1) (3*N/4)
    ((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H ∧ i*g < x.1 ∧ x.1 ≤ (i+1)*g)).card ≤
      slice (fun j => Nat.primeCounting (j*g)) k i := by
  intro P H
  let A := piece g (k/4-i-2) ((k+2)/2-i)
  let B := piece g (min (k+1) (3*k/2-i-1)) (min (k+1) ((7*(k+1)+3)/4-i))
  let T := piece g i (i+1)
  have hsub : (P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H ∧ i*g < x.1 ∧
      x.1 ≤ (i+1)*g) ⊆ T ×ˢ (A ∪ B) := by
    rintro ⟨p,q⟩ hx
    obtain ⟨hm,hd,hp,hp'⟩ := mem_filter.mp hx
    obtain ⟨hu',hv'⟩ := mem_product.mp hm
    obtain ⟨hq',hq⟩ := (Nat.mem_primesLE (n := N)).mp hv'
    refine mem_product.mpr ⟨piece_in (mem_filter.mp hu').2 hp hp',?_⟩
    rcases slice_ineq hg hl hu hp hp' hq.pos hq' hd with h|h
    · exact mem_union_left _ (piece_in hq h.1 h.2)
    · exact mem_union_right _ (piece_in hq h.1 h.2)
  refine (card_le_card hsub).trans ?_
  rw [card_product]
  refine (Nat.mul_le_mul_left _ (card_union_le A B)).trans ?_
  unfold slice T A B
  rw [piece_card _ _ _ (by omega),piece_card _ _ _ (by omega),piece_card _ _ _ (by omega)]

end Band

namespace Band
open Finset

theorem slice_all {N g k : ℕ} (hg : 0 < g) (hl : k*g ≤ N) (hu : N ≤ (k+1)*g) :
    let P := (Finset.range (N+1)).filter Nat.Prime
    let H := Finset.Icc (N/2+1) (3*N/4)
    ((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H)).card ≤
      ∑ i ∈ Finset.range (k+1), slice (fun j => Nat.primeCounting (j*g)) k i := by
  intro P H
  let B := fun i => (P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H ∧
    i*g < x.1 ∧ x.1 ≤ (i+1)*g)
  have hsub : (P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H) ⊆
      (range (k+1)).biUnion B := by
    rintro ⟨p,q⟩ hx
    obtain ⟨hm,hd⟩ := mem_filter.mp hx
    obtain ⟨hp,hp'⟩ := (Nat.mem_primesLE (n := N)).mp (mem_product.mp hm).1
    have hp0 := hp'.pos
    have hl' := Nat.div_mul_le_self (p-1) g
    have hu' := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self ((p-1)/g))
    change p-1 < ((p-1)/g+1)*g at hu'
    exact mem_biUnion.mpr ⟨(p-1)/g,mem_range.mpr ((Nat.div_lt_iff_lt_mul hg).mpr
      (by omega)),mem_filter.mpr ⟨hm,hd,by dsimp;omega,by dsimp;omega⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun i _ => slice_bound hg hl hu i))

end Band

namespace Band
open Finset

def walk (tab k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => walk tab k i + slice (fun j => look tab j 128) k i

def goodRow (g tab k : ℕ) : Bool :=
  Nat.ble (((k+1)*g)*walk tab k (k+1)) ((k*g/4)*(look tab k 128)^2)

def sectionOK (g tab lo : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => sectionOK g tab lo i && goodRow g tab (lo+i)

def sectionCheck (g : ℕ) : Bool :=
  if g == 4 then sectionOK g (table g 128) 125 3 else sectionOK g (table g 128) 64 64

theorem walk_eq (tab k i : ℕ) :
    walk tab k i = ∑ j ∈ range i, slice (fun x => look tab x 128) k j := by
  induction i with
  | zero => simp [walk]
  | succ i ih => rw [walk, sum_range_succ, ih]

theorem section_row {g tab lo i : ℕ} (h : sectionOK g tab lo i = true) (k : ℕ)
    (hl : lo ≤ k) (hk : k < lo+i) : goodRow g tab k = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [sectionOK, Bool.and_eq_true] at h
    by_cases he : k = lo+i
    · exact he.symm ▸ h.2
    exact ih h.1 (by omega)

theorem row_bound {g k : ℕ} (hg : g < 65535) (hk : k < 128)
    (h : goodRow g (table g 128) k = true) :
    ((k+1)*g)*(∑ i ∈ range (k+1), slice (fun j => Nat.primeCounting (j*g)) k i) ≤
      k*g/4 * ((k*g).primeCounting)^2 := by
  have hj (j : ℕ) (hle : j ≤ 128) := look_eq (m := 128) hg (by omega) hle
  unfold goodRow at h
  rw [Nat.ble_eq, walk_eq, hj k (by omega)] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  unfold slice
  simp only [hj (i+1) (by omega),hj i (by omega),hj ((k+2)/2-i) (by omega),
    hj (k/4-i-2) (by omega),hj (min (k+1) ((7*(k+1)+3)/4-i)) (by omega),
    hj (min (k+1) (3*k/2-i-1)) (by omega)]

end Band

namespace Band
open Finset

set_option maxRecDepth 4000 in
private theorem cert4 : sectionCheck 4 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert8 : sectionCheck 8 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert16 : sectionCheck 16 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert32 : sectionCheck 32 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert64 : sectionCheck 64 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert128 : sectionCheck 128 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert256 : sectionCheck 256 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert512 : sectionCheck 512 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert1024 : sectionCheck 1024 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert2048 : sectionCheck 2048 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert4096 : sectionCheck 4096 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem cert8192 : sectionCheck 8192 = true := by decide +kernel

private theorem choose_scale {N : ℕ} (hl : 500 ≤ N) (hu : N < 1048576) :
    ∃ g : ℕ, 0 < g ∧ g < 65535 ∧ 64*g ≤ N ∧ N < 128*g ∧ sectionCheck g = true := by
  by_cases hs4 : N < 512
  · exact ⟨4, by decide, by decide, by omega, by omega, cert4⟩
  by_cases hs8 : N < 1024
  · exact ⟨8, by decide, by decide, by omega, by omega, cert8⟩
  by_cases hs16 : N < 2048
  · exact ⟨16, by decide, by decide, by omega, by omega, cert16⟩
  by_cases hs32 : N < 4096
  · exact ⟨32, by decide, by decide, by omega, by omega, cert32⟩
  by_cases hs64 : N < 8192
  · exact ⟨64, by decide, by decide, by omega, by omega, cert64⟩
  by_cases hs128 : N < 16384
  · exact ⟨128, by decide, by decide, by omega, by omega, cert128⟩
  by_cases hs256 : N < 32768
  · exact ⟨256, by decide, by decide, by omega, by omega, cert256⟩
  by_cases hs512 : N < 65536
  · exact ⟨512, by decide, by decide, by omega, by omega, cert512⟩
  by_cases hs1024 : N < 131072
  · exact ⟨1024, by decide, by decide, by omega, by omega, cert1024⟩
  by_cases hs2048 : N < 262144
  · exact ⟨2048, by decide, by decide, by omega, by omega, cert2048⟩
  by_cases hs4096 : N < 524288
  · exact ⟨4096, by decide, by decide, by omega, by omega, cert4096⟩
  exact ⟨8192, by decide, by decide, by omega, by omega, cert8192⟩

theorem side_small {N : ℕ} (hn : 500 ≤ N) (hu : N < 1048576) :
    let P := (Finset.range (N+1)).filter Nat.Prime
    let H := Finset.Icc (N/2+1) (3*N/4)
    N * ((P.product P).filter (fun x => Nat.dist (x.1+x.2) N ∈ H)).card ≤ H.card*P.card^2 := by
  intro P H
  obtain ⟨g,hg,hgm,hlo,hhi,hok⟩ := choose_scale hn hu
  let k := N/g
  have hk : k < 128 := (Nat.div_lt_iff_lt_mul hg).mpr hhi
  have hl : 64 ≤ k := (Nat.le_div_iff_mul_le hg).mpr hlo
  have h1 : k*g ≤ N := Nat.div_mul_le_self _ _
  have h2 : N ≤ (k+1)*g := ((Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self (N/g))).le
  have hr : goodRow g (table g 128) k = true := by
    unfold sectionCheck at hok
    split at hok
    · rename_i he
      have hg4 : g = 4 := eq_of_beq he
      have hlo' : 125 ≤ k := (Nat.le_div_iff_mul_le hg).mpr (by omega)
      exact section_row hok k hlo' (by omega)
    · exact section_row hok k hl (by omega)
  have hpc : P.card = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
  have hbound : k*g/4 ≤ H.card := by unfold H; rw [Nat.card_Icc]; omega
  exact (Nat.mul_le_mul h2 (slice_all hg h1 h2)).trans ((row_bound hgm hk hr).trans
    (Nat.mul_le_mul hbound (Nat.pow_le_pow_left ((Nat.monotone_primeCounting h1).trans_eq hpc.symm) 2)))

end Band

theorem Conjectures.Goldbach.GmxWideModulusSideband : (by
  classical
  exact
    ∀ N : ℕ, 500 ≤ N → Even N →
      let P := (Finset.range (N + 1)).filter Nat.Prime
      let H := Finset.Icc (N / 2 + 1) (3 * N / 4)
      let B := P.product P
      N * (B.filter (fun x => Nat.dist (x.1 + x.2) N ∈ H)).card ≤ H.card * P.card ^ 2) := by
  intro N hn _
  by_cases h : 1048576 ≤ N
  · exact Band.side_large Band.sch_ok Band.ros_ok h
  exact Band.side_small hn (lt_of_not_ge h)
