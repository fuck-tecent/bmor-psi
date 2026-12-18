import Mathlib

-- Scale estimates adapted from W17 by sputnikl957, fd5425a96, Apache 2.0.
-- Mirrored packets with an odd ramp give the sparse word construction.
namespace SparseRamp
open Finset
noncomputable section
private def rad (m i : ℕ) : ℕ := 2^(8*m+i-7)
private def spike (W r a x : ℕ) : ℝ := ((r - Nat.dist W (x+a*r) : ℕ) : ℝ) / r

private def left (W r x : ℕ) : ℝ := spike W r 6144 x
private def clip (r t : ℝ) : ℝ :=
  let b := 129 * max 0 (130*r - |t|)
  min b (max (-b) t)
private def ramp (W r x : ℕ) : ℝ :=
  clip r ((x:ℝ) - ((W:ℝ) + 6144*r)) / (256*r)
private def lo (W r x : ℕ) : Prop := x+6143*r < W ∧ W < x+6145*r
private def hi (W r x : ℕ) : Prop := W+6014*r < x ∧ x < W+6274*r
private def hit (W r x : ℕ) : Prop := lo W r x ∨ hi W r x
private def pkt (W r : ℕ) (a b : ℝ) (x : ℕ) : ℝ := a * left W r x + b * ramp W r x
private def mass (W r : ℕ) : ℝ := ∑ x ∈ range (2*W+1), left W r x
private def wave (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ range m, pkt W (rad m i) a (b i) x
private def cov (W : ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ x ∈ range (2*W+1), f x * f (2*W-x-h)

private lemma radPos (m i : ℕ) : 0 < rad m i := by unfold rad; positivity

private lemma radNext (m i : ℕ) (hm : 64 ≤ m) : rad m (i+1) = 2*rad m i := by
  unfold rad
  rw [show 8*m+(i+1)-7 = (8*m+i-7)+1 by omega, pow_succ, mul_comm]

private lemma radH (m i : ℕ) (hm : 64 ≤ m) : 128*rad m i = 2^(8*m+i) := by
  change 2^7 * 2^(8*m+i-7) = (2:ℕ)^(8*m+i)
  rw [← pow_add, show 7+(8*m+i-7) = 8*m+i by omega]

private def deriv (f : ℕ → ℝ) (x : ℕ) := f x - f (x-1)
private def df (f : ℕ → ℝ) (h x : ℕ) := f x - f (x-h)

private lemma partSum (f : ℕ → ℝ) (x : ℕ) :
    ∑ y ∈ Ioc 0 x, deriv f y = f x - f 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le x), ih, deriv, Nat.add_sub_cancel]
    ring

private lemma dSum (f : ℕ → ℝ) (h x : ℕ) :
    (∑ y ∈ Ioc (x-h) x, deriv f y) = df f h x := by
  have he := sum_Ioc_consecutive (deriv f) (Nat.zero_le (x-h)) (Nat.sub_le x h)
  rw [partSum, partSum] at he
  unfold df
  linarith only [he]

private lemma covShift (W : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) (a b : ℕ) :
    (∑ x ∈ range (2*W+1), f (x-a) * f (2*W-x-b)) = cov W f (a+b) := by
  unfold cov
  have aux (x : ℕ) (hx : f (x-a) * f (2*W-x-b) ≠ 0) : a < x := by
    by_contra! hn
    exact hx (by rw [Nat.sub_eq_zero_of_le hn, hf, zero_mul])
  refine sum_bij_ne_zero (fun x _ _ => x-a) ?_ ?_ ?_ ?_
  · intro x hx _
    exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hx))
  · intro x _ hx y _ hy he
    have h₁ := aux x hx
    have h₂ := aux y hy
    omega
  · intro y _ hy
    have h : y+a ≤ 2*W := by
      by_contra! hn
      exact hy (by rw [show 2*W-y-(a+b) = 0 by omega, hf, mul_zero])
    refine ⟨y+a, mem_range.mpr (by omega), ?_, by omega⟩
    rw [Nat.add_sub_cancel, show 2*W-(y+a)-b = 2*W-y-(a+b) by omega]
    exact hy
  · intro x _ hx
    have h := aux x hx
    rw [show 2*W-(x-a)-(a+b) = 2*W-x-b by omega]

private lemma conv (W : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) (h : ℕ) :
    (∑ x ∈ Ico 1 (2*W), df f h x * df f h (2*W-x)) =
      cov W f 0 - 2*cov W f h + cov W f (2*h) := by
  have he : (∑ x ∈ Ico 1 (2*W), df f h x * df f h (2*W-x)) =
      ∑ x ∈ range (2*W+1), df f h x * df f h (2*W-x) := by
    refine sum_subset (fun x hx => mem_range.mpr (by
      obtain ⟨_,hx'⟩ := mem_Ico.mp hx
      omega)) ?_
    intro x hx hn
    simp only [mem_Ico, mem_range] at hx hn
    rcases show x=0 ∨ x=2*W by omega with rfl | rfl <;> simp [df]
  have h₁ := covShift W f hf h 0
  simp only [Nat.sub_zero, Nat.add_zero] at h₁
  have h₂ := covShift W f hf h h
  rw [← two_mul] at h₂
  rw [he]
  simp only [df, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h₁, h₂]
  simp only [cov, Nat.sub_zero]
  ring

private lemma geoGrow {m i j k : ℕ} (hm : 64 ≤ m) (h : j+k ≤ i) :
    2^k * rad m j ≤ rad m i := by
  unfold rad
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma geoStep {m i j : ℕ} (hm : 64 ≤ m) (h : j < i) :
    2 * rad m j ≤ rad m i := by
  simpa only [pow_one] using geoGrow (k := 1) (j := j) (i := i) hm h

private lemma geoBand {n d : ℕ} (hh : d = 0 ∨ ∃ p : ℕ, d = 2^p)
    (hlo : 32*2^n < d) (hhi : d < 256*2^n) :
    d = 64*2^n ∨ d = 128*2^n := by
  rcases hh with rfl | ⟨p,rfl⟩
  · omega
  have h₁ : n+5 < p := by
    by_contra! hp
    have hu : (2:ℕ)^p ≤ 32*2^n := by
      simpa only [pow_add, show (2:ℕ)^5 = 32 by decide] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ 5+n by omega))
    omega
  have h₂ : p < n+8 := by
    by_contra! hp
    have hl : 256*(2:ℕ)^n ≤ 2^p := by
      simpa only [pow_add, show (2:ℕ)^8 = 256 by decide] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8+n ≤ p by omega))
    omega
  rcases (show p = 6+n ∨ p = 7+n by omega) with hp | hp
  · left
    rw [hp, pow_add, show (2:ℕ)^6 = 64 by decide]
  · right
    rw [hp, pow_add, show (2:ℕ)^7 = 128 by decide]

private lemma geoCases {m i j : ℕ} (hm : 64 ≤ m) (h : j ≤ i) :
    rad m i = rad m j ∨ rad m i = 2 * rad m j ∨
      rad m i = 4 * rad m j ∨ 8 * rad m j ≤ rad m i := by
  rcases (show i = j ∨ i = j+1 ∨ i = j+2 ∨ j+3 ≤ i by omega) with h | h | h | h
  · exact Or.inl (congrArg (rad m) h)
  · right
    left
    unfold rad
    rw [show 8*m+i-7 = 1+(8*m+j-7) by omega, pow_add, pow_one]
  · right
    right
    left
    unfold rad
    rw [show 8*m+i-7 = 2+(8*m+j-7) by omega, pow_add, show (2:ℕ)^2 = 4 by decide]
  · right
    right
    right
    simpa only [show (2:ℕ)^3 = 8 by decide] using geoGrow (k := 3) hm h

private lemma pulseLip (W r j x h : ℕ) :
    |spike W r j x - spike W r j (x-h)| ≤ ((min h r : ℕ):ℝ)/r := by
  let u := x+j*r
  let v := x-h+j*r
  have hd : Nat.dist u v ≤ h := by
    dsimp only [u,v]
    rw [Nat.dist_add_add_right]
    unfold Nat.dist
    omega
  have h₁ := Nat.dist.triangle_inequality W u v
  have h₂ := Nat.dist.triangle_inequality W v u
  rw [Nat.dist_comm v u] at h₂
  let p := r-Nat.dist W u
  let q := r-Nat.dist W v
  have hu : p ≤ q + min h r := by dsimp only [p,q]; omega
  have hv : q ≤ p + min h r := by dsimp only [p,q]; omega
  have hu' : (p:ℝ) ≤ (q:ℝ) + ((min h r : ℕ):ℝ) := by exact_mod_cast hu
  have hv' : (q:ℝ) ≤ (p:ℝ) + ((min h r : ℕ):ℝ) := by exact_mod_cast hv
  change |(p:ℝ)/r - (q:ℝ)/r| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg r)
  exact abs_le.mpr ⟨by linarith only [hv'], by linarith only [hu']⟩


private def output (q : ℕ) (U : Finset ℕ) (i : ℕ) : ℝ := if i ∈ U then (q:ℝ)-1 else -1
private def acc (a : ℕ → ℝ) (i : ℕ) := ∑ j ∈ Icc 1 i, a j
private def tri (N : ℕ) (a b : ℕ → ℝ) := ∑ i ∈ Icc 1 N, a i * acc b (N-i)
private def win (N : ℕ) (a : ℕ → ℝ) (h x : ℕ) :=
  ∑ j ∈ Ioc (x-h) (min x N), a j

private lemma clipCore {r t : ℝ} (ht : |t| ≤ 129*r) : clip r t = t := by
  have he : |t| ≤ 129 * max 0 (130*r - |t|) := by
    linarith only [ht,le_max_right (0:ℝ) (130*r - |t|)]
  dsimp only [clip]
  rw [max_eq_right (abs_le.mp he).1,min_eq_right (abs_le.mp he).2]

private lemma clipOff {r t : ℝ} (ht : 130*r ≤ |t|) : clip r t = 0 := by
  dsimp only [clip]
  rw [max_eq_left (sub_nonpos.mpr ht),mul_zero,neg_zero,min_eq_left (le_max_left _ _)]

private lemma rampZero {W r x : ℕ} (h : ramp W r x ≠ 0) : hi W r x := by
  have ha : |(x:ℝ) - ((W:ℝ) + 6144*r)| < 130*r := by
    by_contra! he
    apply h
    rw [ramp,clipOff he,zero_div]
  have hl : (W:ℝ) + 6014*r < x := by linarith only [(abs_lt.mp ha).1]
  have hu : (x:ℝ) < (W:ℝ) + 6274*r := by linarith only [(abs_lt.mp ha).2]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private lemma clipSize (r t : ℝ) (hr : 0 ≤ r) : |clip r t| ≤ 130*r := by
  by_cases ht : 130*r ≤ |t|
  · rw [clipOff ht,abs_zero]
    positivity
  let b := 129 * max 0 (130*r - |t|)
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (le_max_left _ _)
  obtain ⟨lo,up⟩ := abs_le.mp (le_of_not_ge ht)
  change |min b (max (-b) t)| ≤ 130*r
  exact abs_le.mpr ⟨le_min (by linarith) (lo.trans (le_max_right _ _)),
    (min_le_right _ _).trans (max_le (by linarith) up)⟩

private lemma clipDiff (r t s : ℝ) : |clip r t - clip r s| ≤ 129 * |t-s| := by
  let b (x : ℝ) := 129 * max 0 (130*r - |x|)
  have he : |b t - b s| ≤ 129 * |t-s| := by
    unfold b
    rw [← mul_sub, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 129)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self,abs_zero]
      exact abs_nonneg _
    · rw [show 130*r - |t| - (130*r - |s|) = |s| - |t| by ring, abs_sub_comm]
      exact abs_abs_sub_abs_le_abs_sub t s
  change |min (b t) (max (-(b t)) t) - min (b s) (max (-(b s)) s)| ≤ _
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le he ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [neg_sub_neg,abs_sub_comm]
    exact he
  · linarith only [abs_nonneg (t-s)]

private lemma rampLip (W r x h : ℕ) (hr : 0 < r) :
    |ramp W r x - ramp W r (x-h)| ≤ 2 * (((min h r:ℕ):ℝ)/r) := by
  let t := (x:ℝ) - ((W:ℝ) + 6144*r)
  let s := ((x-h:ℕ):ℝ) - ((W:ℝ) + 6144*r)
  have pr : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have he : |t-s| ≤ h := by
    have lo : ((x-h:ℕ):ℝ) ≤ x := by exact_mod_cast Nat.sub_le x h
    have up : (x:ℝ) ≤ ((x-h:ℕ):ℝ) + h := by
      exact_mod_cast (show x ≤ x-h+h by omega)
    have nn : 0 ≤ t-s := by unfold t s; linarith only [lo]
    rw [abs_of_nonneg nn]
    unfold t s
    linarith only [up]
  have hb : |clip r t - clip r s| ≤ 512 * ((min h r:ℕ):ℝ) := by
    rcases le_total h r with hs|hs
    · rw [min_eq_left hs]
      linarith only [clipDiff r t s,he,Nat.cast_nonneg (α := ℝ) h]
    · rw [min_eq_right hs]
      linarith only [abs_sub (clip r t) (clip r s),clipSize r t pr.le,clipSize r s pr.le,pr]
  change |clip r t / (256*(r:ℝ)) - clip r s / (256*(r:ℝ))| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (show 0 < 256*(r:ℝ) by positivity)]
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_
  field_simp
  ring


private lemma geoDisjoint {W r s x : ℕ} (h : 2*s ≤ r)
    (hx : hit W r x) (hy : hit W s x) : False := by
  unfold hit lo hi at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

private lemma hitUnique {W m i j x : ℕ} (hm : 64 ≤ m)
    (hi : hit W (rad m i) x) (hj : hit W (rad m j) x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (geoDisjoint (geoStep hm h) hj hi).elim
  · exact h
  · exact (geoDisjoint (geoStep hm h) hi hj).elim

private lemma geoLargeBand {m i d : ℕ} (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p)
    (hl : 2048 * rad m i < d) (hu : d < 16384 * rad m i) :
    d = 4096 * rad m i ∨ d = 8192 * rad m i := by
  have he : (2:ℕ)^(6+(8*m+i-7)) = 64*rad m i := by
    rw [pow_add, show (2:ℕ)^6 = 64 by decide, rad]
  have hb := geoBand (n := 6+(8*m+i-7)) hd
    (by rw [he]; omega) (by rw [he]; omega)
  rw [he] at hb
  omega

private lemma geoFarBand {W r s x y d : ℕ}
    (h : 2*s ≤ r) (hs : x+y+d = 2*W) (hx : hit W r x) (hy : hit W s y) :
    2048*r < d ∧ d < 16384*r := by
  unfold hit lo hi at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

set_option maxHeartbeats 650000 in
private lemma geoFarAvoid {W r s x y d : ℕ}
    (h : r = 2*s ∨ 4*s ≤ r) (hs : x+y+d = 2*W)
    (hx : hit W r x) (hy : hit W s y)
    (hd : d = 4096*r ∨ d = 8192*r) : False := by
  unfold hit lo hi at hx hy
  rcases h with h | h <;> rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

private lemma geoFar {W m i j x y d : ℕ} (hm : 64 ≤ m) (h : j < i)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) (hs : x+y+d = 2*W)
    (hx : hit W (rad m i) x) (hy : hit W (rad m j) y) : False := by
  have hstep := geoStep hm h
  obtain ⟨hl, hu⟩ := geoFarBand hstep hs hx hy
  have hc : rad m i = 2*rad m j ∨ 4*rad m j ≤ rad m i := by
    have hcases := geoCases hm h.le
    omega
  exact geoFarAvoid hc hs hx hy (geoLargeBand hd hl hu)

private lemma geoNearBand {m i d : ℕ} (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p)
    (hu : d < 131*rad m i) : d ≤ 128*rad m i := by
  by_contra! hn
  have hl : 32*rad m i < d := by omega
  have hh : d < 256*rad m i := by omega
  have hc : d = 64*rad m i ∨ d = 128*rad m i :=
    geoBand (n := 8*m+i-7) hd hl hh
  omega

private lemma hitPair {W m i j x y d : ℕ} (hm : 64 ≤ m)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) (hs : x+y+d = 2*W)
    (hx : hit W (rad m i) x) (hy : hit W (rad m j) y) :
    i = j ∧ d ≤ 128*rad m i ∧
      ((lo W (rad m i) x ∧ hi W (rad m j) y) ∨
        (hi W (rad m i) x ∧ lo W (rad m j) y)) := by
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (geoFar hm h hd (show y+x+d = 2*W by omega) hy hx).elim
    · exact h
    · exact (geoFar hm h hd hs hx hy).elim
  subst j
  refine ⟨rfl, ?_⟩
  unfold hit at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · unfold lo at hx hy
    have hh := geoLargeBand (m := m) (i := i) hd (by omega) (by omega)
    omega
  · refine ⟨geoNearBand hd ?_, Or.inl ⟨hx, hy⟩⟩
    unfold lo at hx
    unfold hi at hy
    omega
  · refine ⟨geoNearBand hd ?_, Or.inr ⟨hx, hy⟩⟩
    unfold hi at hx
    unfold lo at hy
    omega
  · unfold hi at hx hy
    omega



private lemma leftHit {W r x : ℕ} (h : left W r x ≠ 0) : lo W r x := by
  by_contra hn
  unfold lo at hn
  have hz : r - Nat.dist W (x + 6144*r) = 0 := by unfold Nat.dist; omega
  exact h (by simp only [left, spike, hz, Nat.cast_zero, zero_div])

private lemma massLower (W r : ℕ) (hr : 0 < r) (hw : 16384*r ≤ W) :
    (r:ℝ)/8 ≤ mass W r := by
  let J := Icc (W-6144*r) (W-6144*r+r/2)
  have hj : J ⊆ range (2*W+1) := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    exact mem_range.mpr (by omega)
  have hc : (r:ℝ) ≤ 2*(J.card:ℝ) := by
    have hh : r ≤ 2*J.card := by
      dsimp only [J]
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh
  have hs (x : ℕ) (hx : x ∈ J) : (1:ℝ)/2 ≤ left W r x := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    have hh : r ≤ 2*(r-Nat.dist W (x+6144*r)) := by
      rw [Nat.dist_eq_sub_of_le (show W ≤ x+6144*r by omega)]
      omega
    have hcast : (r:ℝ) ≤ 2*((r-Nat.dist W (x+6144*r) : ℕ):ℝ) := by exact_mod_cast hh
    unfold left spike
    rw [le_div_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r)]
    linarith only [hcast]
  unfold mass
  calc
    _ ≤ ∑ _x ∈ J, (1:ℝ)/2 := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [hc, Nat.cast_nonneg (α := ℝ) r]
    _ ≤ ∑ x ∈ J, left W r x := sum_le_sum hs
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => by unfold left spike; positivity)

private lemma momentZero (W r : ℕ) (hw : 16384*r ≤ W) :
    (∑ x ∈ range (2*W+1), left W r x * ((W:ℝ) - 6144*r - x)) = 0 := by
  let c := W-6144*r
  let F : ℕ → ℝ := fun x => left W r x * ((W:ℝ) - 6144*r - x)
  have hc : c + 6144*r = W := by unfold c; omega
  have hsum : (∑ x ∈ range (2*c+1), F x) = ∑ x ∈ range (2*W+1), F x := by
    refine sum_subset (range_mono (by omega)) ?_
    intro x _ hx
    have hz : left W r x = 0 := by
      by_contra h
      obtain ⟨ha,hb⟩ := leftHit h
      rw [mem_range] at hx
      omega
    simp only [F, hz, zero_mul]
  have hflip (x y : ℕ) (he : x + y = 2*c) : F y = -F x := by
    have hd : Nat.dist W (y+6144*r) = Nat.dist W (x+6144*r) := by
      rw [Nat.dist_comm W (x+6144*r)]
      exact Nat.dist_eq_intro (by omega)
    have heq : left W r y = left W r x := by unfold left spike; rw [hd]
    have hv : (x:ℝ) + y + 12288*r = 2*W := by
      exact_mod_cast (show x+y+12288*r = 2*W by omega)
    have hneg : (W:ℝ) - 6144*r - y = -((W:ℝ) - 6144*r - x) := by linarith only [hv]
    dsimp only [F]
    rw [heq, hneg, mul_neg]
  have hsym : (∑ x ∈ range (2*c+1), F x) = -(∑ x ∈ range (2*c+1), F x) := by
    calc
      _ = ∑ x ∈ range (2*c+1), F (2*c+1-1-x) := (sum_range_reflect F (2*c+1)).symm
      _ = ∑ x ∈ range (2*c+1), -F x := by
        refine sum_congr rfl ?_
        intro x hx
        have := mem_range.mp hx
        exact hflip x _ (by omega)
      _ = _ := sum_neg_distrib F
  change (∑ x ∈ range (2*W+1), F x) = 0
  rw [← hsum]
  linarith only [hsym]



private lemma outside {W r x : ℕ} (a b : ℝ) (hx : ¬ hit W r x) : pkt W r a b x = 0 := by
  have h1 : left W r x = 0 := Classical.byContradiction fun h => hx (Or.inl (leftHit h))
  have h2 : ramp W r x = 0 := Classical.byContradiction fun h => hx (Or.inr (rampZero h))
  rw [pkt,h1,h2,mul_zero,mul_zero,add_zero]

private lemma pktLip (W r : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K) (x h : ℕ)
    (hr : 0 < r) : |pkt W r a b x - pkt W r a b (x-h)| ≤ 3*K*(min h r:ℕ)/r := by
  unfold pkt
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hk := (abs_nonneg _).trans ha
  refine (add_le_add (mul_le_mul ha (pulseLip W r 6144 x h) (abs_nonneg _) hk)
    (mul_le_mul hb (rampLip W r x h hr) (abs_nonneg _) hk)).trans_eq ?_
  ring
private lemma pktEnergy (W r N h : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K)
    (hr : 0 < r) (_hw : 16384*r ≤ W) :
    (∑ x ∈ Icc 1 (2*N), (df (pkt W r a b) h x)^2) ≤
      294912*K^2 * (((min h r : ℕ) : ℝ)^2 / (r:ℝ)) := by
  let J := Ioc (W-6274*r) (W+6274*r) ∪ Ioc (W-6274*r+h) (W+6274*r+h)
  let I := Icc 1 (2*N) ∩ J
  have hc : (I.card:ℝ) ≤ 32768*(r:ℝ) := by
    have hJ : J.card ≤ 32768*r := by
      refine (card_union_le (Ioc (W-6274*r) (W+6274*r)) (Ioc (W-6274*r+h) (W+6274*r+h))).trans ?_
      rw [Nat.card_Ioc, Nat.card_Ioc]
      omega
    have hI : I.card ≤ 32768*r :=
      (card_le_card (inter_subset_right (s₁ := Icc 1 (2*N)) (s₂ := J))).trans hJ
    exact_mod_cast hI
  have hz (x : ℕ) (hx : x ∉ J) : df (pkt W r a b) h x = 0 := by
    simp only [J, mem_union, mem_Ioc] at hx
    have hu : ¬ hit W r x := by unfold hit lo hi; omega
    have hv : ¬ hit W r (x-h) := by unfold hit lo hi; omega
    rw [df, outside a b hu, outside a b hv, sub_self]
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  calc
    _ = ∑ x ∈ I, (df (pkt W r a b) h x)^2 := by
      symm
      refine sum_subset (inter_subset_left (s₁ := Icc 1 (2*N)) (s₂ := J)) ?_
      intro x hx hn
      have hx' : x ∉ J := fun hJ => hn (mem_inter.mpr ⟨hx, hJ⟩)
      rw [hz x hx']
      norm_num
    _ ≤ ∑ _x ∈ I, (3*K*(min h r:ℕ)/r)^2 := by
      apply sum_le_sum
      intro x _
      have hq := pow_le_pow_left₀ (abs_nonneg _) (pktLip W r a b K ha hb x h hr) 2
      rw [sq_abs] at hq
      exact hq
    _ = (I.card:ℝ) * (3*K*(min h r:ℕ)/r)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 32768*(r:ℝ) * (3*K*(min h r:ℕ)/r)^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp; ring



private lemma rampAt (W r d x : ℕ) (hw : 16384*r ≤ W) (hd : d ≤ 128*r)
    (hx : left W r x ≠ 0) :
    ramp W r (2*W-x-d) = (((W:ℝ)-6144*r-x) - d)/(256*r) := by
  have hl := leftHit hx
  unfold lo at hl
  have ht : x+d ≤ 2*W := by omega
  have e : ((2*W-x-d:ℕ):ℝ) - ((W:ℝ)+6144*r) = ((W:ℝ)-6144*r-x) - d := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [ramp, e, clipCore]
  have h1 : (x:ℝ) + 6143*r < W := by exact_mod_cast hl.1
  have h2 : (W:ℝ) < x + 6145*r := by exact_mod_cast hl.2
  have h3 : (d:ℝ) ≤ 128*r := by exact_mod_cast hd
  exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) d]⟩

private lemma flipRamp (W r d : ℕ) (hw : 16384*r ≤ W) (hd : d ≤ 128*r) :
    (∑ x ∈ range (2*W+1), ramp W r x * left W r (2*W-x-d)) =
    (∑ x ∈ range (2*W+1), left W r x * ramp W r (2*W-x-d)) := by
  let J := range (2*W-d+1)
  have sub : J ⊆ range (2*W+1) := range_mono (by omega)
  have hz : left W r 0 = 0 := by
    by_contra h
    have l := leftHit h
    unfold lo at l
    omega
  have hz' : ramp W r 0 = 0 := by
    by_contra h
    have l := rampZero h
    unfold hi at l
    omega
  calc
    _ = ∑ x ∈ J, ramp W r x * left W r (2*W-x-d) := by
      symm
      refine sum_subset sub ?_
      intro x _ hx
      simp only [J, mem_range] at hx
      rw [show 2*W-x-d = 0 by omega, hz, mul_zero]
    _ = ∑ x ∈ J, left W r x * ramp W r (2*W-x-d) := by
      refine sum_bij' (fun x _ => 2*W-x-d) (fun x _ => 2*W-x-d) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [J,mem_range] at *
        omega
      · intro x hx
        simp only [J,mem_range] at *
        omega
      · intro x hx
        simp only [J,mem_range] at hx
        omega
      · intro x hx
        simp only [J,mem_range] at hx
        omega
      · intro x hx
        simp only [J,mem_range] at hx
        rw [show 2*W-(2*W-x-d)-d = x by omega, mul_comm]
    _ = _ := by
      refine sum_subset sub ?_
      intro x _ hx
      simp only [J,mem_range] at hx
      rw [show 2*W-x-d = 0 by omega, hz', mul_zero]

private lemma pktProd (W r d : ℕ) (a b : ℝ) (_hr : 0 < r)
    (hw : 16384*r ≤ W) (hd : d ≤ 128*r) :
    cov W (pkt W r a b) d = -2 * (a*b*mass W r) * d / (256*r) := by
  have one (x : ℕ) :
      pkt W r a b x * pkt W r a b (2*W-x-d) =
      a*b * (left W r x*ramp W r (2*W-x-d)+ramp W r x*left W r (2*W-x-d)) := by
    have h1 : left W r x * left W r (2*W-x-d) = 0 := by
      by_contra h
      have l := leftHit (left_ne_zero_of_mul h)
      have l' := leftHit (right_ne_zero_of_mul h)
      unfold lo at l l'
      omega
    have h2 : ramp W r x * ramp W r (2*W-x-d) = 0 := by
      by_contra h
      have l := rampZero (left_ne_zero_of_mul h)
      have l' := rampZero (right_ne_zero_of_mul h)
      unfold hi at l l'
      omega
    unfold pkt
    linear_combination a^2*h1 + b^2*h2
  have prod (x : ℕ) : left W r x * ramp W r (2*W-x-d) =
      (left W r x * ((W:ℝ)-6144*r-x) - left W r x*d)/(256*r) := by
    by_cases hx : left W r x = 0
    · simp [hx]
    rw [rampAt W r d x hw hd hx]
    ring
  unfold cov
  simp only [one]
  rw [← mul_sum, sum_add_distrib, flipRamp W r d hw hd]
  simp only [prod, ← Finset.sum_div, sum_sub_distrib, momentZero W r hw, ← sum_mul]
  unfold mass
  ring

private lemma covWave (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hw : ∀ i < m, 16384*rad m i ≤ W) (d : ℕ)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) :
    cov W (wave W m a b) d =
      ∑ i ∈ range m, if d ≤ 128*rad m i then -2*(a*b i*mass W (rad m i))*d/(256*(rad m i:ℝ)) else 0 := by
  let P (i : ℕ) := pkt W (rad m i) a (b i)
  have vanish (x i j : ℕ) (hj : j < m)
      (hbad : ¬ (i = j ∧ d ≤ 128*rad m i)) :
      P i x * P j (2*W-x-d) = 0 := by
    by_cases hx : hit W (rad m i) x
    · by_cases hy : hit W (rad m j) (2*W-x-d)
      · have h₁ := hy
        unfold hit lo hi at h₁
        have h₂ := hw j hj
        have hs : x + (2*W-x-d) + d = 2*W := by omega
        obtain ⟨eq,le,_⟩ := hitPair hm hd hs hx hy
        exact (hbad ⟨eq,le⟩).elim
      · exact mul_eq_zero_of_right _ (outside a (b j) hy)
    · exact mul_eq_zero_of_left (outside a (b i) hx) _
  change (∑ x ∈ range (2*W+1), (∑ i ∈ range m, P i x) *
    (∑ j ∈ range m, P j (2*W-x-d))) = _
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have diag (x : ℕ) : (∑ j ∈ range m, P i x * P j (2*W-x-d)) =
      P i x * P i (2*W-x-d) := by
    refine sum_eq_single i ?_ (fun h => (h hi).elim)
    intro j hj hji
    exact vanish x i j (mem_range.mp hj) (fun h => hji h.1.symm)
  simp only [diag]
  by_cases he : d ≤ 128*rad m i
  · rw [ite_eq_left he]
    exact pktProd W (rad m i) d a (b i) (radPos m i) (hw i (mem_range.mp hi)) he
  · rw [ite_eq_right he]
    exact sum_eq_zero fun x _ => vanish x i i (mem_range.mp hi) (fun h => he h.2)

private lemma covPower (W N m : ℕ) (a : ℝ) (b p : ℕ → ℝ) (hm : 64 ≤ m)
    (hw : ∀ i < m, 16384*rad m i ≤ W)
    (he : ∀ i < m, a*b i*mass W (rad m i) = 64*(rad m i:ℝ)*N*p i) (t : ℕ) :
    cov W (wave W m a b) (2^t) = ∑ i ∈ range m,
      if t ≤ 8*m+i then -(2:ℝ)^t*N*p i/2 else 0 := by
  rw [covWave W m a b hm hw (2^t) (Or.inr ⟨t,rfl⟩)]
  refine sum_congr rfl fun i hi => ?_
  have ht : (2:ℕ)^t ≤ 128*rad m i ↔ t ≤ 8*m+i := by
    rw [radH m i hm, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))]
  rw [if_congr ht rfl rfl]
  split
  · rw [he i (mem_range.mp hi), Nat.cast_pow, Nat.cast_ofNat]
    have hp : (0:ℝ) < rad m i := Nat.cast_pos.mpr (radPos m i)
    field_simp
    ring
  · rfl


private def scalePot (H r : ℝ) : ℝ := if r ≤ H then r else 2*H-H^2/r

private lemma scalePotBound (H r : ℝ) (hp : 0 ≤ H) (hr : 0 < r) :
    0 ≤ scalePot H r ∧ scalePot H r ≤ 2*H := by
  unfold scalePot
  split_ifs with h
  · exact ⟨hr.le, by linarith⟩
  · have hs : H^2/r ≤ H := by
      rw [div_le_iff₀ hr, sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) hp
    exact ⟨by linarith, sub_le_self _ (by positivity)⟩

private lemma scalePotStep (H r : ℝ) (hr : 0 < r) :
    (min H r)^2/r ≤ 2*(scalePot H (2*r)-scalePot H r) := by
  unfold scalePot
  by_cases h : r ≤ H
  · have he : r^2/r = r := by rw [sq, mul_div_cancel_right₀ r hr.ne']
    rw [min_eq_right h, he, ite_eq_left h]
    split_ifs with ht
    · linarith
    · have hp : 0 ≤ (H-r)*(3*r-H)/r :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr h) (by linarith)) hr.le
      have e : 2*(2*H-H^2/(2*r)-r) = r + (H-r)*(3*r-H)/r := by
        field_simp; ring
      rw [e]
      exact le_add_of_nonneg_right hp
  · rw [min_eq_left (le_of_not_ge h), ite_eq_right h,
        ite_eq_right (show ¬ 2*r ≤ H by linarith)]
    apply le_of_eq
    field_simp; ring

private lemma scaleSum (m h : ℕ) (hm : 64 ≤ m) :
    (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) ≤ 4*(h:ℝ) ∧
    (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) ≤ (rad m m:ℝ) := by
  let r := fun i => (rad m i:ℝ)
  have hp (i : ℕ) : 0 < r i := Nat.cast_pos.mpr (radPos m i)
  have hn (i : ℕ) : r (i+1) = 2*r i := by
    unfold r
    rw [radNext m i hm, Nat.cast_mul, Nat.cast_ofNat]
  let F := fun i => scalePot h (r i)
  constructor
  · calc
      _ ≤ ∑ i ∈ range m, 2*(F (i+1)-F i) := by
        refine sum_le_sum fun i _ => ?_
        unfold F
        rw [hn, Nat.cast_min]
        exact scalePotStep h (r i) (hp i)
      _ = 2*(F m-F 0) := by rw [← mul_sum, sum_range_sub F]
      _ ≤ _ := by
        have a : 0 ≤ F 0 := (scalePotBound h _ (by positivity) (hp 0)).1
        have b : F m ≤ 2*h := (scalePotBound h _ (by positivity) (hp m)).2
        linarith only [a, b]
  · calc
      _ ≤ ∑ i ∈ range m, (r (i+1)-r i) := by
        refine sum_le_sum fun i _ => ?_
        rw [hn, two_mul, add_sub_cancel_right, div_le_iff₀ (hp i)]
        have e : ((min h (rad m i):ℕ):ℝ) ≤ r i := Nat.cast_le.mpr (min_le_right _ _)
        simpa only [sq] using pow_le_pow_left₀ (by positivity) e 2
      _ = r m-r 0 := sum_range_sub r m
      _ ≤ r m := sub_le_self _ (hp 0).le

set_option maxHeartbeats 550000 in
private lemma globalEnergy (m N h : ℕ) (hm : 64 ≤ m) (hn : 2^(11*m) ≤ N) (hup : N ≤ 2^(12*m))
    (h1 : 1 ≤ h) (hh : h ≤ N) (hL : (Real.log N)^2 ≤ (2:ℝ)^m) :
    589824*(512*(Real.sqrt N * Real.log N))^2 *
      (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) ≤
    (10:ℝ)^16*h*N*(Real.log (2*(N:ℝ)/h))^2 := by
  have ph : 0 < (h:ℝ) := Nat.cast_pos.mpr h1
  have pn : (N:ℝ) ≤ (2:ℝ)^(12*m) := by exact_mod_cast hup
  have plow : (2:ℝ)^(11*m) ≤ (N:ℝ) := by exact_mod_cast hn
  have pl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast h1.trans hh)
  have sqn : (512*(Real.sqrt N * Real.log N))^2 =
      (512:ℝ)^2*((N:ℝ)*(Real.log N)^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [sqn]
  obtain ⟨sumH, sumR⟩ := scaleSum m h hm
  by_cases hs : (h:ℝ) ≤ (2:ℝ)^(10*m)
  · have hr : (2:ℝ)^m ≤ 2*(N:ℝ)/h := by
      rw [le_div_iff₀ ph]
      calc
        _ ≤ (2:ℝ)^m * (2:ℝ)^(10*m) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ (N:ℝ) := by rw [← pow_add, show m+10*m = 11*m by omega]; exact plow
        _ ≤ 2*(N:ℝ) := by linarith only [show 0 ≤ (N:ℝ) by positivity]
    have hl : Real.log N ≤ 12*Real.log (2*(N:ℝ)/h) := by
      have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) plow
      calc
        _ ≤ Real.log ((2:ℝ)^(12*m)) := Real.log_le_log hp pn
        _ = 12*Real.log ((2:ℝ)^m) := by
          rw [Real.log_pow, Real.log_pow]
          push_cast
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hr) (by norm_num)
    have hs2 := pow_le_pow_left₀ pl hl 2
    refine (mul_le_mul_of_nonneg_left sumH (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ (h:ℝ)*N by positivity),
      show 0 ≤ (h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2 by positivity]
  · have hr : (rad m m:ℝ) ≤ (2:ℝ)^(9*m) := by
      rw [rad, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have product : (Real.log N)^2 * (rad m m:ℝ) ≤ h := by
      calc
        _ ≤ (2:ℝ)^m * (2:ℝ)^(9*m) := mul_le_mul hL hr (by positivity) (by positivity)
        _ = (2:ℝ)^(10*m) := by rw [← pow_add, show m+9*m = 10*m by omega]
        _ ≤ _ := le_of_not_ge hs
    have hl : (1/2:ℝ) ≤ Real.log (2*(N:ℝ)/h) := by
      refine (show (1/2:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]).trans ?_
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ ph]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num)
    have hs2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 2
    refine (mul_le_mul_of_nonneg_left sumR (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left product (show 0 ≤ (N:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hs2 (show 0 ≤ (h:ℝ)*N by positivity),
      show 0 ≤ (h:ℝ)*N by positivity]

private lemma sizePoly (m : ℕ) (hm : 64 ≤ m) : (12*m)^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ (2:ℕ) j]
    have h : 64*j ≤ j*j := Nat.mul_le_mul_right j hj
    nlinarith only [h, hj, ih]

set_option maxHeartbeats 500000 in
private lemma sizes (m N W : ℕ) (hm : 64 ≤ m) (hn : 2^(11*m) ≤ N) (hup : N ≤ 2^(12*m)) (hw : N = 2*W) :
    0 < Real.log N ∧ (Real.log N)^2 ≤ (2:ℝ)^m ∧ Real.log N ≤ 12*(m:ℝ) ∧
    ∀ i < m, 16384*rad m i ≤ W ∧ 8*(512*(Real.sqrt N * Real.log N)) ≤ rad m i := by
  have ltN : 11*m < N := Nat.lt_two_pow_self.trans_le hn
  have pn : (N:ℝ) ≤ (2:ℝ)^(12*m) := by exact_mod_cast hup
  have lp : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have log₁ : Real.log N ≤ 12*(m:ℝ) := by
    refine (Real.log_le_log (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by omega)) pn).trans ?_
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith only [Real.log_two_lt_d9])
  have log₂ : (Real.log N)^2 ≤ (2:ℝ)^m := by
    refine (pow_le_pow_left₀ lp.le log₁ 2).trans ?_
    exact_mod_cast sizePoly m hm
  have log₃ : Real.log N ≤ (2:ℝ)^m := by
    have hsq : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    nlinarith only [log₂, hsq, sq_nonneg (Real.log N - 1)]
  have hs : Real.sqrt N ≤ (2:ℝ)^(6*m) := by
    refine (Real.sqrt_le_sqrt pn).trans_eq ?_
    rw [show 12*m = 6*m*2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  refine ⟨lp, log₂, log₁, ?_⟩
  intro i hi
  constructor
  · have e := radH m i hm
    have ex : 256*2^(8*m+i) ≤ N := by
      refine le_trans ?_ hn
      rw [show (256:ℕ) = 2^8 by decide, ← pow_add]
      exact pow_le_pow_right₀ (by decide) (by omega)
    omega
  · calc
      _ ≤ 8*(512*(Real.sqrt N * (2:ℝ)^m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left log₃ (Real.sqrt_nonneg _)) (by norm_num)) (by norm_num)
      _ ≤ 8*(512*((2:ℝ)^(6*m) * (2:ℝ)^m)) := by gcongr
      _ = (2:ℝ)^(12+(6*m+m)) := by
        rw [pow_add (2:ℝ) 12, pow_add (2:ℝ) (6*m)]
        ring
      _ ≤ (rad m i:ℝ) := by
        rw [rad, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma supportOne (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m) (x : ℕ) :
    ∃ i ∈ range m, ∀ j ∈ range m, j ≠ i → pkt W (rad m j) a (b j) x = 0 := by
  by_cases hx : ∃ i ∈ range m, hit W (rad m i) x
  · obtain ⟨i,hi,hh⟩ := hx
    exact ⟨i,hi,fun j _ hj => outside _ _ (fun h => hj (hitUnique hm h hh))⟩
  exact ⟨0, mem_range.mpr (by omega), fun j hj _ => outside _ _ (fun h => hx ⟨j,hj,h⟩)⟩

private lemma diffSmall (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m) (h x : ℕ) :
    ∃ i ∈ range m, ∃ j ∈ range m,
      let T := fun k => df (pkt W (rad m k) a (b k)) h x
      df (wave W m a b) h x = if i=j then T i else T i + T j := by
  obtain ⟨i,hi,hxi⟩ := supportOne W m a b hm x
  obtain ⟨j,hj,hyj⟩ := supportOne W m a b hm (x-h)
  refine ⟨i,hi,j,hj,?_⟩
  dsimp only [df,wave]
  rw [sum_eq_single_of_mem i hi hxi, sum_eq_single_of_mem j hj hyj]
  by_cases e : i = j
  · simp only [e, ite_true]
  · rw [ite_eq_right e, hxi _ hj (Ne.symm e), hyj _ hi e]
    ring

private lemma waveLip (W m : ℕ) (a K : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (hK : ∀ i < m, 8*K ≤ rad m i)
    (x : ℕ) : |deriv (wave W m a b) x| ≤ 1 := by
  have hh (i : ℕ) (hi : i ∈ range m) : |df (pkt W (rad m i) a (b i)) 1 x| ≤ 1/2 := by
    refine (pktLip W (rad m i) a (b i) K ha (hb i (mem_range.mp hi)) x 1 (radPos m i)).trans ?_
    have hr := radPos m i
    rw [min_eq_left (by omega : 1 ≤ rad m i), Nat.cast_one, mul_one,
      div_le_iff₀ (by exact_mod_cast hr : (0:ℝ) < rad m i)]
    linarith only [hK i (mem_range.mp hi)]
  obtain ⟨i,hi,j,hj,he⟩ := diffSmall W m a b hm 1 x
  change |df (wave W m a b) 1 x| ≤ 1
  dsimp only at he
  rw [he]
  split
  · exact (hh i hi).trans (by norm_num)
  · exact (abs_add_le _ _).trans ((add_le_add (hh i hi) (hh j hj)).trans (by norm_num))

private lemma waveEnergy (W m N h : ℕ) (a K : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (hw : ∀ i < m, 16384*rad m i ≤ W) :
    (∑ x ∈ Icc 1 (2*N), (df (wave W m a b) h x)^2) ≤
      589824*K^2 * (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) := by
  let T := fun i x => df (pkt W (rad m i) a (b i)) h x
  have hx (x : ℕ) : (df (wave W m a b) h x)^2 ≤ 2*∑ i ∈ range m, (T i x)^2 := by
    obtain ⟨i,hi,j,hj,he⟩ := diffSmall W m a b hm h x
    change df (wave W m a b) h x = if i=j then T i x else T i x + T j x at he
    rw [he]
    split
    · have hu := single_le_sum (f := fun k => (T k x)^2) (fun k _ => sq_nonneg _) hi
      linarith only [hu, sq_nonneg (T i x)]
    · rename_i hn
      have hsub : ({i,j} : Finset ℕ) ⊆ range m := insert_subset hi (singleton_subset_iff.mpr hj)
      have hs := sum_le_sum_of_subset_of_nonneg (f := fun k => (T k x)^2) hsub
        (fun k _ _ => sq_nonneg _)
      rw [sum_pair hn] at hs
      nlinarith only [hs, sq_nonneg (T i x - T j x)]
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), 2*∑ i ∈ range m, (T i x)^2 :=
      sum_le_sum (fun x _ => hx x)
    _ = 2*∑ i ∈ range m, ∑ x ∈ Icc 1 (2*N), (T i x)^2 := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ i ∈ range m, 294912*K^2 * (((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro i hi
      exact pktEnergy _ _ _ _ _ _ _ ha (hb i (mem_range.mp hi)) (radPos _ _)
        (hw i (mem_range.mp hi))
    _ = _ := by rw [← mul_sum]; ring

private lemma tune (W N m : ℕ) (hN : 0 < N) (hl : 0 < Real.log N)
    (hw : ∀ i < m, 16384*rad m i ≤ W)
    (p : ℕ → ℝ) (hp : ∀ i < m, |p i| ≤ (Real.log N)^2) :
    let a := Real.sqrt N * Real.log N
    ∃ b : ℕ → ℝ, (∀ i < m, |b i| ≤ 512*a) ∧
      (∀ i < m, a*b i*mass W (rad m i) = 64*(rad m i:ℝ)*N*p i) := by
  intro a
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a^2 = (N:ℝ) * (Real.log N)^2 := by
    unfold a
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs (i : ℕ) (hi : i < m) : 0 < mass W (rad m i) := by
    have hr := radPos m i
    exact lt_of_lt_of_le (by positivity) (massLower W _ hr (hw i hi))
  refine ⟨fun i => 64*(rad m i:ℝ)*N*p i / (a*mass W (rad m i)),?_,?_⟩
  · intro i hi
    have hv := hs i hi
    have hden : 0 < a * mass W (rad m i) := by positivity
    rw [abs_div, abs_of_pos hden, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 64*(rad m i:ℝ)*N), div_le_iff₀ hden]
    calc
      _ ≤ 64*(rad m i:ℝ)*N*(Real.log N)^2 :=
        mul_le_mul_of_nonneg_left (hp i hi) (by positivity)
      _ = 512*a^2*((rad m i:ℝ)/8) := by rw [ha2]; ring
      _ ≤ 512*a^2*mass W (rad m i) :=
        mul_le_mul_of_nonneg_left (massLower _ _ (radPos _ _) (hw i hi)) (by positivity)
      _ = _ := by ring
  · intro i hi
    have hv := hs i hi
    field_simp


set_option maxHeartbeats 540000 in
private lemma rounding (q N : ℕ) (hq : 3 ≤ q) (hd : q ∣ N) (f : ℕ → ℝ)
    (hz : f 0 = 0) (hn : f N = 0) (hl : ∀ x, |deriv f x| ≤ 1) :
    ∃ U : Finset ℕ, U ⊆ Icc 1 N ∧ q*U.card = N ∧
      (∀ i ≤ N, |acc (output q U) i - f i| ≤ (q:ℝ)) ∧
      (∀ i ∈ Icc 1 N, |output q U i| ≤ q) := by
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < q := by linarith
  let t (i : ℕ) := ((i:ℝ)+f i)/(q:ℝ)
  let c (i : ℕ) := ⌊t i⌋₊
  have t0 : t 0 = 0 := by simp [t, hz]
  have step (i : ℕ) : t i ≤ t (i+1) ∧ t (i+1) ≤ t i + 1 := by
    have h := hl (i+1)
    rw [deriv, Nat.add_sub_cancel, abs_le] at h
    unfold t
    rw [Nat.cast_add, Nat.cast_one]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith only [h.1]) hpos.le
    · rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
      linarith only [h.2, hqr]
  have tpos (i : ℕ) : 0 ≤ t i := by
    induction i with
    | zero => exact t0.ge
    | succ i ih => exact ih.trans (step i).1
  have inc (i : ℕ) : c i ≤ c (i+1) ∧ c (i+1) ≤ c i + 1 := by
    refine ⟨Nat.floor_mono (step i).1, ?_⟩
    have hu : (c (i+1):ℝ) ≤ t i + 1 := (Nat.floor_le (tpos (i+1))).trans (step i).2
    have hl' : t i < (c i:ℝ)+1 := Nat.lt_floor_add_one _
    have hr : (c (i+1):ℝ) < (c i:ℝ)+2 := by linarith only [hu, hl']
    have hi : c (i+1) < c i + 2 := by exact_mod_cast hr
    omega
  let U := (Icc 1 N).filter (fun j => c (j-1) < c j)
  have hU : U ⊆ Icc 1 N := filter_subset _ _
  have countU (i : ℕ) (hi : i ≤ N) :
      (∑ j ∈ Icc 1 i, if j ∈ U then (1:ℝ) else 0) = (c i:ℝ) := by
    induction i with
    | zero => simp [c, t0]
    | succ i ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ i+1), ih (by omega)]
      have hm : i+1 ∈ U ↔ c i < c (i+1) := by
        rw [show U = (Icc 1 N).filter (fun j => c (j-1) < c j) from rfl,
          mem_filter, mem_Icc, Nat.add_sub_cancel]
        omega
      obtain ⟨hlo, hhi⟩ := inc i
      by_cases h : c i < c (i+1)
      · rw [ite_eq_left (hm.mpr h), show c (i+1) = c i + 1 by omega,
          Nat.cast_add, Nat.cast_one]
      · rw [ite_eq_right (mt hm.mp h), add_zero, show c (i+1) = c i by omega]
  have hcard : U.card = N/q := by
    have h := countU N le_rfl
    have he : (Icc 1 N).filter (fun j => j ∈ U) = U := by
      ext j
      rw [mem_filter]
      exact ⟨And.right, fun hj => ⟨hU hj, hj⟩⟩
    rw [sum_boole, he] at h
    have hc : c N = N/q := by
      unfold c t
      rw [hn, add_zero, Nat.floor_div_natCast, Nat.floor_natCast]
    exact (Nat.cast_injective h).trans hc
  refine ⟨U, hU, by rw [hcard, Nat.mul_div_cancel' hd], ?_, ?_⟩
  · intro i hi
    have he : acc (output q U) i = (q:ℝ)*c i - i := by
      calc
        _ = ∑ j ∈ Icc 1 i, ((q:ℝ)*(if j ∈ U then (1:ℝ) else 0) - 1) := by
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ U <;> simp [output, hj]
        _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, countU i hi, sum_const, nsmul_eq_mul]
          simp [Nat.card_Icc]
    have h1 : (c i:ℝ) ≤ t i := Nat.floor_le (tpos i)
    have h2 : t i < (c i:ℝ) + 1 := Nat.lt_floor_add_one _
    unfold t at h1 h2
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    rw [he, abs_le]
    constructor <;> linarith only [h1, h2, hpos]
  · intro i _
    unfold output
    split <;> rw [abs_le] <;> constructor <;> linarith only [hqr]


private lemma bilAcc (f : ℕ → ℝ) (hz : f 0 = 0) (k : ℕ) : acc (deriv f) k = f k := by
  have eq : Icc 1 k = Ioc 0 k := by
    ext i
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [acc,eq,partSum,hz,sub_zero]

private lemma bilExpand (N : ℕ) (a b : ℕ → ℝ) :
    tri N a b = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
      if i+j ≤ N then a i * b j else 0 := by
  unfold tri
  apply sum_congr rfl
  intro i _
  have eq : ((Icc 1 N).filter fun j => i+j ≤ N) = Icc 1 (N-i) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,eq,acc,mul_sum]

private lemma bilSwap (N : ℕ) (a b : ℕ → ℝ) : tri N a b = tri N b a := by
  rw [bilExpand,bilExpand,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm j i,mul_comm (a j) (b i)]

private lemma triClose (N q : ℕ) (a f : ℕ → ℝ) (hz : f 0 = 0)
    (hl : ∀ x, |deriv f x| ≤ 1) (ha : ∀ i ∈ Icc 1 N, |a i| ≤ q)
    (hc : ∀ i ≤ N, |acc a i - f i| ≤ (q:ℝ)) :
    |tri N a a - tri N (deriv f) (deriv f)| ≤ (N:ℝ) * ((q:ℝ)^2 + q) := by
  have ht (u : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hu : ∀ i ∈ Icc 1 N, |u i| ≤ K) :
      |tri N u a - tri N u (deriv f)| ≤ (N:ℝ) * (K*q) := by
    unfold tri
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Icc 1 N, K*(q:ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [← mul_sub,bilAcc f hz,abs_mul]
        exact mul_le_mul (hu i hi) (hc (N-i) (Nat.sub_le _ _)) (abs_nonneg _) hK
      _ = _ := by simp [Nat.card_Icc]
  have hu := ht (deriv f) 1 zero_le_one (fun i _ => hl i)
  rw [bilSwap N (deriv f) a] at hu
  calc
    _ ≤ |tri N a a - tri N a (deriv f)| +
        |tri N a (deriv f) - tri N (deriv f) (deriv f)| := abs_sub_le _ _ _
    _ ≤ (N:ℝ) * ((q:ℝ)*q) + (N:ℝ) * (1*(q:ℝ)) := by
      exact add_le_add (ht a q (Nat.cast_nonneg _) ha) hu
    _ = _ := by ring

private lemma triCov (W : ℕ) (f : ℕ → ℝ) (hz : f 0 = 0) :
    tri (2*W) (deriv f) (deriv f) = cov W f 0 - cov W f 1 := by
  have eq : (∑ x ∈ range (2*W+1), f (x-1) * f (2*W-x)) = cov W f 1 := by
    simpa only [Nat.sub_zero,Nat.add_zero] using covShift W f hz 1 0
  calc
    _ = ∑ x ∈ Icc 1 (2*W), deriv f x * f (2*W-x) := by
      simp only [tri,bilAcc f hz]
    _ = ∑ x ∈ range (2*W+1), deriv f x * f (2*W-x) := by
      apply sum_subset
      · intro x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hx).2)
      · intro x hx hn
        simp only [mem_range,mem_Icc] at hx hn
        have h0 : x = 0 := by omega
        simp [h0,deriv]
    _ = _ := by
      simp only [deriv,sub_mul,sum_sub_distrib]
      rw [eq]
      simp only [cov,Nat.sub_zero]



private lemma winAcc (N h x : ℕ) (a : ℕ → ℝ) :
    win N a h x = acc a (min x N) - acc a (min (x-h) N) := by
  have hi (n : ℕ) : Ioc 0 n = Icc 1 n := by
    ext i
    simp only [mem_Icc, mem_Ioc]
    omega
  have hw : Ioc (x-h) (min x N) = Ioc (min (x-h) N) (min x N) := by
    ext i
    simp only [mem_Ioc]
    omega
  have hs := sum_Ioc_consecutive a (Nat.zero_le (min (x-h) N))
    (show min (x-h) N ≤ min x N by omega)
  rw [hi, hi] at hs
  unfold win acc
  rw [hw]
  exact eq_sub_of_add_eq ((add_comm _ _).trans hs)

private lemma winClose (N q h : ℕ) (a f : ℕ → ℝ) (hz : f 0 = 0)
    (hf : ∀ x ≥ N, f x = 0) (hc : ∀ i ≤ N, |acc a i - f i| ≤ (q:ℝ)) :
    (∑ x ∈ Icc 1 (2*N), (win N a h x)^2) ≤
    2 * (∑ x ∈ Icc 1 (2*N), (df f h x)^2) + 16*(N:ℝ)*(q:ℝ)^2 := by
  have ha (x : ℕ) : |acc a (min x N) - f x| ≤ (q:ℝ) := by
    by_cases hx0 : x = 0
    · simp [hx0, hz, acc]
    have he : f (min x N) = f x := by
      rcases le_total x N with hx|hx
      · rw [min_eq_left hx]
      · rw [min_eq_right hx, hf N le_rfl, hf x hx]
    rw [← he]
    exact hc _ (min_le_right _ _)
  have hb (x : ℕ) : (win N a h x)^2 ≤ 2*(df f h x)^2 + 8*(q:ℝ)^2 := by
    have hd : |win N a h x - df f h x| ≤ 2*(q:ℝ) := by
      rw [winAcc, df, abs_le]
      obtain ⟨ha1,ha2⟩ := abs_le.mp (ha x)
      obtain ⟨hb1,hb2⟩ := abs_le.mp (ha (x-h))
      constructor <;> linarith only [ha1,ha2,hb1,hb2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hs
    nlinarith only [hs, sq_nonneg (win N a h x - 2*df f h x)]
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), (2*(df f h x)^2 + 8*(q:ℝ)^2) :=
      Finset.sum_le_sum fun x _ => hb x
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

private lemma nSize (m : ℕ) (hm : 64 ≤ m) (q N : ℕ) (hq : q=8*m)
    (hn : N = q * ⌈Real.exp (q:ℝ) / q⌉₊) :
    2^(11*m) ≤ N ∧ N ≤ 2^(12*m) ∧ (q:ℝ) ≤ Real.log N := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (q:ℝ) = 8*m := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  have hN : (N:ℝ) = (q:ℝ) * (⌈Real.exp (q:ℝ) / q⌉₊:ℝ) := by
    rw [hn, Nat.cast_mul]
  have he : (q:ℝ)*(Real.exp (q:ℝ) / q) = Real.exp (q:ℝ) := by field_simp
  have hl : Real.exp (q:ℝ) ≤ (N:ℝ) := by
    rw [hN]
    exact he.symm.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hp.le)
  have hu : (N:ℝ) ≤ 2 * Real.exp (q:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (show 0 ≤ Real.exp (q:ℝ) / q by positivity)).le hp.le
    rw [mul_add, he, mul_one] at ht
    linarith only [ht, hN, Real.add_one_le_exp (q:ℝ)]
  have hl2 : (2:ℝ)^(11*m) ≤ Real.exp (q:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_pow, Real.log_exp, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hq', mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) m)]
  have hu2 : 2 * Real.exp (q:ℝ) ≤ (2:ℝ)^(12*m) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hq', hm', Real.log_two_lt_d9, mul_le_mul_of_nonneg_right
      Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨by exact_mod_cast hl2.trans hl, by exact_mod_cast hu.trans hu2, ?_⟩
  exact (Real.log_exp (q:ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hl)



private lemma vanish (W m x : ℕ) (a : ℝ) (b : ℕ → ℝ)
    (hw : ∀ i < m, 16384*rad m i ≤ W) (hx : 2*x ≤ W ∨ 7*W ≤ 5*x) :
    wave W m a b x = 0 := by
  refine sum_eq_zero ?_
  intro i hi'
  apply outside
  have h := hw i (mem_range.mp hi')
  unfold hit lo hi
  omega

private lemma extra (m q N h : ℕ) (hn : 2^(11*m) ≤ N)
    (hq : (q:ℝ) ≤ Real.log N) (hl : (Real.log N)^2 ≤ (2:ℝ)^m)
    (hh : 1 ≤ h) (hm : h ≤ N) :
    (q:ℝ)^2 ≤ 4*h*(Real.log (2*(N:ℝ)/h))^2 := by
  have ph : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have pn : (0:ℝ) < N := Nat.cast_pos.mpr (hh.trans hm)
  have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2
  by_cases hsmall : h ≤ 2^m
  · have hs : (h:ℝ)^2 ≤ N := by
      have hp := Nat.pow_le_pow_left hsmall 2
      rw [← pow_mul] at hp
      exact_mod_cast hp.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show m*2 ≤ 11*m by omega)).trans hn)
    have hbig : (N:ℝ) ≤ (2*(N:ℝ)/h)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hs pn.le, sq_nonneg (N:ℝ)]
    have ha := Real.log_le_log pn hbig
    rw [Real.log_pow,Nat.cast_ofNat] at ha
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg q) (hq.trans ha) 2
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    linarith only [hb, mul_le_mul_of_nonneg_right hh' (sq_nonneg (Real.log (2*(N:ℝ)/h)))]
  · have hs : (2:ℝ)^m ≤ h := by exact_mod_cast (le_of_not_ge hsmall)
    have ha : (1/2:ℝ) ≤ Real.log (2*(N:ℝ)/h) := by
      refine (show (1/2:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]).trans ?_
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ ph]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ha 2
    linarith only [hq2,hl,hs,mul_le_mul_of_nonneg_left hb ph.le]

private lemma margin (N m q : ℕ) (hm : 64 ≤ m) (hq : 3 ≤ q)
    (hqL : (q:ℝ) ≤ Real.log N) (hu : Real.log N ≤ 12*(m:ℝ)) :
    (1/48:ℝ)*N*(Real.log N)^3 + (N:ℝ)*((q:ℝ)^2+q) ≤
      (m:ℝ)*N*(Real.log N)^2/2 := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith only [hq']
  have hd : (1/48:ℝ)*(Real.log N)^3 + ((q:ℝ)^2+q) ≤
      (m:ℝ)*(Real.log N)^2/2 := by
    linarith only [h1, pow_le_pow_left₀ (Nat.cast_nonneg q) hqL 2,
      mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.log N)),
      mul_le_mul_of_nonneg_right hm' (sq_nonneg (Real.log N)),sq_nonneg (Real.log N)]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)]

end
end SparseRamp

open SparseRamp Finset
set_option maxHeartbeats 800000 in


theorem Conjectures.TriangleLogSaving.H11 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let z := fun (q : ℝ) (U : Finset ℕ) (i : ℕ) => if i ∈ U then q-1 else -1
let size := fun q : ℕ => q * ⌈Real.exp q / q⌉₊
∃ B u : ℝ, 0 < B ∧ 0 < u ∧ ∀ X : ℕ, ∃ q ≥ max 3 X,
let N := size q
∃ U : Finset ℕ, U ⊆ Finset.Icc 1 N ∧ q*U.card = N ∧
Energy (z q U) N B ∧ u*N*Real.log N^3 ≤ |S (z q U) N N|) := by
  intro S D Energy z size
  refine ⟨10^18, 1/48, by norm_num, by norm_num, ?_⟩
  intro X
  let m := X+64
  let q := 8*m
  have hm : 64 ≤ m := by unfold m; omega
  have q3 : 3 ≤ q := by unfold q; omega
  refine ⟨q, by unfold q m; omega, ?_⟩
  intro N
  obtain ⟨hn,hup,hqL⟩ := nSize m hm q N rfl rfl
  let W := N/2
  have hd : q ∣ N := dvd_mul_right _ _
  have heven : 2 ∣ q := ⟨4*m, by unfold q; ring⟩
  have hnW : N = 2*W := (Nat.mul_div_cancel' (heven.trans hd)).symm
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hl,hl2,hlu,pack⟩ := sizes m N W hm hn hup hnW
  have hq (i : ℕ) (hi : i < m) := (pack i hi).1
  let a := Real.sqrt N * Real.log N
  have ha : 0 < a := by unfold a; positivity
  have hak : |a| ≤ 512*a := by rw [abs_of_pos ha]; linarith only [ha]
  let p := fun _ : ℕ => (Real.log N)^2
  obtain ⟨v,hv,he⟩ := tune W N m hn0 hl hq p
    (fun _ _ => (abs_of_nonneg (sq_nonneg _)).le)
  let f := wave W m a v
  have fz : f 0 = 0 := vanish _ _ _ _ _ hq (Or.inl (by omega))
  have fn (x : ℕ) (hx : x ≥ N) : f x = 0 := vanish _ _ _ _ _ hq (Or.inr (by omega))
  have lip := waveLip W m a (512*a) v hm hak hv (fun i hi => (pack i hi).2)
  obtain ⟨U,hU,hcard,hc,haU⟩ := rounding q N q3 hd f fz (fn _ le_rfl) lip
  refine ⟨U,hU,hcard,?_,?_⟩
  · intro h h1 hh
    change (∑ x ∈ Icc 1 (2*N), (win N (output q U) h x)^2) ≤ _
    refine (winClose N q h (output q U) f fz fn hc).trans ?_
    have en := (waveEnergy W m N h a (512*a) v hm hak hv hq).trans
      (globalEnergy m N h hm hn hup h1 hh hl2)
    have er := extra m q N h hn hqL hl2 h1 hh
    change (∑ x ∈ Icc 1 (2*N), (df f h x)^2) ≤ _ at en
    linarith only [en, mul_le_mul_of_nonneg_left er (Nat.cast_nonneg N),
      show (0:ℝ) ≤ h*(N:ℝ)*(Real.log (2*(N:ℝ)/h))^2 by positivity]
  · have cz : cov W f 0 = 0 := by
      unfold f
      rw [covWave W m a v hm hq 0 (Or.inl rfl)]
      simp
    have co : cov W f 1 = -(m:ℝ)*N*(Real.log N)^2/2 := by
      have h := covPower W N m a v p hm hq he 0
      rw [pow_zero] at h
      rw [show cov W f 1 = _ from h]
      simp [p]
      <;> ring
    have ts := triCov W f fz
    rw [← hnW,cz,co] at ts
    have tr := triClose N q (output q U) f fz lip haU hc
    rw [ts] at tr
    have tie : S (z q U) N N = tri N (output q U) (output q U) := by
      simp only [S,z,tri,acc,output,min_self,min_eq_right (Nat.sub_le N _)]
    rw [tie]
    refine le_trans ?_ (le_abs_self _)
    linarith only [(abs_le.mp tr).1, margin N m q hm q3 hqL hlu]
