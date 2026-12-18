import Mathlib

-- Adapted from W17 by sputnikl957, verified at fd5425a96, Apache 2.0.
-- The normalization N and convolution center 2W are now independent.

namespace Wseq

open Finset
noncomputable section

private def rad (m i : ℕ) : ℕ := 2^(8*m+i-7)
private def hit (W r x : ℕ) : Prop :=
  (x+47*r < W ∧ W < x+49*r) ∨ (x+79*r < W ∧ W < x+81*r)
private def spike (W r a x : ℕ) : ℝ := ((r - Nat.dist W (x+a*r) : ℕ) : ℝ) / r
private def pkt (W r : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  a * spike W r 48 x + b * spike W r 80 x
private def mass (W r : ℕ) : ℝ :=
  ∑ x ∈ range (2*W+1), ((spike W r 48 x)^2 + (spike W r 80 x)^2)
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

private lemma outside {W r x : ℕ} (a b : ℝ) (hx : ¬ hit W r x) : pkt W r a b x = 0 := by
  unfold hit at hx
  have h₁ : r - Nat.dist W (x+48*r) = 0 := by unfold Nat.dist; omega
  have h₂ : r - Nat.dist W (x+80*r) = 0 := by unfold Nat.dist; omega
  simp only [pkt, spike, h₁, h₂, Nat.cast_zero, zero_div, mul_zero, add_zero]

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

private lemma geoEnvelope {W r x : ℕ} (h : hit W r x) :
    x + 47*r < W ∧ W < x + 81*r := by
  unfold hit at h
  omega

private lemma hitUnique {W m i j x : ℕ} (hm : 64 ≤ m)
    (hi : hit W (rad m i) x) (hj : hit W (rad m j) x) : i = j := by
  have h₁ := geoEnvelope hi
  have h₂ := geoEnvelope hj
  rcases lt_trichotomy i j with h | h | h
  · have h₃ := geoStep hm h
    omega
  · exact h
  · have h₃ := geoStep hm h
    omega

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

set_option maxHeartbeats 500000 in
private lemma geoNo64 {W r s x y d : ℕ} (hs : x+y+d = 2*W)
    (hi : hit W r x) (hj : hit W s y)
    (hc : r = s ∨ r = 2*s ∨ r = 4*s ∨ 8*s ≤ r) : d ≠ 64*r := by
  unfold hit at hi hj
  rcases hc with h | h | h | h <;> omega

set_option maxHeartbeats 500000 in
private lemma geoOrdered {W m i j x y d : ℕ} (hm : 64 ≤ m) (h : j ≤ i)
    (hh : d = 0 ∨ ∃ p : ℕ, d = 2^p) (hs : x+y+d = 2*W)
    (hi : hit W (rad m i) x) (hj : hit W (rad m j) y) :
    i = j ∧ d = 128*rad m i := by
  have h₁ := geoEnvelope hi
  have h₂ := geoEnvelope hj
  have hc := geoCases hm h
  have hlo : 32*rad m i < d := by omega
  have hhi : d < 256*rad m i := by omega
  have hd : d = 64*rad m i ∨ d = 128*rad m i :=
    geoBand (n := 8*m+i-7) hh hlo hhi
  have hd' := hd.resolve_left (geoNo64 hs hi hj hc)
  refine ⟨?_, hd'⟩
  by_contra hne
  have hj' := geoStep hm (show j < i by omega)
  omega

private lemma hitPair {W m i j x y d : ℕ} (hm : 64 ≤ m)
    (hh : d = 0 ∨ ∃ p : ℕ, d = 2^p) (hs : x+y+d = 2*W)
    (hi : hit W (rad m i) x) (hj : hit W (rad m j) y) :
    i = j ∧ d = 128*rad m i := by
  rcases le_total j i with h | h
  · exact geoOrdered hm h hh hs hi hj
  · obtain ⟨he,hd⟩ := geoOrdered hm h hh (show y+x+d = 2*W by omega) hj hi
    exact ⟨he.symm, by rw [he] at hd; exact hd⟩

private lemma massLower (W r : ℕ) (hr : 0 < r) (hw : 256*r ≤ W) :
    (r:ℝ)/8 ≤ mass W r := by
  let J := Icc (W-48*r) (W-48*r+r/2)
  have hj : J ⊆ range (2*W+1) := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    exact mem_range.mpr (by omega)
  have hc : (r:ℝ) ≤ 2*(J.card:ℝ) := by
    have hh : r ≤ 2*J.card := by
      dsimp only [J]
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh
  have hs (x : ℕ) (hx : x ∈ J) : (1:ℝ)/2 ≤ spike W r 48 x := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    have hh : r ≤ 2*(r-Nat.dist W (x+48*r)) := by
      rw [Nat.dist_eq_sub_of_le (show W ≤ x+48*r by omega)]
      omega
    have hcast : (r:ℝ) ≤ 2*((r-Nat.dist W (x+48*r) : ℕ):ℝ) := by exact_mod_cast hh
    unfold spike
    rw [le_div_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r)]
    linarith only [hcast]
  unfold mass
  calc
    _ ≤ ∑ _x ∈ J, (1:ℝ)/4 := by rw [sum_const, nsmul_eq_mul]; linarith only [hc]
    _ ≤ ∑ x ∈ J, ((spike W r 48 x)^2 + (spike W r 80 x)^2) := by
      apply sum_le_sum
      intro x hx
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (hs x hx) 2
      linarith only [hh, sq_nonneg (spike W r 80 x)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hj
      (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma pulseFlip (W r j k x : ℕ) (hw : 256*r ≤ W)
    (hj : j*r+k*r = 128*r) :
    spike W r j (2*W-x-128*r) = spike W r k x := by
  unfold spike
  by_cases hx : x+128*r ≤ 2*W
  · have he : Nat.dist W (2*W-x-128*r+j*r) = Nat.dist W (x+k*r) := by
      rw [Nat.dist_comm W (x+k*r)]
      exact Nat.dist_eq_intro (by omega)
    rw [he]
  · have h₁ : r-Nat.dist W (2*W-x-128*r+j*r) = 0 := by unfold Nat.dist; omega
    have h₂ : r-Nat.dist W (x+k*r) = 0 := by unfold Nat.dist; omega
    rw [h₁,h₂]

private lemma pktProd (W r : ℕ) (a b : ℝ) (hr : 0 < r) (hw : 256*r ≤ W) :
    cov W (pkt W r a b) (128*r) = a*b*mass W r := by
  unfold cov mass
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  unfold pkt
  rw [pulseFlip W r 48 80 x hw (by omega), pulseFlip W r 80 48 x hw (by omega)]
  by_cases hx : W ≤ x+64*r
  · have hz : spike W r 80 x = 0 := by
      unfold spike
      rw [show r-Nat.dist W (x+80*r) = 0 by unfold Nat.dist; omega]
      simp
    rw [hz]
    ring
  · have hz : spike W r 48 x = 0 := by
      unfold spike
      rw [show r-Nat.dist W (x+48*r) = 0 by unfold Nat.dist; omega]
      simp
    rw [hz]
    ring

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

private lemma pktLip (W r : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K) (x h : ℕ) :
    |pkt W r a b x - pkt W r a b (x-h)| ≤ 2*K*(min h r:ℕ)/r := by
  have hp (j : ℕ) (c : ℝ) (hc : |c| ≤ K) :
      |c * spike W r j x - c * spike W r j (x-h)| ≤ K * (((min h r : ℕ):ℝ)/r) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hc (pulseLip W r j x h) (abs_nonneg _) ((abs_nonneg c).trans hc)
  unfold pkt
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (hp 48 a ha) (hp 80 b hb)).trans_eq ?_)
  ring

private lemma pktEnergy (W r N h : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K)
    (hr : 0 < r) (hw : 256*r ≤ W) :
    (∑ x ∈ Icc 1 (2*N), (df (pkt W r a b) h x)^2) ≤
      1024*K^2 * (((min h r : ℕ) : ℝ)^2 / (r:ℝ)) := by
  let J := Ioc (W-81*r) W ∪ Ioc (W-81*r+h) (W+h)
  let I := Icc 1 (2*N) ∩ J
  have hc : (I.card:ℝ) ≤ 256*(r:ℝ) := by
    have hJ : J.card ≤ 256*r := by
      refine (card_union_le (Ioc (W-81*r) W) (Ioc (W-81*r+h) (W+h))).trans ?_
      rw [Nat.card_Ioc, Nat.card_Ioc]
      omega
    have hI : I.card ≤ 256*r :=
      (card_le_card (inter_subset_right (s₁ := Icc 1 (2*N)) (s₂ := J))).trans hJ
    exact_mod_cast hI
  have hz (x : ℕ) (hx : x ∉ J) : df (pkt W r a b) h x = 0 := by
    simp only [J, mem_union, mem_Ioc] at hx
    have hu : ¬ hit W r x := by unfold hit; omega
    have hv : ¬ hit W r (x-h) := by unfold hit; omega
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
    _ ≤ ∑ _x ∈ I, (2*K*(min h r:ℕ)/r)^2 := by
      apply sum_le_sum
      intro x _
      have hq := pow_le_pow_left₀ (abs_nonneg _) (pktLip W r a b K ha hb x h) 2
      rw [sq_abs] at hq
      exact hq
    _ = (I.card:ℝ) * (2*K*(min h r:ℕ)/r)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 256*(r:ℝ) * (2*K*(min h r:ℕ)/r)^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp; ring

private lemma covWave (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hw : ∀ i < m, 256*rad m i ≤ W) (d : ℕ)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) :
    cov W (wave W m a b) d =
      ∑ i ∈ range m, if d = 128*rad m i then a*b i*mass W (rad m i) else 0 := by
  let P (i : ℕ) := pkt W (rad m i) a (b i)
  have vanish (x i j : ℕ) (hj : j < m)
      (hbad : ¬ (i = j ∧ d = 128*rad m i)) :
      P i x * P j (2*W-x-d) = 0 := by
    by_cases hx : hit W (rad m i) x
    · by_cases hy : hit W (rad m j) (2*W-x-d)
      · have h₁ := (geoEnvelope hy).2
        have h₂ := hw j hj
        have hs : x + (2*W-x-d) + d = 2*W := by omega
        exact (hbad (hitPair hm hd hs hx hy)).elim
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
  by_cases he : d = 128*rad m i
  · rw [ite_eq_left he]
    change cov W (P i) d = _
    rw [he]
    exact pktProd W (rad m i) a (b i) (radPos m i) (hw i (mem_range.mp hi))
  · rw [ite_eq_right he]
    exact sum_eq_zero fun x _ => vanish x i i (mem_range.mp hi) (fun h => he h.2)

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
private lemma globalEnergy (m N h : ℕ) (hm : 64 ≤ m) (hn : N = 2^(12*m))
    (h1 : 1 ≤ h) (hh : h ≤ N) (hL : (Real.log N)^2 ≤ (2:ℝ)^m) :
    2048*(512*(Real.sqrt N * Real.log N))^2 *
      (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) ≤
    (10:ℝ)^14*h*N*(Real.log (2*(N:ℝ)/h))^2 := by
  have ph : 0 < (h:ℝ) := Nat.cast_pos.mpr h1
  have pn : (N:ℝ) = (2:ℝ)^(12*m) := by exact_mod_cast hn
  have pl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast h1.trans hh)
  have sqn : (512*(Real.sqrt N * Real.log N))^2 =
      (512:ℝ)^2*((N:ℝ)*(Real.log N)^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [sqn]
  obtain ⟨sumH, sumR⟩ := scaleSum m h hm
  by_cases hs : (h:ℝ) ≤ (2:ℝ)^(10*m)
  · have hr : (2:ℝ)^(2*m) ≤ 2*(N:ℝ)/h := by
      rw [le_div_iff₀ ph]
      calc
        _ ≤ (2:ℝ)^(2*m) * (2:ℝ)^(10*m) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (N:ℝ) := by rw [← pow_add, show 2*m+10*m = 12*m by omega, pn]
        _ ≤ 2*(N:ℝ) := by linarith only [show 0 ≤ (N:ℝ) by positivity]
    have hl : Real.log N ≤ 6*Real.log (2*(N:ℝ)/h) := by
      have he : Real.log N = 6*Real.log ((2:ℝ)^(2*m)) := by
        rw [pn, Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hr) (by norm_num)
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
private lemma sizes (m N W : ℕ) (hm : 64 ≤ m) (hn : N = 2^(12*m)) (hw : N = 2*W) :
    0 < Real.log N ∧ (Real.log N)^2 ≤ (2:ℝ)^m ∧
    ∀ i < m, 256*rad m i ≤ W ∧ 4*(512*(Real.sqrt N * Real.log N)) ≤ rad m i ∧
      8*m+i < N ∧ 4*2^(8*m+i) ≤ N ∧ Real.log N ≤ (2:ℝ)^(8*m+i) ∧
      (2:ℝ)^(8*m+i)*(Real.log N)^2 ≤ N := by
  have ltN : 12*m < N := by rw [hn]; exact Nat.lt_two_pow_self
  have pn : (N:ℝ) = (2:ℝ)^(12*m) := by exact_mod_cast hn
  have lp : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have log₁ : Real.log N ≤ 12*(m:ℝ) := by
    rw [pn, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith only [Real.log_two_lt_d9])
  have log₂ : (Real.log N)^2 ≤ (2:ℝ)^m := by
    refine (pow_le_pow_left₀ lp.le log₁ 2).trans ?_
    exact_mod_cast sizePoly m hm
  have log₃ : Real.log N ≤ (2:ℝ)^m := by
    have hsq : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    nlinarith only [log₂, hsq, sq_nonneg (Real.log N - 1)]
  have hs : Real.sqrt N = (2:ℝ)^(6*m) := by
    rw [pn, show 12*m = 6*m*2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  refine ⟨lp, log₂, ?_⟩
  intro i hi
  have big : 4*2^(8*m+i) ≤ N := by
    rw [hn, show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  refine ⟨?_, ?_, by omega, big, ?_, ?_⟩
  · have e := radH m i hm
    omega
  · calc
      _ ≤ 4*(512*(Real.sqrt N * (2:ℝ)^m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left log₃ (Real.sqrt_nonneg _)) (by norm_num)) (by norm_num)
      _ = (2:ℝ)^(11+(6*m+m)) := by
        rw [hs, pow_add (2:ℝ) 11, pow_add (2:ℝ) (6*m)]
        ring
      _ ≤ (rad m i:ℝ) := by
        rw [rad, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact log₃.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · refine (mul_le_mul_of_nonneg_left log₂ (by positivity : 0 ≤ (2:ℝ)^(8*m+i))).trans ?_
    rw [← pow_add, pn]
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
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (hK : ∀ i < m, 4*K ≤ rad m i)
    (x : ℕ) : |deriv (wave W m a b) x| ≤ 1 := by
  have hh (i : ℕ) (hi : i ∈ range m) : |df (pkt W (rad m i) a (b i)) 1 x| ≤ 1/2 := by
    refine (pktLip W (rad m i) a (b i) K ha (hb i (mem_range.mp hi)) x 1).trans ?_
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
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (hw : ∀ i < m, 256*rad m i ≤ W) :
    (∑ x ∈ Icc 1 (2*N), (df (wave W m a b) h x)^2) ≤
      2048*K^2 * (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) := by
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
    _ ≤ 2 * ∑ i ∈ range m, 1024*K^2 * (((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro i hi
      exact pktEnergy _ _ _ _ _ _ _ ha (hb i (mem_range.mp hi)) (radPos _ _)
        (hw i (mem_range.mp hi))
    _ = _ := by rw [← mul_sum]; ring

private lemma covAt (W N m : ℕ) (a : ℝ) (b p : ℕ → ℝ) (hm : 64 ≤ m)
    (hw : ∀ i < m, 256*rad m i ≤ W)
    (he : ∀ i < m, a*b i*mass W (rad m i) = 64*(rad m i:ℝ)*N*p i) (t : ℕ) :
    cov W (wave W m a b) (2^t) = (2:ℝ)^t*N/2 *
      (if 8*m ≤ t ∧ t < 9*m then p (t-8*m) else 0) := by
  rw [covWave W m a b hm hw (2^t) (Or.inr ⟨t, rfl⟩)]
  have indexEq (i : ℕ) (h : 2^t = 128*rad m i) : t = 8*m+i := by
    rw [radH m i hm] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) h
  by_cases ht : 8*m ≤ t ∧ t < 9*m
  · have hi : t-8*m < m := by omega
    have hpow : 2^t = 128*rad m (t-8*m) := by
      rw [radH m (t-8*m) hm, Nat.add_sub_of_le ht.1]
    have hr : (2:ℝ)^t = 128*(rad m (t-8*m):ℝ) := by exact_mod_cast hpow
    rw [ite_eq_left ht, sum_eq_single (t-8*m)]
    · rw [ite_eq_left hpow, he _ hi, hr]
      ring
    · intro j _ hj
      refine ite_eq_right ?_
      intro heq
      have := indexEq j heq
      omega
    · intro h
      exact (h (mem_range.mpr hi)).elim
  · rw [ite_eq_right ht, mul_zero]
    refine sum_eq_zero fun j hj => ite_eq_right ?_
    intro heq
    have h₁ := indexEq j heq
    have h₂ := mem_range.mp hj
    omega

private lemma covZ (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hw : ∀ i < m, 256*rad m i ≤ W) :
    cov W (wave W m a b) 0 = 0 := by
  rw [covWave W m a b hm hw 0 (Or.inl rfl)]
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  rw [radH m i hm]
  exact (pow_pos (by decide : 0 < (2:ℕ)) (8*m+i)).ne

private lemma tune (W N m : ℕ) (hN : 0 < N) (hl : 0 < Real.log N)
    (hw : ∀ i < m, 256*rad m i ≤ W)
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

private def pref (b : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, b i
private def extP (m : ℕ) (b : ℕ → ℝ) (t : ℕ) :=
  if 8*m ≤ t ∧ t < 9*m then pref b (t-8*m) else 0

private lemma extStep (m t : ℕ) (b : ℕ → ℝ) (hb : pref b m = 0) :
    extP m b (t+1) - extP m b t = if 8*m ≤ t ∧ t < 9*m then b (t-8*m) else 0 := by
  by_cases h : 8*m ≤ t ∧ t < 9*m
  · have he : extP m b (t+1) = pref b (t-8*m+1) := by
      unfold extP
      split
      · rw [show t+1-8*m = t-8*m+1 by omega]
      · rw [show t-8*m+1 = m by omega, hb]
    rw [he, extP, ite_eq_left h, ite_eq_left h, pref, sum_range_succ, pref]
    ring
  · rw [extP, extP, ite_eq_right h, ite_eq_right h]
    split
    · rw [show t+1-8*m = 0 by omega]
      simp [pref]
    · ring

private lemma realize (W N m : ℕ) (a : ℝ) (b v : ℕ → ℝ) (hm : 64 ≤ m)
    (hN : 0 < N) (hw : ∀ i < m, 256*rad m i ≤ W)
    (hv : pref v m = 0)
    (he : ∀ i < m, a*b i*mass W (rad m i) = 64*(rad m i:ℝ)*N*pref v i)
    (h0 : wave W m a b 0 = 0) (t : ℕ) :
    (∑ x ∈ Ico 1 (2*W), df (wave W m a b) (2^t) x * df (wave W m a b) (2^t) (2*W-x)) /
      (((2^t:ℕ):ℝ)*N) = if 8*m ≤ t ∧ t < 9*m then v (t-8*m) else 0 := by
  have ck (i : ℕ) : cov W (wave W m a b) (2^i) = (2:ℝ)^i*N/2 * extP m v i :=
    covAt W N m a b (pref v) hm hw he i
  have ht := conv W (wave W m a b) h0 (2^t)
  rw [covZ W m a b hm hw, show 2*2^t = 2^(t+1) by rw [pow_succ, mul_comm],
    ck, ck] at ht
  rw [ht, ← extStep m t v hv, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_iff (by positivity : (2:ℝ)^t*N ≠ 0), pow_succ]
  ring

private lemma vanish (W m x : ℕ) (a : ℝ) (b : ℕ → ℝ)
    (hw : ∀ i < m, 256*rad m i ≤ W) (hx : 2*x ≤ W ∨ W ≤ x) :
    wave W m a b x = 0 := by
  refine sum_eq_zero ?_
  intro i hi
  apply outside
  have h := hw i (mem_range.mp hi)
  unfold hit
  omega


private def confined (W D : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x, f x ≠ 0 → W ≤ x+D ∧ x ≤ W

private def win (N : ℕ) (a : ℕ → ℝ) (h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j

private def cost7 (N h : ℕ) : ℝ :=
  (10:ℝ)^14*h*N*(Real.log (2*(N:ℝ)/h))^2


private lemma oneCenter (m N D W : ℕ) (hm : 64 ≤ m) (hn : N = 2^(12*m))
    (hW : N ≤ 2*W) (hh : ∀ i < m, 2^(8*m+i) ≤ D)
    (b : ℕ → ℝ) (hb : pref b m = 0)
    (hp : ∀ i ≤ m, |pref b i| ≤ (Real.log N)^2) :
    ∃ f : ℕ → ℝ, confined W D f ∧ (∀ x, |deriv f x| ≤ 1) ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ N →
        (∑ x ∈ Icc 1 (2*N), (df f h x)^2) ≤ cost7 N h) ∧
      ∀ j < m,
        (∑ x ∈ Ico 1 (2*W), df f (2^(8*m+j)) x * df f (2^(8*m+j)) (2*W-x)) /
          (((2^(8*m+j):ℕ):ℝ)*N) = b j := by
  have hnW : N = 2*(N/2) :=
    (Nat.mul_div_cancel' (show 2 ∣ N from by
      rw [hn]
      exact dvd_pow_self 2 (show 12*m ≠ 0 by omega))).symm
  have hn0 : 0 < N := by rw [hn]; positivity
  obtain ⟨hl,hl2,pack⟩ := sizes m N (N/2) hm hn hnW
  have hw (i : ℕ) (hi : i < m) : 256*rad m i ≤ W :=
    (pack i hi).1.trans (by omega)
  let a := Real.sqrt N * Real.log N
  have ha : 0 < a := by unfold a; positivity
  have hak : |a| ≤ 512*a := by rw [abs_of_pos ha]; linarith only [ha]
  obtain ⟨v,hv,he⟩ := tune W N m hn0 hl hw (pref b) (fun i hi => hp i hi.le)
  let f := wave W m a v
  have fz : f 0 = 0 := vanish _ _ _ _ _ hw (Or.inl (by omega))
  refine ⟨f, ?_, waveLip W m a (512*a) v hm hak hv (fun i hi => (pack i hi).2.1), ?_, ?_⟩
  · intro x hx
    by_contra bad
    apply hx
    refine sum_eq_zero ?_
    intro i hi
    apply outside
    have bound := hh i (mem_range.mp hi)
    rw [← radH m i hm] at bound
    unfold hit
    omega
  · intro h h1 hhN
    exact (waveEnergy W m N h a (512*a) v hm hak hv hw).trans
      (globalEnergy m N h hm hn h1 hhN hl2)
  · intro j hj
    have H := realize W N m a v b hm hn0 hw hb he fz (8*m+j)
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left] at H
    exact H

private lemma sepDf {W D h x : ℕ} {f : ℕ → ℝ} (hf : confined W D f)
    (hh : h ≤ D) (hne : df f h x ≠ 0) : W ≤ x+D ∧ x ≤ W+D := by
  by_cases hx : f x = 0
  · have hy : f (x-h) ≠ 0 := by
      intro he
      exact hne (by rw [df, hx, he, sub_self])
    obtain ⟨hl, hu⟩ := hf _ hy
    omega
  · obtain ⟨hl, hu⟩ := hf _ hx
    omega

private lemma sepAdd (f g : ℕ → ℝ) (h x : ℕ) :
    df (f+g) h x = df f h x + df g h x := by
  simp only [df, Pi.add_apply]
  ring

private lemma sep (W V D : ℕ) (f g : ℕ → ℝ) (hf : confined W D f)
    (hg : confined V D g) (gap : W+4*D < V ∨ V+4*D < W) (h : ℕ) (hh : h ≤ D)
    (x : ℕ) (hx : x ≤ 2*W) :
    df (f+g) h x * df (f+g) h (2*W-x) = df f h x * df f h (2*W-x) := by
  have off (i j : ℕ) (he : i+j = 2*W) (hi : df g h i ≠ 0) :
      df f h j = 0 ∧ df g h j = 0 := by
    obtain ⟨hl, hu⟩ := sepDf hg hh hi
    constructor
    · by_contra hn
      obtain ⟨hl', hu'⟩ := sepDf hf hh hn
      omega
    · by_contra hn
      obtain ⟨hl', hu'⟩ := sepDf hg hh hn
      omega
  rw [sepAdd, sepAdd]
  by_cases hi : df g h x = 0
  · by_cases hj : df g h (2*W-x) = 0
    · simp only [hi, hj, add_zero]
    · have hz := (off (2*W-x) x (by omega) hj).1
      simp only [hz, hi, add_zero, zero_mul]
  · obtain ⟨hy, hy'⟩ := off x (2*W-x) (by omega) hi
    simp only [hy, hy', add_zero, mul_zero]

private lemma lipSum (W V D : ℕ) (f g : ℕ → ℝ) (hf : confined W D f)
    (hg : confined V D g) (gap : W+4*D < V) (hd : 1 ≤ D)
    (lf : ∀ x, |deriv f x| ≤ 1) (lg : ∀ x, |deriv g x| ≤ 1) (x : ℕ) :
    |deriv (f+g) x| ≤ 1 := by
  change |df (f+g) 1 x| ≤ 1
  rw [sepAdd]
  by_cases hi : df f 1 x = 0
  · rw [hi, zero_add]
    exact lg x
  · have hj : df g 1 x = 0 := by
      by_contra hn
      obtain ⟨hl, hu⟩ := sepDf hf hd hi
      obtain ⟨hl', hu'⟩ := sepDf hg hd hn
      omega
    rw [hj, add_zero]
    exact lf x


private lemma cutWin (N : ℕ) (f : ℕ → ℝ) (hf : ∀ x > N, deriv f x = 0) (h x : ℕ) :
    win N (deriv f) h x = df f h x := by
  rw [win, ← dSum]
  apply sum_subset
  · intro y hy
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hy
    exact mem_Ioc.mpr ⟨lo,hi.trans (min_le_left _ _)⟩
  · intro y hy hn
    simp only [mem_Ioc,le_min_iff] at hy hn
    exact hf y (by omega)

private lemma energySum (N h : ℕ) (f g : ℕ → ℝ)
    (hf : (∑ x ∈ Icc 1 (2*N), (df f h x)^2) ≤ cost7 N h)
    (hg : (∑ x ∈ Icc 1 (2*N), (df g h x)^2) ≤ cost7 N h) :
    (∑ x ∈ Icc 1 (2*N), (df (f+g) h x)^2) ≤
      (4*10^14:ℝ)*h*N*(Real.log (2*(N:ℝ)/h))^2 := by
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), (2*(df f h x)^2 + 2*(df g h x)^2) := by
      apply sum_le_sum
      intro x _
      have he : df (f+g) h x = df f h x + df g h x := by
        simp only [df,Pi.add_apply]
        ring
      rw [he]
      linarith only [sq_nonneg (df f h x - df g h x)]
    _ ≤ 4 * cost7 N h := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [hf,hg]
    _ = _ := by unfold cost7; ring



private lemma midPair (N W V D : ℕ) (f g : ℕ → ℝ)
    (hf : confined W D f) (hg : confined V D g)
    (hn : N = 256*D) (hw : W = 128*D) (hv : V = 144*D) (hd : 1 ≤ D) :
    (∀ x, x < N/4 ∨ 3*N/4 < x → deriv (f+g) x = 0) ∧
    (∑ x ∈ Icc 1 N, deriv (f+g) x) = 0 := by
  have hout (x : ℕ) (hx : x ≤ N/4 ∨ 3*N/4 ≤ x) : (f+g) x = 0 := by
    have h1 : f x = 0 := by
      by_contra h
      obtain ⟨hl,hr⟩ := hf x h
      omega
    have h2 : g x = 0 := by
      by_contra h
      obtain ⟨hl,hr⟩ := hg x h
      omega
    rw [Pi.add_apply, h1, h2, add_zero]
  constructor
  · intro x hx
    rw [deriv, hout x (by omega), hout (x-1) (by omega), sub_zero]
  · have he : Icc 1 N = Ioc 0 N := by
      ext x
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [he, partSum, hout N (by omega), hout 0 (by omega), sub_zero]

private lemma smallShift (m N D : ℕ) (hm : 64 ≤ m) (hn : N = 2^(12*m))
    (hd : N = 256*D) (j : ℕ) (hj : j < m) : 2^(8*m+j) ≤ D := by
  have h : 256 * 2^(8*m+j) ≤ 256 * D := by
    calc
      _ = (2:ℕ)^(8+(8*m+j)) := (pow_add (2:ℕ) 8 (8*m+j)).symm
      _ ≤ 2^(12*m) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := hn.symm.trans hd
  omega


end
end Wseq

open Wseq Finset



theorem Conjectures.TriangleLogSaving.H7 : (open scoped Classical in
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
let mid := fun (a : ℕ → ℝ) (N : ℕ) =>
  ∀ i ∈ Finset.Icc 1 N, i < N/4 ∨ 3*N/4 < i → a i = 0
∃ B : ℝ, 0 < B ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
let N : ℕ := 2^(12*m)
let L := Real.log N
let valid := fun w : ℕ → ℝ =>
  (∑ j ∈ Finset.range m, w j) = 0 ∧ ∀ r ≤ m, |∑ j ∈ Finset.range r, w j| ≤ L^2
∀ u v : ℕ → ℝ, valid u → valid v →
∃ a : ℕ → ℝ, Good a N B ∧ mid a N ∧
∀ j < m, A a N (2^(8*m+j)) N = u j ∧ A a N (2^(8*m+j)) (N+N/8) = v j) := by
  dsimp only
  refine ⟨4*10^14, by norm_num, 64, by norm_num, ?_⟩
  intro m hm u v hu hv
  let N := 2^(12*m)
  let D := N/256
  let W := 128*D
  let V := 144*D
  have hn : N = 2^(12*m) := rfl
  have hn0 : 0 < N := by rw [hn]; positivity
  have hD : N = 256*D := by
    have hd : 256 ∣ N := by
      rw [hn]
      exact pow_dvd_pow 2 (show 8 ≤ 12*m by omega)
    exact (Nat.mul_div_cancel' hd).symm
  have hd : 1 ≤ D := by omega
  have gap : W + 4*D < V := by omega
  have shift := smallShift m N D hm hn hD
  obtain ⟨f,hf,lf,ef,tf⟩ := oneCenter m N D W hm hn (by omega) shift u hu.1 hu.2
  obtain ⟨g,hg,lg,eg,tg⟩ := oneCenter m N D V hm hn (by omega) shift v hv.1 hv.2
  obtain ⟨mid,z⟩ := midPair N W V D f g hf hg hD rfl rfl hd
  have far : ∀ x > N, deriv (f+g) x = 0 := fun x hx => mid x (Or.inr (by omega))
  have hw (h x : ℕ) : (∑ i ∈ Ioc (x-h) (min x N), deriv (f+g) i) = df (f+g) h x :=
    cutWin N (f+g) far h x
  refine ⟨deriv (f+g), ⟨?_,fun i _ => lipSum W V D f g hf hg gap hd lf lg i,z⟩,
    fun i _ => mid i, ?_⟩
  · intro h h1 hN
    change (∑ x ∈ Icc 1 (2*N), (win N (deriv (f+g)) h x)^2) ≤
      (4*10^14:ℝ)*h*N*(Real.log (2*(N:ℝ)/h))^2
    simp only [win, hw]
    exact energySum N h f g (ef h h1 hN) (eg h h1 hN)
  · intro j hj
    have hh := shift j hj
    let h := 2^(8*m+j)
    change ((∑ x ∈ Ico 1 N, win N (deriv (f+g)) h x * win N (deriv (f+g)) h (N-x)) /
      ((h:ℝ)*N) = u j) ∧
      ((∑ x ∈ Ico 1 (N+N/8), win N (deriv (f+g)) h x * win N (deriv (f+g)) h (N+N/8-x)) /
      ((h:ℝ)*N) = v j)
    simp only [win, hw]
    constructor
    · have ht := tf j hj
      rw [show 2*W = N by omega] at ht
      refine Eq.trans ?_ ht
      apply congrArg (fun s : ℝ => s / (((2^(8*m+j):ℕ):ℝ)*N))
      apply sum_congr rfl
      intro x hx
      have hi := (mem_Ico.mp hx).2
      have he := sep W V D f g hf hg (Or.inl gap) _ hh x (by omega)
      rwa [show 2*W = N by omega] at he
    · have ht := tg j hj
      rw [show 2*V = N+N/8 by omega] at ht
      refine Eq.trans ?_ ht
      apply congrArg (fun s : ℝ => s / (((2^(8*m+j):ℕ):ℝ)*N))
      apply sum_congr rfl
      intro x hx
      have hi := (mem_Ico.mp hx).2
      have he := sep V W D g f hg hf (Or.inr gap) _ hh x (by omega)
      rwa [show 2*V = N+N/8 by omega, add_comm g f] at he
