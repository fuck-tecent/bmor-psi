import Mathlib

/- H8. The dyadic packet energy estimates and finite-difference identities
are adapted from the verified H7 (34c8a91fe9de151527a34f9c9ae3de81a58d0760)
and its source W17 by sputnikl957, Apache 2.0. We use a different pair:
a small tent on the left and a signed ramp on the right. Their covariance
is exactly linear up to the target scale, then vanishes at every larger
dyadic displacement. This realizes a single ordinate with zero leakage. -/
namespace DyadicRamps
open Finset
noncomputable section

private def rad (m i : ℕ) : ℕ := 2^(8*m+i-7)

private def left (W r x : ℕ) : Prop := x+5299*r < W ∧ W < x+5301*r
private def right (W r x : ℕ) : Prop := W+5105*r < x ∧ x < W+5302*r
private def hit (W r x : ℕ) : Prop := left W r x ∨ right W r x
private def spike (W r a x : ℕ) : ℝ := ((r - Nat.dist W (x+a*r) : ℕ) : ℝ) / r

private def rise (u l x : ℕ) : ℝ := ((min (x-u) l : ℕ) : ℝ)
private def ramp (W r x : ℕ) : ℝ :=
  (2*rise (W+5105*r) (65*r) x - rise (W+5170*r) (131*r) x +
    rise (W+5301*r) r x) / (256*r)
private def pkt (W r : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  a*spike W r 5300 x + b*ramp W r x
private def mass (W r : ℕ) : ℝ :=
  ∑ x ∈ range (2*W+1), spike W r 5300 x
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


private lemma left_zero {W r x : ℕ} (h : ¬ left W r x) : spike W r 5300 x = 0 := by
  unfold left at h
  unfold spike
  rw [show r-Nat.dist W (x+5300*r) = 0 by unfold Nat.dist; omega]
  simp

private lemma right_zero {W r x : ℕ} (h : ¬ right W r x) : ramp W r x = 0 := by
  unfold right at h
  unfold ramp rise
  by_cases hc : x ≤ W+5105*r
  · rw [show x-(W+5105*r) = 0 by omega, show x-(W+5170*r) = 0 by omega,
        show x-(W+5301*r) = 0 by omega]
    simp
  · rw [min_eq_right (by omega : 65*r ≤ x-(W+5105*r)),
        min_eq_right (by omega : 131*r ≤ x-(W+5170*r)),
        min_eq_right (by omega : r ≤ x-(W+5301*r))]
    push_cast
    ring

private lemma outside {W r x : ℕ} (a b : ℝ) (hx : ¬ hit W r x) : pkt W r a b x = 0 := by
  simp only [pkt,left_zero (fun h => hx (Or.inl h)),right_zero (fun h => hx (Or.inr h)),
    mul_zero,add_zero]

private def deltaRamp (f : ℕ → ℝ) (x : ℕ) := f x - f (x-1)
private def df (f : ℕ → ℝ) (h x : ℕ) := f x - f (x-h)

private lemma partSum (f : ℕ → ℝ) (x : ℕ) :
    ∑ y ∈ Ioc 0 x, deltaRamp f y = f x - f 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le x), ih, deltaRamp, Nat.add_sub_cancel]
    ring

private lemma dSum (f : ℕ → ℝ) (h x : ℕ) :
    (∑ y ∈ Ioc (x-h) x, deltaRamp f y) = df f h x := by
  have he := sum_Ioc_consecutive (deltaRamp f) (Nat.zero_le (x-h)) (Nat.sub_le x h)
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


private lemma hitUnique {W m i j x : ℕ} (hm : 64 ≤ m)
    (hi : hit W (rad m i) x) (hj : hit W (rad m j) x) : i = j := by
  unfold hit left right at hi hj
  rcases lt_trichotomy i j with h|h|h
  · have := geoStep hm h
    omega
  · exact h
  · have := geoStep hm h
    omega

private lemma between {r d : ℕ} (hr : ∃ p : ℕ, r = 2^p)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) : d ≤ r ∨ 2*r ≤ d := by
  obtain ⟨p,rfl⟩ := hr
  rcases hd with rfl|⟨q,rfl⟩
  · omega
  rcases le_or_gt q p with h|h
  · exact Or.inl (Nat.pow_le_pow_right (by decide) h)
  · right
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h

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


private lemma band {r d : ℕ} (hr : ∃ p : ℕ, r = 2^p) (n : ℕ)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) : d ≤ 2^n*r ∨ 2*(2^n*r) ≤ d := by
  obtain ⟨p,rfl⟩ := hr
  exact between ⟨n+p,(pow_add _ _ _).symm⟩ hd

private lemma hitPair {W m i j x y d : ℕ} (hm : 64 ≤ m)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) (hs : x+y+d = 2*W)
    (hi : hit W (rad m i) x) (hj : hit W (rad m j) y) : i = j := by
  have aux {i j x y : ℕ} (h : j < i) (hs : x+y+d = 2*W)
      (hi : hit W (rad m i) x) (hj : hit W (rad m j) y) : False := by
    have h₂ := geoStep hm h
    have h₃ := geoCases hm h.le
    have h₄ := radPos m j
    have hh : ∃ p : ℕ, rad m i = 2^p := ⟨_,rfl⟩
    have h₅ := band hh 11 hd
    have h₆ := band hh 12 hd
    norm_num at h₅ h₆
    unfold hit left right at hi hj
    omega
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (aux h (by omega : y+x+d = 2*W) hj hi)
  · exact h
  · exact False.elim (aux h hs hi hj)

private lemma massLower (W r : ℕ) (hr : 0 < r) (hw : 30000*r ≤ W) :
    (r:ℝ)/8 ≤ mass W r := by
  let J := Icc (W-5300*r) (W-5300*r+r/2)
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
  have hs (x : ℕ) (hx : x ∈ J) : (1:ℝ)/2 ≤ spike W r 5300 x := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    have hh : r ≤ 2*(r-Nat.dist W (x+5300*r)) := by
      rw [Nat.dist_eq_sub_of_le (show W ≤ x+5300*r by omega)]
      omega
    have hcast : (r:ℝ) ≤ 2*((r-Nat.dist W (x+5300*r) : ℕ):ℝ) := by exact_mod_cast hh
    unfold spike
    rw [le_div_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r)]
    linarith only [hcast]

  unfold mass
  calc
    _ ≤ ∑ _x ∈ J, (1:ℝ)/2 := by rw [sum_const,nsmul_eq_mul]; linarith only [hc, Nat.cast_nonneg (α:=ℝ) r]
    _ ≤ ∑ x ∈ J, spike W r 5300 x := sum_le_sum hs
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => by unfold spike; positivity)


private lemma center (W r : ℕ) (hw : 30000*r ≤ W) :
    (∑ x ∈ range (2*W+1), spike W r 5300 x * ((x:ℝ)+5300*r-W)) = 0 := by
  let f (x : ℕ) := spike W r 5300 x * ((x:ℝ)+5300*r-W)
  let J := (range (2*W+1)).filter (fun x => x+10600*r ≤ 2*W)
  have he : ∑ x ∈ range (2*W+1), f x = ∑ x ∈ J, f x := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    have h : ¬ left W r x := by
      unfold left
      simp only [mem_filter,mem_range] at hn
      have := mem_range.mp hx
      omega
    unfold f
    rw [left_zero h,zero_mul]
  have hs : (∑ x ∈ J, f x) = ∑ x ∈ J, -f x := by
    apply sum_bij (fun x _ => 2*W-x-10600*r)
    · intro x hx
      simp only [J,mem_filter,mem_range] at hx ⊢
      omega
    · intro x hx y hy h
      simp only [J,mem_filter,mem_range] at hx hy
      omega
    · intro y hy
      simp only [J,mem_filter,mem_range] at hy
      refine ⟨2*W-y-10600*r,?_,by omega⟩
      simp only [J,mem_filter,mem_range]
      omega
    · intro x hx
      have hh := (mem_filter.mp hx).2
      have hd : Nat.dist W (2*W-x-10600*r+5300*r) = Nat.dist W (x+5300*r) := by
        rw [Nat.dist_comm W (x+5300*r)]
        exact Nat.dist_eq_intro (by omega)
      unfold f spike
      rw [hd,Nat.cast_sub (by omega : 10600*r ≤ 2*W-x),Nat.cast_sub (by omega : x ≤ 2*W)]
      push_cast
      ring
  rw [sum_neg_distrib] at hs
  change (∑ x ∈ range (2*W+1), f x) = _
  linarith only [hs,he]

private lemma rampEval {W r x d : ℕ} (hw : 30000*r ≤ W)
    (hx : left W r x) (hd : d ≤ 128*r) :
    ramp W r (2*W-x-d) = ((x:ℝ)+5300*r-W+d)/(256*r) := by
  unfold left at hx
  let y := 2*W-x-d
  have h1 : min (y-(W+5105*r)) (65*r) = 65*r := by unfold y;omega
  have h2 : min (y-(W+5170*r)) (131*r) = y-(W+5170*r) := by unfold y;omega
  have h3 : min (y-(W+5301*r)) r = 0 := by unfold y;omega
  change ramp W r y = _
  unfold ramp rise
  rw [h1,h2,h3,Nat.cast_sub (by unfold y;omega : W+5170*r ≤ y)]
  unfold y
  rw [Nat.cast_sub (by omega : d ≤ 2*W-x),Nat.cast_sub (by omega : x ≤ 2*W)]
  push_cast
  ring

private lemma mixed (W r d : ℕ) (hw : 30000*r ≤ W) (hd : d ≤ 128*r) :
    (∑ x ∈ range (2*W+1), spike W r 5300 x * ramp W r (2*W-x-d)) =
    mass W r * d / (256*r) := by
  calc
    _ = ∑ x ∈ range (2*W+1), ((spike W r 5300 x * ((x:ℝ)+5300*r-W) +
        spike W r 5300 x * d)/(256*r)) := by
      apply sum_congr rfl
      intro x _
      by_cases h : left W r x
      · rw [rampEval hw h hd];ring
      · simp [left_zero h]
    _ = _ := by
      rw [← Finset.sum_div,sum_add_distrib,center W r hw,zero_add,← Finset.sum_mul]
      rfl

private lemma swap (W r d : ℕ) (hw : 30000*r ≤ W) :
    (∑ x ∈ range (2*W+1), ramp W r x * spike W r 5300 (2*W-x-d)) =
     ∑ x ∈ range (2*W+1), spike W r 5300 x * ramp W r (2*W-x-d) := by
  have h0 : spike W r 5300 0 = 0 := left_zero (by unfold left;omega)
  have h1 : ramp W r 0 = 0 := right_zero (by unfold right;omega)
  apply sum_bij_ne_zero (fun x _ _ => 2*W-x-d)
  · intro x hx _
    exact mem_range.mpr (by omega)
  · intro x hx hu y hy hv he
    by_cases h : 2*W-x-d = 0
    · simp [h,h0] at hu
    · omega
  · intro y hy hn
    have hz : 2*W-y-d ≠ 0 := fun h => hn (by rw [h,h1,mul_zero])
    refine ⟨2*W-y-d,mem_range.mpr (by omega),?_,by omega⟩
    rw [show 2*W-(2*W-y-d)-d=y by omega,mul_comm]
    exact hn
  · intro x hx hn
    have hz : 2*W-x-d ≠ 0 := fun h => hn (by rw [h,h0,mul_zero])
    rw [show 2*W-(2*W-x-d)-d=x by omega,mul_comm]

private lemma pktCov (W r d : ℕ) (a b : ℝ) (hw : 30000*r ≤ W)
    (hr : ∃ p : ℕ, r = 2^p) (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) :
    cov W (pkt W r a b) d =
      if d ≤ 128*r then (a*b*mass W r)*(d:ℝ)/(128*r) else 0 := by
  have hh := band hr 13 hd
  have hh' := band hr 7 hd
  norm_num at hh hh'
  split
  next h =>
    have hp (x : ℕ) : pkt W r a b x * pkt W r a b (2*W-x-d) =
        a*b*(spike W r 5300 x * ramp W r (2*W-x-d)+ramp W r x * spike W r 5300 (2*W-x-d)) := by
      have h1 : spike W r 5300 x * spike W r 5300 (2*W-x-d) = 0 := by
        by_cases hc : left W r x
        · exact mul_eq_zero_of_right _ (left_zero (by unfold left at hc ⊢; omega))
        · exact mul_eq_zero_of_left (left_zero hc) _
      have h2 : ramp W r x * ramp W r (2*W-x-d) = 0 := by
        by_cases hc : right W r x
        · exact mul_eq_zero_of_right _ (right_zero (by unfold right at hc ⊢; omega))
        · exact mul_eq_zero_of_left (right_zero hc) _
      unfold pkt
      linear_combination a^2*h1 + b^2*h2
    unfold cov
    simp_rw [hp]
    rw [← Finset.mul_sum,sum_add_distrib,swap W r d hw,mixed W r d hw h]
    ring
  next h =>
    unfold cov
    apply sum_eq_zero
    intro x _
    by_cases h1 : hit W r x
    · exact mul_eq_zero_of_right _ (outside _ _ (by unfold hit left right at h1 ⊢;omega))
    · exact mul_eq_zero_of_left (outside _ _ h1) _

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


private lemma rampLip (W r x h : ℕ) :
    |ramp W r x - ramp W r (x-h)| ≤ ((min h r : ℕ):ℝ)/r := by
  have hh (u l : ℕ) : 0 ≤ rise u l x-rise u l (x-h) ∧
      rise u l x-rise u l (x-h) ≤ (min h l:ℕ) := by
    unfold rise
    refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr (by omega)),?_⟩
    rw [sub_le_iff_le_add]
    exact_mod_cast (show min (x-u) l ≤ min h l+min (x-h-u) l by omega)
  obtain ⟨h1,h2⟩ := hh (W+5105*r) (65*r)
  obtain ⟨h3,h4⟩ := hh (W+5170*r) (131*r)
  obtain ⟨h5,h6⟩ := hh (W+5301*r) r
  have hi : ((min h (65*r):ℕ):ℝ) ≤ 65*(min h r:ℕ) := by
    exact_mod_cast (show min h (65*r) ≤ 65*min h r by omega)
  have hj : ((min h (131*r):ℕ):ℝ) ≤ 131*(min h r:ℕ) := by
    exact_mod_cast (show min h (131*r) ≤ 131*min h r by omega)
  unfold ramp
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ 256*r),
    ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 256),abs_le]
  constructor <;> linarith

private lemma pktLip (W r : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K) (x h : ℕ) :
    |pkt W r a b x - pkt W r a b (x-h)| ≤ 2*K*(min h r:ℕ)/r := by
  unfold pkt
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hp := (abs_nonneg a).trans ha
  exact (add_le_add (mul_le_mul ha (pulseLip W r 5300 x h) (abs_nonneg _) hp)
    (mul_le_mul hb (rampLip W r x h) (abs_nonneg _) hp)).trans_eq (by ring)

private lemma pktEnergy (W r N h : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K)
    (hr : 0 < r) (hw : 30000*r ≤ W) :
    (∑ x ∈ Icc 1 (2*N), (df (pkt W r a b) h x)^2) ≤
      100000*K^2 * (((min h r : ℕ) : ℝ)^2 / (r:ℝ)) := by
  let J := Ioc (W-5301*r) (W+5302*r) ∪ Ioc (W-5301*r+h) (W+5302*r+h)
  let I := Icc 1 (2*N) ∩ J
  have hc : (I.card:ℝ) ≤ 25000*(r:ℝ) := by
    have hJ : J.card ≤ 25000*r := by
      refine (card_union_le (Ioc (W-5301*r) (W+5302*r)) (Ioc (W-5301*r+h) (W+5302*r+h))).trans ?_
      rw [Nat.card_Ioc, Nat.card_Ioc]
      omega
    have hI : I.card ≤ 25000*r :=
      (card_le_card (inter_subset_right (s₁ := Icc 1 (2*N)) (s₂ := J))).trans hJ
    exact_mod_cast hI
  have hz (x : ℕ) (hx : x ∉ J) : df (pkt W r a b) h x = 0 := by
    simp only [J, mem_union, mem_Ioc] at hx
    have hu : ¬ hit W r x := by unfold hit left right; omega
    have hv : ¬ hit W r (x-h) := by unfold hit left right; omega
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
    _ ≤ 25000*(r:ℝ) * (2*K*(min h r:ℕ)/r)^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp; ring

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
    200000*(512*(Real.sqrt N * Real.log N))^2 *
      (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) ≤
    (10:ℝ)^17*h*N*(Real.log (2*(N:ℝ)/h))^2 := by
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
    ∀ i < m, 30000*rad m i ≤ W ∧ 4*(512*(Real.sqrt N * Real.log N)) ≤ rad m i ∧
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
    have he : 512*2^(8*m+i) ≤ N := by
      rw [hn,show (512:ℕ)=2^9 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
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
    (x : ℕ) : |deltaRamp (wave W m a b) x| ≤ 1 := by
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
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (hw : ∀ i < m, 30000*rad m i ≤ W) :
    (∑ x ∈ Icc 1 (2*N), (df (wave W m a b) h x)^2) ≤
      200000*K^2 * (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) := by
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
    _ ≤ 2 * ∑ i ∈ range m, 100000*K^2 * (((min h (rad m i) : ℕ) : ℝ)^2 / (rad m i:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro i hi
      exact pktEnergy _ _ _ _ _ _ _ ha (hb i (mem_range.mp hi)) (radPos _ _)
        (hw i (mem_range.mp hi))
    _ = _ := by rw [← mul_sum]; ring


private lemma covWave (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hw : ∀ i < m, 30000*rad m i ≤ W) (d : ℕ)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2^p) :
    cov W (wave W m a b) d =
      ∑ i ∈ range m, (if d ≤ 128*rad m i then
        (a*b i*mass W (rad m i))*(d:ℝ)/(128*(rad m i:ℝ)) else 0) := by
  let P (i : ℕ) := pkt W (rad m i) a (b i)
  have vanish (x i j : ℕ) (hj : j < m) (hbad : i ≠ j) :
      P i x * P j (2*W-x-d) = 0 := by
    by_cases hx : hit W (rad m i) x
    · by_cases hy : hit W (rad m j) (2*W-x-d)
      · have h₂ := hw j hj
        have hs : x + (2*W-x-d) + d = 2*W := by unfold hit left right at hy;omega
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
    exact vanish x i j (mem_range.mp hj) hji.symm
  simp only [diag]
  exact pktCov W (rad m i) d a (b i) (hw i (mem_range.mp hi)) ⟨_,rfl⟩ hd

private lemma tune (W N m : ℕ) (hN : 0 < N) (hl : 0 < Real.log N)
    (hw : ∀ i < m, 30000*rad m i ≤ W)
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

private def win (N : ℕ) (a : ℕ → ℝ) (h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j

private lemma cutWin (N : ℕ) (f : ℕ → ℝ) (hf : ∀ x > N, deltaRamp f x = 0) (h x : ℕ) :
    win N (deltaRamp f) h x = df f h x := by
  rw [win, ← dSum]
  apply sum_subset
  · intro y hy
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hy
    exact mem_Ioc.mpr ⟨lo,hi.trans (min_le_left _ _)⟩
  · intro y hy hn
    simp only [mem_Ioc,le_min_iff] at hy hn
    exact hf y (by omega)


private lemma ordinate (W N m : ℕ) (a : ℝ) (b v : ℕ → ℝ) (hm : 64 ≤ m)
    (hN : 0 < N) (hw : ∀ i < m, 30000*rad m i ≤ W)
    (he : ∀ i < m, a*b i*mass W (rad m i) = 64*(rad m i:ℝ)*N*(-v i))
    (h0 : wave W m a b 0 = 0) (t : ℕ) :
    (∑ x ∈ Ico 1 (2*W), df (wave W m a b) (2^t) x * df (wave W m a b) (2^t) (2*W-x)) /
      (((2^t:ℕ):ℝ)*N) = ∑ i ∈ range m, if t = 8*m+i then v i else 0 := by
  have hc := conv W (wave W m a b) h0 (2^t)
  rw [covWave _ _ _ _ hm hw _ (Or.inl rfl),
    covWave _ _ _ _ hm hw _ (Or.inr ⟨t,rfl⟩),
    covWave _ _ _ _ hm hw _ (Or.inr ⟨t+1,by rw [pow_succ,mul_comm]⟩)] at hc
  rw [hc,mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have hr := radPos m i
  rw [he i (mem_range.mp hi),radH m i hm,ite_eq_left (Nat.zero_le _), Nat.cast_zero,
    mul_zero,zero_div]
  rcases lt_trichotomy t (8*m+i) with h|h|h
  · have h1 : (2:ℕ)^t ≤ 2^(8*m+i) := Nat.pow_le_pow_right (by decide) h.le
    have h2 : 2*(2:ℕ)^t ≤ 2^(8*m+i) := by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    rw [ite_eq_left h1,ite_eq_left h2,ite_eq_right h.ne,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · have h2 : ¬ 2*(2:ℕ)^t ≤ 2^(8*m+i) := by
      rw [← h]; have : 0 < (2:ℕ)^t := by positivity
      omega
    rw [ite_eq_left (by rw [h] : (2:ℕ)^t ≤ 2^(8*m+i)),ite_eq_right h2,ite_eq_left h]
    field_simp
    ring
  · have h1 : (2:ℕ)^(8*m+i) < 2^t := pow_lt_pow_right₀ (by decide) h
    rw [ite_eq_right h1.not_ge,ite_eq_right (by omega : ¬ 2*(2:ℕ)^t ≤ 2^(8*m+i)),
      ite_eq_right h.ne']
    ring

end
end DyadicRamps

open DyadicRamps Finset in
theorem Conjectures.TriangleLogSaving.H8 : (
open scoped Classical in
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
let I := fun N : ℕ => (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N
let mid := fun (a : ℕ → ℝ) (N : ℕ) =>
  ∀ i ∈ Finset.Icc 1 N, i < N/4 ∨ 3*N/4 < i → a i = 0
∃ B : ℝ, 0 < B ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
let N : ℕ := 2^(12*m)
let L := Real.log N
∀ w : ℕ → ℝ, (∀ j < m, |w j| ≤ L^2) →
∃ a : ℕ → ℝ, Good a N B ∧ mid a N ∧
(∀ j < m, A a N (2^(8*m+j)) N = w j) ∧
(∑ i ∈ (I N).filter (fun i => i < 8*m ∨ 9*m ≤ i), |A a N (2^i) N|) ≤ B*L^2
) := by
  refine ⟨10^17,by norm_num,64,by norm_num,?_⟩
  intro m hm N L w hw
  let W : ℕ := 2^(12*m-1)
  have hn : N = 2^(12*m) := rfl
  have hN : 0 < N := by rw [hn]; positivity
  have hW : N = 2*W := by
    unfold W
    rw [hn,mul_comm (2:ℕ),← pow_succ,show 12*m-1+1=12*m by omega]
  obtain ⟨hl,hl',hsize⟩ := sizes m N W hm hn hW
  have hw1 := fun i hi => (hsize i hi).1
  have hw2 := fun i hi => (hsize i hi).2.1
  let A := Real.sqrt N * Real.log N
  have hA : 0 < A := by unfold A; positivity
  have hK : |A| ≤ 512*A := by rw [abs_of_pos hA]; linarith
  obtain ⟨b,hb,he⟩ := tune W N m hN hl hw1 (fun i => -w i)
    (fun i hi => by rw [abs_neg]; exact hw i hi)
  let f := wave W m A b
  have hout (x : ℕ) (hx : x ≤ N/4 ∨ 3*N/4 ≤ x) : f x = 0 := by
    apply sum_eq_zero
    intro i hi
    apply outside
    have := hw1 i (mem_range.mp hi)
    unfold hit left right
    omega
  have hzero (x : ℕ) (hx : x < N/4 ∨ 3*N/4 < x) : deltaRamp f x = 0 := by
    rw [deltaRamp,hout x (by omega),hout (x-1) (by omega),sub_zero]
  have hcut := cutWin N f (fun x hx => hzero x (by omega))
  have all (t : ℕ) :
      (∑ x ∈ Ico 1 N, win N (deltaRamp f) (2^t) x * win N (deltaRamp f) (2^t) (N-x)) /
       (((2^t:ℕ):ℝ)*N) = ∑ i ∈ range m, if t = 8*m+i then w i else 0 := by
    simp_rw [hcut]
    have heq := ordinate W N m A b w hm hN hw1 he (hout 0 (by omega)) t
    simpa only [← hW] using heq
  refine ⟨deltaRamp f,⟨?_,?_,?_⟩,fun x _ hx => hzero x hx,?_,?_⟩
  · intro h h1 hh
    change (∑ x ∈ Icc 1 (2*N), (win N (deltaRamp f) h x)^2) ≤ _
    simp_rw [hcut]
    exact (waveEnergy W m N h A (512*A) b hm hK hb hw1).trans
      (globalEnergy m N h hm hn h1 hh hl')
  · exact fun x _ => waveLip W m A (512*A) b hm hK hb hw2 x
  · have heq : Icc 1 N = Ioc 0 N := by
      ext x
      simp only [mem_Icc,mem_Ioc]
      omega
    rw [heq,partSum,hout N (by omega),hout 0 (by omega),sub_zero]
  · intro j hj
    apply (all (8*m+j)).trans
    rw [sum_eq_single_of_mem j (mem_range.mpr hj) (by
      intro i _ h
      exact ite_eq_right (by omega))]
    simp
  · apply le_trans (b := (0:ℝ)) _ (by positivity)
    apply le_of_eq
    apply sum_eq_zero
    intro t ht
    have ht' := (mem_filter.mp ht).2
    apply abs_eq_zero.mpr
    apply (all t).trans
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact ite_eq_right (by omega)
