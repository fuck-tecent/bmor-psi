import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Candidate

/-! Directional integer rounding of a page. For a lower bound on the
short sum we round its required threshold up, and conversely. -/
noncomputable section
namespace QuadAP.Candidate
open PrimePowerAP PrimePowerAP.Long QuadAP.Cubic Even4AP

private theorem page_start {q J : ℕ} (hm : Good q) (hl : Grid.J0 q ≤ J) :
    (rate q : ℕ) < J := by
  have hr := Grid.rate_le hm
  have hj : 3319848 ≤ Grid.J0 q := by
    unfold Grid.J0
    split_ifs <;> decide
  omega

private theorem center_lo {q J n d i : ℕ} (hm : Good q) (hl : Grid.J0 q ≤ J)
    (hn : 4*n ≤ (rate q : ℕ)/128) (hi : i < n) (hil : 0 ≤ (Regs.data q d).il) :
    (centerPoly q J n d false).eval i ≤ Taylor.scale (rate q) *
      (Regs.Cd q (J+4*i) (Strict.node (rate q) (J+4*i)) d).lo := by
  have hr := page_start hm hl
  have ht := (Taylor.bounds (Grid.exp_bounds (Grid.rate_dvd hm) (J-1)) hn hi
    (show 1 ≤ 2 by decide)).1
  rw [show J-1+4*i+1 = J+4*i by omega] at ht
  have hh : 0 ≤ 16*(J:ℤ)-1-16*(rate q:ℕ)+(i:ℤ)*64 := by omega
  have h := mul_le_mul_of_nonneg_left
    ((proj_lower _ _ _ hi).trans (mul_le_mul_of_nonneg_right ht hh)) hil
  rw [Regs.Cd_lo q _ _ d hil, Regs.Cd_zero q (J+4*i) J d]
  have he : (((16 * (J+4*i)-1:ℕ):ℤ) - ((16 * rate q : ℕ+) : ℕ)) =
      16*(J:ℤ)-1-16*(rate q:ℕ)+(i:ℤ)*64 := by
    rw [PNat.mul_coe]
    change _ - (((16:ℕ) * (rate q:ℕ) : ℕ) : ℤ) = _
    omega
  rw [he]
  simp only [centerPoly, Bool.false_eq_true, ↓reduceIte, eval_add, eval_scale, eval_const]
  linarith only [h]

private theorem center_hi {q J n d i : ℕ} (hm : Good q) (hl : Grid.J0 q ≤ J)
    (hn : 4*n ≤ (rate q : ℕ)/128) (hi : i < n) (hiu : 0 ≤ (Regs.data q d).iu) :
    Taylor.scale (rate q) * (Regs.Cd q (J+4*i) (Strict.node (rate q) (J+4*i)) d).hi ≤
      (centerPoly q J n d true).eval i := by
  have hr := page_start hm hl
  have ht := (Taylor.bounds (Grid.exp_bounds (Grid.rate_dvd hm) (J-1)) hn hi
    (show 1 ≤ 2 by decide)).2
  rw [show J-1+4*i+1 = J+4*i by omega] at ht
  have hh : 0 ≤ 16*(J:ℤ)-16*(rate q:ℕ)+(i:ℤ)*64 := by omega
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right ht hh).trans (proj_upper _ _ _ hi)) hiu
  rw [Regs.Cd_hi q _ _ d hiu, Regs.Cd_zero q (J+4*i) J d]
  have he : (((16 * (J+4*i)-1:ℕ):ℤ) + 1 - ((16 * rate q : ℕ+) : ℕ)) =
      16*(J:ℤ)-16*(rate q:ℕ)+(i:ℤ)*64 := by
    rw [PNat.mul_coe]
    change _ - (((16:ℕ) * (rate q:ℕ) : ℕ) : ℤ) = _
    omega
  rw [he]
  simp only [centerPoly, ↓reduceIte, eval_add, eval_scale, eval_const]
  linarith only [h]

private theorem down {s f v h r e l t a b c m w i j : ℤ}
    (hs : 0 < s) (hf : 0 < f) (hv : 0 < v) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ha : s * l ≤ a) (hb : b ≤ s * c) (hw : m ≤ w) (hij : j = i)
    (hp : 16*840*f*r*(a - s*v*4*m) - v*840*h*b + s*v*16*840*f*e*i ≤
      s*v*16*f*t) :
    16*840*f*r*(l-v*4*w) ≤ v*(16*f*t + 840*h*c - 16*840*f*e*j) := by
  subst j
  apply (mul_le_mul_iff_right₀ hs).mp
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 16*840*f*r by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ v*840*h by positivity)
  have h3 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 16*840*f*r*s*v*4 by positivity)
  linarith only [h1, h2, h3, hp]

private theorem up {s f v h r e l t a b c m w i j : ℤ}
    (hs : 0 < s) (hf : 0 < f) (hv : 0 < v) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ha : a ≤ s * l) (hb : s * c ≤ b) (hw : m ≤ w) (hij : j = i)
    (hp : s*v*16*f*t ≤ 16*840*f*r*(a + s*v*4*m) - v*840*h*b - s*v*16*840*f*e*i) :
    v*(16*f*t + 840*h*c + 16*840*f*e*j) ≤ 16*840*f*r*(l+v*4*w) := by
  subst j
  apply (mul_le_mul_iff_right₀ hs).mp
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 16*840*f*r by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ v*840*h by positivity)
  have h3 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 16*840*f*r*s*v*4 by positivity)
  linarith only [h1, h2, h3, hp]

set_option maxHeartbeats 1600000 in
theorem poly_ok {q J n d : ℕ} (hm : Good q) (hl : Grid.J0 q ≤ J)
    (hu : J + 4*(n-1) < Grid.J0 q + Grid.Count q)
    (hn : 4*n ≤ (rate q : ℕ)/128) (ho : Grid.stable q J n d = true)
    (hil : 0 ≤ (Regs.data q d).il) (hiu : 0 ≤ (Regs.data q d).iu)
    (u : Bool) {i : ℕ} (hi : i < n) :
    Gate q (J+4*i) u ((poly q J n d u).eval i) := by
  have hr := page_start hm hl
  have hb := Grid.bounds hm (show J+4*i-Grid.J0 q < Grid.Count q by omega)
  rw [show Grid.J0 q + (J+4*i-Grid.J0 q) = J+4*i by omega] at hb
  obtain ⟨_, _, hx, hlog⟩ := hb
  have hd := Grid.stable_ok hm ho hi
  have hc := Regs.Cd_eq hm hx hlog hd
  have hz := Regs.zd_eq hm hx hd
  have hs := Taylor.scale_pos (rate q).pos
  have hq : 0 < q := by have := (good_mod_bounds hm).1; omega
  have hvn := Nat.totient_pos.mpr hq
  have hv : 0 < (q.totient : ℤ) := by exact_mod_cast hvn
  have hf : 0 < ((Center.F * Rank.denominator q : ℕ) : ℤ) := by
    unfold Center.F Rank.denominator
    positivity
  have hx0 : 0 < Taylor.scale (rate q) * ↑q.totient * 16 *
      ((Center.F * Rank.denominator q : ℕ) : ℤ) := by positivity
  have hj : ((J+4*i:ℕ):ℤ) = (J:ℤ) + (i:ℤ)*4 := by omega
  have hroot := Grid.root_le hm J
  have he := Grid.exp_bounds (Grid.rate_dvd hm) (J-1)
  dsimp only [Gate]
  rw [← hc, ← hz]
  cases u with
  | false =>
    have ha := (Taylor.bounds he hn hi (show 2 ≤ 2 by decide)).2
    rw [show J-1+4*i+2 = J+4*i+1 by omega] at ha
    have hw := hroot.trans (Nat.sqrt_le_sqrt (Strict.node_mono (rate q)
      (show J-1 ≤ J+4*i by omega)))
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine down hs hf hv (by positivity) (by positivity) ha (center_lo hm hl hn hi hil)
      (Int.ofNat_le.mpr hw) hj ?_
    unfold poly polyAt
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    convert round_upper _ i hx0 using 1
    simp only [eval_add, eval_sub, eval_scale, eval_const, eval_linear]
  | true =>
    have ha := (Taylor.bounds he hn hi (show 0 ≤ 2 by decide)).1
    rw [show J-1+4*i+0 = J+4*i-1 by omega] at ha
    have hw := hroot.trans (Nat.sqrt_le_sqrt (Strict.node_mono (rate q)
      (show J-1 ≤ J+4*i-1 by omega)))
    simp only [↓reduceIte]
    refine up hs hf hv (by positivity) (by positivity) ha (center_hi hm hl hn hi hiu)
      (Int.ofNat_le.mpr hw) hj ?_
    unfold poly polyAt
    simp only [↓reduceIte, Bool.not_true]
    convert round_lower _ i hx0 using 1
    simp only [eval_add, eval_sub, eval_scale, eval_const, eval_linear]

end QuadAP.Candidate
