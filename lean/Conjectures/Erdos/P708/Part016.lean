import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P708.Part013
import Conjectures.Erdos.P708.Part015

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- ClockGrid.lean
section
namespace Erdos708.Slim
structure GridBounds (g f : ℝ → ℝ) : Prop where
  minus : ∀ n : ℕ, n ≤ 3600 →
    (D0 n : ℝ) ≤ S * g ((n : ℝ)/400) ∧ S * g ((n : ℝ)/400) ≤ D1 n
  plus : ∀ n : ℕ, 380 ≤ n → n ≤ 3600 →
    (A0 n : ℝ) ≤ S * f ((n : ℝ)/400) ∧ S * f ((n : ℝ)/400) ≤ A1 n
end Erdos708.Slim
end

-- SlimProfile.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def G : Nat := 400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R : Nat := 1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Nat := 85*S/1000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hd (n : Nat) := if n ≤ R then c else c*R^8/n^8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hu (n : Nat) := if n ≤ R then c else up (c*R^8) (n^8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ini (n : Nat) : Bool :=
  decide (D0 n = kl ∧ D1 n = kh) &&
    if n < 380 then decide (A0 n = 0 ∧ A1 n = 0)
    else decide (A0 n = 2*G*S/n-kh ∧ A1 n = up (2*G*S) n - kl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def trapezoid (l u a b : Nat → Nat) (n : Nat) : Bool :=
  let q := n-G
  let lo := (n*l n - up (b q + b (q+1)) 2)/(n+1)
  let pos := n*u n + up S (3*G^2)
  let neg := (a q + a (q+1))/2
  decide (l (n+1) = lo ∧ neg ≤ pos ∧ u (n+1) = up (pos-neg) (n+1) ∧ l (n+1) ≤ u (n+1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def recStep (n : Nat) : Bool :=
  trapezoid D0 D1 A0 A1 n && trapezoid A0 A1 D0 D1 n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ladder : Bool := span 0 801 ini && span 800 3600 recStep
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grad (plus : Bool) (n : Nat) (d : Nat → Nat → Nat) (minusF plusF : Nat → Nat) :=
  if !plus && n < 800 then 0 else
  if plus && n ≤ 1200 then d (2*S*G*G) (n*n) else
  if plus then d (G*(plusF n + minusF (n-G))) n
  else d (G*(minusF n + plusF (n-G))) n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cell (plus : Bool) (n : Nat) : Bool :=
  let m := n - 406
  let f := grad plus (n+1) Nat.div D0 A0
  let loss := if plus && m < 800 && 800 ≤ n+1-G then S else grad (!plus) m up D1 A1
  let right := up (52*loss) 100 + up (1004*hu m) 1000
  if n < R then decide (8*f > right + 3*hu n)
  else decide (8*f + 5*hd (n+1) > right)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def differential : Bool :=
  span 800 3600 (cell false) && span 380 3600 (cell true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def decay : Bool :=
  span 2760 3200 (fun n => decide ((D1 n+A1 n)*(n+1)^8 < 100*S*G^8)) &&
  decide (8^8 < 8*7^8 ∧ 85*32^8 > 900*1000*10^8 ∧
      9000^8 < 3*7985^8 ∧ 9000^8 < 8*6985^8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ladder_pass : ladder = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem differential_pass : differential = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem decay_pass : decay = true := by decide +kernel
end Erdos708.Slim
end

-- ClockCorrection.lean
section
namespace Erdos708.ProductClock
open Set
noncomputable section
def correction (t : ℝ) : ℝ := 85/1000 * ((16/5) / max (16/5) t)^8
def decay (t : ℝ) : ℝ := if t < 16/5 then 0 else 8*correction t/t
theorem correction_pos (t : ℝ) : 0 < correction t := by
  have hm : 0 < max (16/5 : ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold correction
  positivity
theorem correction_at {t : ℝ} (ht : t ≤ 16/5) : correction t = 85/1000 := by
  rw [correction, max_eq_left ht]
  norm_num
theorem correction_above {t : ℝ} (ht : 16/5 ≤ t) :
    correction t = 85/1000 * ((16/5)/t)^8 := by
  rw [correction, max_eq_right ht]
theorem correction_mono {u v : ℝ} (huv : u ≤ v) :
    correction v ≤ correction u := by
  have hu : 0 < max (16/5 : ℝ) u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hm := max_le_max (le_refl (16/5:ℝ)) huv
  unfold correction
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (by norm_num) (hu.trans_le hm).le)
       (div_le_div_of_nonneg_left (by norm_num) hu hm) 8) (by norm_num)
theorem correction_bound (t : ℝ) : correction t ≤ 85/1000 := by
  rcases le_total t (16/5) with h|h
  · exact (correction_at h).le
  · exact (correction_mono h).trans (correction_at le_rfl).le
theorem correction_moment (t : ℝ) : t * correction t ≤ 28/100 := by
  rcases le_total t (16/5) with ht|ht
  · rw [correction_at ht]; linarith
  have hp : 0 < t := by linarith
  have hq : 16/5/t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hq' : 0 ≤ 16/5/t := by positivity
  rw [correction_above ht, pow_succ]
  have he : t * (85/1000 * ((16/5/t)^7 * (16/5/t))) = (16/5)*(85/1000)*(16/5/t)^7 := by
    field_simp
  rw [he]
  linarith only [pow_le_one₀ hq' hq (n := 7)]
theorem decay_nonneg (t : ℝ) : 0 ≤ decay t := by
  unfold decay
  split
  · exact le_rfl
  · have ht : 0 < t := by linarith
    have hh := correction_pos t
    positivity
theorem decay_eq {t : ℝ} (ht : 16/5 ≤ t) : t * decay t = 8 * correction t := by
  have h0 : 0 < t := by linarith
  rw [decay, ite_eq_right (not_lt_of_ge ht)]
  field_simp
theorem eighth_secant {t u : ℝ} (ht : 16/5 ≤ t) (hu : t < u) :
    8 * correction t * (u-t) ≤ (correction t - correction u) * (t+8*(u-t)) := by
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := ht0.trans hu
  have hx : 0 ≤ (u-t)/t := div_nonneg (sub_nonneg.mpr hu.le) ht0.le
  have hber : 1+8*((u-t)/t) ≤ (1+(u-t)/t)^8 := by
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ (u-t)/t by linarith) 8
    norm_num at hb
    exact hb
  have he : (1+(u-t)/t)^8 * correction u = correction t := by
    rw [correction_above ht,correction_above (ht.trans hu.le),
      show 1+(u-t)/t=u/t by field_simp; ring]
    field_simp
  have hh := mul_le_mul_of_nonneg_right hber (correction_pos u).le
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_left hh ht0.le
  rw [show t*((1+8*((u-t)/t))*correction u) = (t+8*(u-t))*correction u by
    field_simp] at hm
  linarith only [hm]
theorem correction_falls (t : ℝ) : falls correction t (decay t) := by
  intro ε hε
  by_cases ht : t < 16/5
  · refine ⟨16/5 - t, by linarith, ?_⟩
    intro u hu
    have h1 := hu.1
    have h2 : u ≤ 16/5 := by linarith [hu.2]
    rw [correction_at h2, correction_at ht.le,decay,ite_eq_left ht]
    nlinarith
  have ht' := le_of_not_gt ht
  have ht0 : 0 < t := by linarith
  have hk : 0 < decay t := pos_of_mul_pos_right
    ((decay_eq ht').symm ▸ (show 0 < 8*correction t by
      have := correction_pos t
      positivity)) ht0.le
  refine ⟨ε*t/(8*decay t), by positivity, ?_⟩
  intro u hu
  have hd := sub_pos.mpr hu.1
  have hsmall : (u-t)*(8*decay t) < ε*t :=
    (lt_div_iff₀ (by positivity)).mp (by linarith only [hu.2])
  have h1 : (decay t-ε)*(t+8*(u-t)) ≤ 8*correction t := by
    linarith only [hsmall,decay_eq ht',mul_pos hd hε]
  apply le_of_mul_le_mul_right _ (show 0 < t+8*(u-t) by linarith)
  linarith only [mul_le_mul_of_nonneg_right h1 hd.le,eighth_secant ht' hu.1]
end
end Erdos708.ProductClock
end

-- ClockSampling.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
def grid (n : ℕ) : ℝ := (n : ℝ) / 400
theorem Spos : 0 < (S:ℝ) := by norm_num [S]
theorem span_elim {a b n : ℕ} {p : ℕ → Bool}
    (h : span a b p = true) (hl : a ≤ n) (hu : n < b) : p n = true := by
  have elim (m i : ℕ) (hi : i < m)
      (hm : ball (fun j ↦ p (a+j)) m = true) : p (a+i) = true := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [ball,Bool.and_eq_true] at hm
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
      · exact hm.1
      · exact ih hlt hm.2
  simpa [Nat.add_sub_of_le hl] using elim (b-a) (n-a) (by omega) h
theorem round_down (a b : ℕ) (hb : 0 < b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b
theorem round_up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (up a b:ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  unfold up
  have ht : a ≤ (a+b-1)/b*b := by
    have hlt := Nat.mod_lt (a+b-1) hb
    have hdiv := Nat.mod_add_div (a+b-1) b
    rw [Nat.mul_comm b] at hdiv
    omega
  exact_mod_cast ht
theorem locate {t : ℝ} {k : ℕ} (ht : grid k ≤ t) (ht' : t < 9) :
    ∃ n : ℕ, k ≤ n ∧ n < 3600 ∧ grid n ≤ t ∧ t < grid (n+1) := by
  unfold grid at *
  let n := ⌊400*t⌋₊
  have hz : 0 ≤ (k:ℝ) := by positivity
  have hp : 0 ≤ 400*t := by linarith
  have hk : k ≤ n := (Nat.le_floor (by linarith))
  have hn : (n:ℝ) ≤ 400*t := Nat.floor_le hp
  have hu : 400*t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h1 : (n:ℝ) < 3600 := by linarith
  refine ⟨n,hk,by exact_mod_cast h1,by linarith,?_⟩
  push_cast
  linarith
theorem h_grid (n : ℕ) :
    (hd n:ℝ) ≤ S*correction (grid n) ∧ S*correction (grid n) ≤ hu n := by
  have hc : (c:ℝ) = (S:ℝ)*(85/1000) := by norm_num [S,c]
  unfold hd hu
  split
  · rename_i hn
    have hk : grid n ≤ 16/5 := by
      have h1 : (n:ℝ) ≤ 1280 := by exact_mod_cast (show n ≤ 1280 from hn)
      unfold grid
      linarith
    rw [correction_at hk, hc]
    exact ⟨le_rfl,le_rfl⟩
  · rename_i hn
    have hn' : 1280 < n := Nat.lt_of_not_ge hn
    have h1 : 1280 < (n:ℝ) := by exact_mod_cast hn'
    have hk : 16/5 ≤ grid n := by unfold grid; linarith
    have h0 : 0 < n^8 := pow_pos (by omega) _
    have he : S*correction (grid n) =
        ((↑(c*R^8:ℕ)):ℝ)/((↑(n^8:ℕ)):ℝ) := by
      rw [correction_above hk]
      push_cast
      rw [hc]
      have hR : (R:ℝ) = 1280 := by norm_num [R]
      rw [hR]
      unfold grid
      ring
    rw [he]
    exact ⟨round_down _ _ h0,round_up _ _ h0⟩
end
end Erdos708.ProductClock
end

-- ClockDelay.lean
section
namespace Erdos708.ProductClock
noncomputable section
def leftEnd (i : Bool) : ℝ := if i then 19/20 else 2
def start (i : Bool) : ℕ := if i then 380 else 800
def level (g f : ℝ → ℝ) (i : Bool) := if i then f else g
def slope (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if !i ∧ t < 2 then 0 else (level g f i t + level g f (!i) (t-1))/t
structure Delay (g f : ℝ → ℝ) : Prop where
  lower_pos : ∀ t, 0 < g t
  upper_pos : ∀ t, 19/20 ≤ t → 0 < f t
  lower_mono : ∀ u v, u ≤ v → g v ≤ g u
  upper_mono : ∀ u v, 19/20 ≤ u → u ≤ v → f v ≤ f u
  cap : ∀ t, t ≤ 2 → g t = g 2
  first : ∀ t, 19/20 ≤ t → t ≤ 3 → f t + g (t-1) = 2/t
  slope_two : g 2 + f 1 = 2
  right : ∀ i t, leftEnd i ≤ t → falls (level g f i) t (slope g f i t)
  support : ∀ i u v, leftEnd i ≤ u → u ≤ v →
      level g f i u ≤ level g f i v + (v-u)*slope g f i u
  tail : ∀ t : ℝ, 2 ≤ t → t*(g t + f t) ≤ g (t-1) + f (t-1)
theorem start_eq (i : Bool) : grid (start i) = leftEnd i := by
  cases i <;> norm_num [grid,start,leftEnd]
theorem left_pos (i : Bool) : 0 < leftEnd i := by cases i <;> norm_num [leftEnd]
theorem slope_eq {g f : ℝ → ℝ} {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) :
    slope g f i t = (level g f i t + level g f (!i) (t-1))/t := by
  cases i
  · change 2 ≤ t at ht
    simp [slope, not_lt_of_ge ht]
  · simp [slope]
namespace Delay
variable {g f : ℝ → ℝ} {i : Bool} {t u v : ℝ}
theorem pos (P : Delay g f) (ht : leftEnd i ≤ t) : 0 < level g f i t := by
  cases i
  · exact P.lower_pos _
  · exact P.upper_pos _ ht
theorem mono (P : Delay g f) (ht : leftEnd i ≤ t) (hu : t ≤ u) :
    level g f i u ≤ level g f i t := by
  cases i
  · exact P.lower_mono _ _ hu
  · exact P.upper_mono _ _ ht hu
theorem opp_pos (P : Delay g f) (ht : leftEnd i - 1 - 15/1000 ≤ t) :
    0 < level g f (!i) t := by
  cases i
  · change 2-1-15/1000 ≤ t at ht
    exact P.upper_pos _ (by linarith)
  · exact P.lower_pos _
theorem slope_pos (P : Delay g f) (ht : leftEnd i ≤ t) : 0 < slope g f i t := by
  rw [slope_eq ht]
  exact div_pos (add_pos (P.pos ht) (P.opp_pos (i := i) (by linarith))) ((left_pos i).trans_le ht)
theorem slope_mono (P : Delay g f) (ht : leftEnd i ≤ t) (hu : t ≤ u) :
    slope g f i u ≤ slope g f i t := by
  rw [slope_eq ht, slope_eq (ht.trans hu)]
  have h1 := P.mono ht hu
  have h2 : level g f (!i) (u-1) ≤ level g f (!i) (t-1) := by
    cases i
    · change 2 ≤ t at ht
      exact P.upper_mono _ _ (by linarith) (by linarith)
    · exact P.lower_mono _ _ (by linarith)
  have hpos := add_pos (P.pos ht) (P.opp_pos (i := i) (t := t-1) (by linarith))
  exact (div_le_div_of_nonneg_right (add_le_add h1 h2)
    ((left_pos i).trans_le (ht.trans hu)).le).trans
    (div_le_div_of_nonneg_left hpos.le ((left_pos i).trans_le ht) hu)
theorem slope_top (P : Delay g f) : slope g f false 2 = 1 := by
  norm_num [slope,level,P.slope_two]
theorem child (P : Delay g f) {M d : ℝ}
    (ht : leftEnd i ≤ t) (hM : 0 ≤ M)
    (hdom : ∀ s, t-1-15/1000 ≤ s → s ≤ t-1 → leftEnd (!i) ≤ s →
        slope g f (!i) s ≤ M)
    (hd : 0 ≤ d) (hd' : d ≤ 15/1000) (hu : t-1-d ≤ u) :
    level g f (!i) u ≤ level g f (!i) (t-1) + d*M := by
  rcases le_total (t-1) u with hgt | hlt
  · have hmono : level g f (!i) u ≤ level g f (!i) (t-1) := by
      cases i
      · change 2 ≤ t at ht
        exact P.upper_mono _ _ (by linarith) hgt
      · exact P.lower_mono _ _ hgt
    exact hmono.trans (le_add_of_nonneg_right (mul_nonneg hd hM))
  have clamped (s : ℝ) (hs : leftEnd (!i) ≤ s) (hu' : u ≤ s) (hs' : s ≤ t-1) :
      level g f (!i) s ≤ level g f (!i) (t-1) + d*M := by
    have hs0 := P.slope_pos hs
    have hs1 := hdom s (by linarith) hs' hs
    exact (P.support _ _ _ hs hs').trans
      (add_le_add_right (mul_le_mul (by linarith) hs1 hs0.le hd) _)
  rcases le_or_gt (leftEnd (!i)) u with ha | ha
  · exact clamped u ha le_rfl hlt
  have hi : i = true := by
    cases i
    · change 19/20 > u at ha
      change 2 ≤ t at ht
      exfalso; linarith
    · rfl
  subst i
  change u < 2 at ha
  change g u ≤ g (t-1) + d*M
  rw [P.cap _ ha.le]
  rcases le_total 2 (t-1) with he | he
  · exact clamped 2 le_rfl ha.le he
  · rw [P.cap _ he]
    exact le_add_of_nonneg_right (mul_nonneg hd hM)
end Delay
end
end Erdos708.ProductClock
end

-- MomentBasic.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
def phase (w z : ℝ) := z*(w+6*z)
def bound (g f : ℝ → ℝ) (i : Bool) (K w z : ℝ) : ℝ :=
  z * level g f i (phase w z) +
    z^3 * (correction (phase w z) - K * slope g f (!i) (phase w z - 1))
def slot (g f : ℝ → ℝ) (i : Bool) (K w z : ℝ) : ℝ :=
  if !i ∧ phase w z < 2 then z*g 2 else bound g f i K w z
def line (K q b z : ℝ) := K + q*(1/z-1/b)
def transfer (g f : ℝ → ℝ) (Kold Knew a b p x : ℝ) : Prop :=
  ∀ (i : Bool) (w : ℝ), leftEnd i ≤ phase w a →
    bound g f i Kold w b + slot g f (!i) Kold (w-x) b / p ≤ bound g f i Knew w a
end
end Erdos708.ProductClock.Moment
end

-- MomentData.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
def curvature (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if !i ∧ t < 2 then 0 else
    (2*slope g f i t + slope g f (!i) (t-1))/t
def Controls (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
   (∀ u : ℝ, t-1-25/1000 ≤ u → u ≤ t-1+25/1000 →
      curvature g f (!i) u ≤ M) ∧
   (L = 0 ∨ (t ≤ 9 ∧ 2 ≤ t-1-25/1000 ∧
    ∀ u : ℝ, t-1-25/1000 ≤ u → u ≤ t-1+25/1000 →
      L ≤ slope g f i (u-1))) ∧
   8/100*slope g f (!i) (t-1) + 128/10000*M +
      1004/1000*correction (t-1-25/1000) + 11/100000*L +
      9/100*max ((t+16/100)*curvature g f (!i) (t-1) -
        3*slope g f (!i) (t-1) - L) 0 <
      6*slope g f i t - 3*correction t + t*decay t
end
end Erdos708.ProductClock.Moment
end

-- MomentJet.lean
section
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
variable {g f : ℝ → ℝ} {t : ℝ} {i : Bool}
theorem level_jet (P : Delay g f) (ht : i = true → 19/20 ≤ t) :
    Jet (level g f i) t (-slope g f i t) := by
  by_cases ha : leftEnd i ≤ t
  · intro ε hε
    obtain ⟨δ,hδ,hg⟩ := P.right i t ha ε hε
    refine ⟨δ,hδ,fun y hy ↦ ?_⟩
    have hd := sub_pos.mpr hy.1
    have h1 := P.support i _ _ ha hy.1.le
    have h2 := hg y hy
    unfold rate
    apply abs_le.mpr
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hd]
      linarith only [h1,mul_pos hε hd]
    · rw [sub_le_iff_le_add,div_le_iff₀ hd]
      linarith only [h2]
  cases i
  · change ¬ 2 ≤ t at ha
    have h0 := lt_of_not_ge ha
    have hz : slope g f false t = 0 := by simp [slope,h0]
    rw [hz,neg_zero]
    exact (Jet.constant t (g 2)).local_eq h0 (fun _ hy ↦ P.cap _ hy.2.le)
  · exact (ha (ht rfl)).elim
theorem slope_jet (P : Delay g f) (ht : i = true → 19/20 ≤ t) :
    Jet (slope g f i) t (-curvature g f i t) := by
  by_cases ha : leftEnd i ≤ t
  · have ht0 := (left_pos i).trans_le ha
    have hh : (!i) = true → 19/20 ≤ t-1 := by
      cases i
      · change 2 ≤ t at ha
        intro _; linarith
      · simp
    have hj := level_jet (i := !i) P hh
    have hs : Jet (fun y ↦ y-1) t (1-0) :=
      (Jet.identity t).sub (Jet.constant _ 1)
    have hq := Jet.comp (G := fun y ↦ y-1) (x := t) hj hs (fun y hy ↦ by linarith)
    have hp := ((level_jet (i := i) P ht).add hq).mul (Jet.reciprocal ht0)
    have he : curvature g f i t = (2*slope g f i t + slope g f (!i) (t-1))/t := by
      cases i
      · change 2 ≤ t at ha
        simp [curvature,not_lt_of_ge ha]
      · simp [curvature]
    have hv : Jet (fun y ↦ (level g f i y + level g f (!i) (y-1))*(1/y)) t
        (-curvature g f i t) := by
      convert hp using 1
      rw [he,slope_eq ha]
      ring
    refine hv.congr (fun y hy ↦ ?_)
    rw [slope_eq (ha.trans hy)]
    ring
  cases i
  · change ¬ 2 ≤ t at ha
    have h0 := lt_of_not_ge ha
    have hz : curvature g f false t = 0 := by simp [curvature,h0]
    rw [hz,neg_zero]
    exact (Jet.constant t 0).local_eq h0 (fun _ hy ↦ by simp [slope,hy.2])
  · exact (ha (ht rfl)).elim
theorem correction_jet (t : ℝ) : Jet correction t (-decay t) := by
  by_cases ht : t < 16/5
  · rw [decay,ite_eq_left ht,neg_zero]
    exact (Jet.constant t (85/1000)).local_eq ht (fun _ hy ↦ correction_at hy.2.le)
  have h1 := le_of_not_gt ht
  have ht0 : 0 < t := by linarith
  have d1 := (Jet.constant t (16/5)).mul (Jet.reciprocal ht0)
  have d2 := d1.mul d1
  have d4 := d2.mul d2
  have d8 := d4.mul d4
  have d := (Jet.constant t (85/1000)).mul d8
  have h2 : -decay t = -(8 * (85/1000 * ((16/5)/t)^8) / t) := by
    rw [decay,ite_eq_right ht,correction_above h1]
  rw [h2]
  convert d.congr (G := correction) (fun y hy ↦ ?_) using 1
  · ring
  · rw [correction_above (h1.trans hy)]
    ring
end
end Erdos708.ProductClock.Moment
end

-- MomentLipschitz.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {s t : ℝ}
theorem abs_slope (P : Delay g f) (hs : i = true → 19/20 ≤ s) :
    0 ≤ slope g f i s ∧ slope g f i s ≤ 3 := by
  by_cases ha : leftEnd i ≤ s
  · refine ⟨(P.slope_pos ha).le, (P.slope_mono le_rfl ha).trans ?_⟩
    cases i
    · exact P.slope_top.le.trans (by norm_num)
    · rw [slope_eq (i := true) le_rfl]
      have he := P.first (19/20) le_rfl (by norm_num)
      change (f (19/20)+g (19/20-1))/(19/20) ≤ 3
      rw [he]
      norm_num
  cases i
  · change ¬ 2 ≤ s at ha
    norm_num [slope,lt_of_not_ge ha]
  · exact (ha (hs rfl)).elim
theorem level_lip (P : Delay g f) (hs : i = true → 19/20 ≤ s) (ht : s ≤ t) :
    level g f i s - level g f i t ≤ 3*(t-s) := by
  by_cases ha : leftEnd i ≤ s
  · have h1 := P.support i _ _ ha ht
    linarith only [h1,mul_le_mul_of_nonneg_left (abs_slope P hs).2 (sub_nonneg.mpr ht)]
  cases i
  · change ¬ 2 ≤ s at ha
    change g s - g t ≤ 3*(t-s)
    rw [P.cap s (le_of_not_ge ha)]
    rcases le_total t 2 with h|h
    · rw [P.cap t h]; linarith
    · have he := P.support false 2 t le_rfl h
      rw [P.slope_top] at he
      change g 2 ≤ g t + (t-2)*1 at he
      linarith
  · exact (ha (hs rfl)).elim
theorem slope_lip (P : Delay g f) (hs : i = true → 19/20 ≤ s) (ht : s ≤ t) :
    slope g f i s - slope g f i t ≤ 10*(t-s) := by
  by_cases ha : leftEnd i ≤ s
  · have hb : (!i) = true → 19/20 ≤ s-1 := by
      cases i
      · change 2 ≤ s at ha
        intro _; linarith
      · simp
    have h1 := level_lip P hs ht
    have h2 := level_lip P hb (show s-1 ≤ t-1 by linarith)
    have h3 := mul_le_mul_of_nonneg_left (abs_slope P (fun h ↦ (hs h).trans ht)).2
      (sub_nonneg.mpr ht)
    have h4 (u : ℝ) (hu : leftEnd i ≤ u) :
        u * slope g f i u = level g f i u + level g f (!i) (u-1) := by
      rw [slope_eq hu,mul_div_cancel₀ _ ((left_pos i).trans_le hu).ne']
    have h5 : 19/20 ≤ s := by cases i <;> norm_num [leftEnd] at ha <;> linarith
    apply le_of_mul_le_mul_left _ ((left_pos i).trans_le ha)
    linarith only [h1,h2,h3,h4 s ha,h4 t (ha.trans ht),ht,
      mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr ht)]
  cases i
  · change ¬ 2 ≤ s at ha
    have he : slope g f false s = 0 := by simp [slope,lt_of_not_ge ha]
    have hp := (abs_slope (i := false) (s := t) P (by simp)).1
    linarith
  · exact (ha (hs rfl)).elim
end
end Erdos708.ProductClock.Moment
end

-- MomentLeft.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {s z y w K q b : ℝ}
theorem phase_strict (hz : 0 < z) (ht : 0 < phase w z) (hy : z < y) :
    phase w z < phase w y := by
  unfold phase at *
  have h1 := pos_of_mul_pos_right ht hz.le
  linarith only [mul_pos (sub_pos.mpr hy)
    (show 0 < w+6*z+6*y by linarith)]
theorem phase_mono (hz : 0 < z) (ht : 0 < phase w z) (hy : z ≤ y) :
    phase w z ≤ phase w y := by
  rcases hy.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (phase_strict hz ht h).le
theorem opp_domain (ht : leftEnd i ≤ s) : (!i) = true → 19/20 ≤ s-1 := by
  cases i
  · change 2 ≤ s at ht
    intro _; linarith
  · simp
theorem line_left (hy : 0 < y) (hz : y ≤ z) (hk : 0 ≤ line K q b z) :
    y^3 * line K q b y - z^3 * line K q b z ≤ (z-y)*|q| * z := by
  have hz0 := hy.trans_le hz
  have h1 : y^3 * line K q b y =
      y^3 * line K q b z + (z-y)*q*(y^2/z) := by
    unfold line
    have h2 : y^3 * q * (1/y - 1/z) = (z-y)*q*(y^2/z) := by field_simp
    linarith only [h2]
  have h3 : y^2/z ≤ z := by
    apply (div_le_iff₀ hz0).mpr
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hz 3) hk
  have h5 := mul_le_mul (le_abs_self q) h3 (by positivity) (abs_nonneg _)
  linarith only [h1,h4,mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hz)]
theorem left_bound (P : Delay g f) (hy : 0 < y) (hz : y ≤ z)
    (ht : leftEnd i ≤ phase w y) (hk : 0 ≤ line K q b z) :
    bound g f i (line K q b z) w z - bound g f i (line K q b y) w y ≤
      (z-y)*(level g f i (phase w z) + 3*z^2 * correction (phase w z)
           + 3*|q| * z + z^3 * line K q b z * 10*(w+12*z)) := by
  have hz0 := hy.trans_le hz
  have ht1 := phase_mono hy ((left_pos i).trans_le ht) hz
  have hg := P.mono ht ht1
  have hh := correction_mono ht1
  have hh0 := correction_pos (phase w z)
  have hbasic :
      z * level g f i (phase w z) + z^3*correction (phase w z) ≤
      y * level g f i (phase w y) + y^3*correction (phase w y) +
      (z-y)*(level g f i (phase w z)+3*z^2*correction (phase w z)) := by
    have hp : 0 ≤ (z-y)^2*(2*z+y)*correction (phase w z) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hg hy.le, hp,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ y^3 by positivity)]
  have hs := opp_domain ht
  obtain ⟨hl,hu⟩ := abs_slope P hs
  have hp := sub_nonneg.mpr hz
  have h1 := mul_le_mul (line_left hy hz hk) hu hl (by positivity)
  have h2 := slope_lip P hs (show phase w y-1 ≤ phase w z-1 by linarith)
  have h3 : phase w z - phase w y ≤ (z-y)*(w+12*z) := by
    unfold phase
    linarith only [sq_nonneg (z-y)]
  have h4 : slope g f (!i) (phase w y-1) - slope g f (!i) (phase w z-1) ≤
      10*((z-y)*(w+12*z)) := by linarith only [h2,h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ z^3*line K q b z by positivity)
  unfold bound
  linarith only [hbasic,h1,h5]
end
end Erdos708.ProductClock.Moment
end

-- MomentDerivative.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
def gain (g f : ℝ → ℝ) (i : Bool) (K q w z : ℝ) :=
  let t := phase w z
  let r := t-1
  let v := t+6*z^2
  level g f (!i) r + z^2*(6*slope g f i t - 3*correction t + v*decay t +
      K*(3*slope g f (!i) r - v*curvature g f (!i) r)) -
    z*q*slope g f (!i) r
theorem phase_jet (w z : ℝ) : Jet (phase w) z (w+12*z) := by
  let r := Jet.identity z
  have a := r.mul ((Jet.constant z w).add ((Jet.constant z 6).mul r))
  convert a using 1
  · rfl
  · ring
theorem line_jet {z : ℝ} (K q b : ℝ) (hz : 0 < z) :
    Jet (line K q b) z (-q/z^2) := by
  have a := (Jet.constant z K).add ((Jet.constant z q).mul
    ((Jet.reciprocal hz).sub (Jet.constant z (1/b))))
  convert a using 1
  · rfl
  · ring
theorem bound_jet {g f : ℝ → ℝ} (P : Delay g f) {i : Bool}
    {w z : ℝ} (K q b : ℝ) (hz : 0 < z) (ht : leftEnd i ≤ phase w z) :
    Jet (fun y ↦ bound g f i (line K q b y) w y) z
      (-gain g f i (line K q b z) q w z) := by
  have hv := (left_pos i).trans_le ht
  have hphase := phase_jet w z
  have hinc := fun y hy ↦ phase_strict hz hv (y := y) hy
  have hs := hphase.sub (Jet.constant z 1)
  have h1 := (level_jet P (i := i) (t := phase w z)
    (by intro hi; subst i; exact ht)).comp hphase hinc
  have h2 := (correction_jet (phase w z)).comp hphase hinc
  have h3 := Jet.comp (G := fun y ↦ phase w y - 1) (x := z) (slope_jet P (opp_domain ht)) hs
    (fun y hy ↦ sub_lt_sub_right (hinc y hy) 1)
  have h4 := h2.sub ((line_jet K q b hz).mul h3)
  have r := Jet.identity z
  have r3 : Jet (fun y : ℝ ↦ y^3) z (3*z^2) := by
    convert (r.mul r).mul r using 1
    · funext; ring
    · ring
  have j := (r.mul h1).add (r3.mul h4)
  have he : phase w z*slope g f i (phase w z) =
      level g f i (phase w z) + level g f (!i) (phase w z-1) := by
    rw [slope_eq ht,mul_div_cancel₀ _ hv.ne']
  convert j using 1
  · rfl
  unfold gain
  dsimp only
  have hc : z^3*(-q/z^2) = -z*q := by field_simp
  rw [show w+12*z=(phase w z+6*z^2)/z by unfold phase; field_simp; ring]
  have hdz := div_mul_cancel₀ (phase w z+6*z^2) hz.ne'
  linarith only [he,congrArg (fun x ↦ x*slope g f (!i) (phase w z-1)) hc,
    congrArg (fun x ↦ x*slope g f i (phase w z)) hdz,
    congrArg (fun x ↦ z^2*x*decay (phase w z)) hdz,
    congrArg (fun x ↦ z^2*x*line K q b z*curvature g f (!i) (phase w z-1)) hdz]
end
end Erdos708.ProductClock.Moment
end

-- MomentChild.lean
section
namespace Erdos708.ProductClock.Moment
structure ClockArgs (a b p x z : ℝ) : Prop where
  large : 600 < p
  clock : a = b-b/p
  hz : z ∈ Set.Icc a b
  pos : 0 < z
  bound : z ≤ 5/32
  range : |1/z-x| ≤ 16/100
  band : (0 ≤ 1/z-x ∧ 1/z-x ≤ 6/100) ∨ (250000 < p ∧ z < 1/12)
structure ChildBounds (t u x z b : ℝ) : Prop where
  lower : t-1-25/1000 ≤ u
  upper : t ≤ 9 → u ≤ t-1+25/1000
  drift : |(1/z-x)*z| ≤ 25/1000
  forward : x*z ≤ t → t-1+(1/z-x)*z ≤ u
  flat : t < x*z → u < 2 ∧ t-1+(1/z-x)*z < 2
  ratio : b^2 ≤ 1004/1000*z^2
  extra : 6*z^2 ≤ 16/100
variable {a b p x z : ℝ}
private theorem ClockArgs.tiny (C : ClockArgs a b p x z) :
    |(1/z-x)*z| ≤ 14/1000 ∧ (600/599:ℝ)*z ≥ b ∧
    (|(1/z-x)*z| ≤ 1/100 ∨ (250000/249999:ℝ)*z ≥ b) := by
  have h := C.hz.1
  have hp := C.large
  have hp0 : 0 < p := by linarith
  have hi := C.hz.2
  have hz := C.pos
  rw [C.clock] at h
  have hr := (le_div_iff₀ hp0).mp (show b-z ≤ b/p by linarith)
  have hb : 600/599*z ≥ b := by nlinarith
  rw [abs_mul,abs_of_pos hz]
  rcases C.band with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · rw [abs_of_nonneg hl]
    have hm := mul_le_mul hu C.bound hz.le (by norm_num)
    exact ⟨by linarith only [hm],hb,Or.inl (by linarith only [hm])⟩
  · have hm := mul_le_mul C.range hu.le hz.le (by norm_num)
    exact ⟨by linarith only [hm],hb,Or.inr (by nlinarith)⟩
theorem ClockArgs.compare (C : ClockArgs a b p x z) (w : ℝ)
    (hw : 19/20 ≤ z*(w+6*z)) :
    ChildBounds (z*(w+6*z)) (b*(w-x+6*b)) x z b := by
  let t := z*(w+6*z)
  let u := b*(w-x+6*b)
  let δ := (b-z)/z
  have hz := C.pos
  have hb := hz.trans_le C.hz.2
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr C.hz.2) hz.le
  obtain ⟨hr,hb',hband⟩ := C.tiny
  have hδ' : δ ≤ 1/599 := (div_le_iff₀ hz).mpr (by linarith only [hb'])
  have hb0 : b ≤ 16/100 := by linarith only [hb',C.bound]
  have he : 6*b*z ≤ 16/100 := by
    have hm := mul_le_mul hb0 C.bound hz.le (by norm_num)
    linarith only [hm]
  have h0 : 0 ≤ 6*b*z := by positivity
  have h1 : t-1+(1/z-x)*z = t-x*z := by field_simp; ring
  have h2 : u = t-x*z+δ*(t-x*z+6*b*z) := by
    unfold u t δ
    field_simp
    ring
  have h3 := abs_le.mp hr
  have h4 : 93/100 ≤ x*z ∧ x*z ≤ 102/100 := by
    constructor <;> linarith only [h1,h3.1,h3.2]
  change 19/20 ≤ t at hw
  have hl : t-1-25/1000 ≤ u := by
    have hm := mul_le_mul_of_nonneg_left
      (show -1 ≤ t-x*z+6*b*z by linarith only [hw,h4.2,h0]) hδ
    linarith only [h1,h2,h3.1,hm,hδ']
  have hu (ht : t ≤ 9) : u ≤ t-1+25/1000 := by
    have hm := mul_le_mul_of_nonneg_left
      (show t-x*z+6*b*z ≤ 33/4 by linarith only [ht,h4.1,he]) hδ
    rcases hband with h|h
    · linarith only [h1,h2,(abs_le.mp h).2,hm,hδ']
    · have hδ'' : δ ≤ 1/249999 := (div_le_iff₀ hz).mpr (by linarith only [h])
      linarith only [h1,h2,h3.2,hm,hδ'']
  refine ⟨hl,hu,by linarith only [hr],?_,?_,?_,?_⟩
  · intro h
    change x*z ≤ t at h
    change t-1+(1/z-x)*z ≤ u
    rw [h1,h2]
    exact le_add_of_nonneg_right (mul_nonneg hδ (add_nonneg (sub_nonneg.mpr h) h0))
  · intro h
    change t < x*z at h
    change u < 2 ∧ t-1+(1/z-x)*z < 2
    have hh := hu (by linarith only [h,h4.2])
    constructor <;> linarith only [h,h4.2,hh,h1]
  · have hm := mul_self_le_mul_self hb.le hb'
    nlinarith only [hm,sq_nonneg z]
  · have hm := mul_self_le_mul_self hz.le C.bound
    nlinarith only [hm]
end Erdos708.ProductClock.Moment
end

-- MomentPressure.lean
section
namespace Erdos708.ProductClock.Moment
theorem pressure {z t v m M L H h k A R K q D child G : ℝ}
    (hz : 0 < z) (hm : 0 ≤ m) (hM : 0 ≤ M) (hR : 0 ≤ R) (hk : 0 ≤ k)
    (hK : 0 ≤ K) (hK' : K ≤ 9/100) (hv : t ≤ v) (hv' : v ≤ t+16/100)
    (hD : |D| ≤ 16/100) (hq : q-D ≤ 8/100*z)
    (hchild : child ≤ G - m*(D*z) + M*(D*z)^2/2 +
      z^2*(1004/1000*H - (K-11/100000)*L))
    (hcost : 8/100*m + 128/10000*M + 1004/1000*H + 11/100000*L +
        9/100*max ((t+16/100)*R-3*m-L) 0 < 6*A - 3*h + t*k) :
    child < G + z^2*(6*A - 3*h + v*k + K*(3*m-v*R)) - z*q*m := by
  have hd : D^2 ≤ (16/100 : ℝ)^2 := by
    have hd' := mul_self_le_mul_self (abs_nonneg D) hD
    rw [←sq_abs]
    nlinarith only [hd']
  have h1 : K*(v*R-3*m-L) ≤ 9/100*max ((t+16/100)*R-3*m-L) 0 := by
    have hvm := mul_le_mul_of_nonneg_right hv' hR
    have h2 := le_max_left ((t+16/100)*R-3*m-L) 0
    have h3 := le_max_right ((t+16/100)*R-3*m-L) 0
    have h4 : v*R-3*m-L ≤ max ((t+16/100)*R-3*m-L) 0 := by linarith
    exact (mul_le_mul_of_nonneg_left h4 hK).trans (mul_le_mul_of_nonneg_right hK' h3)
  have h2 : 8/100*m + 128/10000*M + 1004/1000*H - (K-11/100000)*L <
      6*A - 3*h + v*k + K*(3*m-v*R) := by
    linarith only [hcost,h1,mul_le_mul_of_nonneg_right hv hk]
  have h3 := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hz)
  have h4 := mul_le_mul_of_nonneg_left hq (mul_nonneg hz.le hm)
  have h5 := mul_le_mul_of_nonneg_right hd (mul_nonneg hM (sq_nonneg z))
  linarith only [hchild,h3,h4,h5]
theorem child_credit {b z K K0 H h m L : ℝ}
    (hz : 0 < z) (hb : z ≤ b) (hr : b^2 ≤ 1004/1000*z^2)
    (h0 : 0 ≤ K0) (hk : K - 11/100000 ≤ K0)
    (hm : L ≤ m) (hl : 0 ≤ L) (hh : 0 ≤ h) (hh' : h ≤ H) :
    b^2*(h-K0*m) ≤ z^2*(1004/1000*H - (K-11/100000)*L) := by
  have h1 := mul_le_mul hr hh' hh (by positivity)
  have h2 := mul_le_mul hk hm hl h0
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg z)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hb 2)
    (mul_nonneg h0 (hl.trans hm))
  linarith only [h1,h3,h4]
end Erdos708.ProductClock.Moment
end

-- MomentTaylor.lean
section
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
theorem weak_descent {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (left : ∀ x ∈ Icc a b, ∃ M : ℝ, 0 < M ∧
      ∀ y ∈ Icc a x, F x ≤ F y + (x-y)*M)
    (right : ∀ x ∈ Ico a b, ∀ ε : ℝ, 0 < ε → ∃ y ∈ Ioc x b, F y ≤ F x + (y-x)*ε) :
    F b ≤ F a := by
  rcases hab.eq_or_lt with h|h
  · exact h ▸ le_rfl
  by_contra! hf
  let ε := (F b-F a)/(2*(b-a))
  have hp : 0 < ε := div_pos (sub_pos.mpr hf) (by linarith)
  have hq : (F b-F a) = ε*(2*(b-a)) := (div_mul_cancel₀ _ (by linarith : 2*(b-a) ≠ 0)).symm
  have hd : (F b - b*ε) ≤ (F a - a*ε) := by
    apply descent (F:=fun t => F t - t*ε) hab
    · intro x hx
      obtain ⟨m,hm,hm'⟩ := left x hx
      refine ⟨m,hm,?_⟩
      intro y hy
      linarith [hm' y hy, mul_le_mul_of_nonneg_right hy.2 hp.le]
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := right x hx ε hp
      exact ⟨y,hy,by linarith⟩
  linarith
theorem quad_descent {F : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hm : 0 ≤ M)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F y - F x ≤ M*(y-x)^2) : F b ≤ F a := by
  apply weak_descent hab
  · intro x hx
    refine ⟨M*(b-a)+1, by linarith [mul_nonneg hm (sub_nonneg.mpr hab)],?_⟩
    intro y hy
    have hs : x-y ≤ b-a := by linarith [hx.2,hy.1]
    linarith [h y x hy.1 hy.2 hx.2, hy.2,
      mul_le_mul_of_nonneg_left hs (mul_nonneg hm (sub_nonneg.mpr hy.2))]
  · intro x hx ε hε
    let y := min b (x+ε/(M+1))
    have hy : x < y := lt_min hx.2 (lt_add_of_pos_right _ (by positivity))
    have hb : y ≤ b := min_le_left _ _
    have hd : y-x ≤ ε/(M+1) := sub_le_iff_le_add'.mpr (min_le_right _ _)
    have hl := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < M+1)).mp hd)
      (sub_nonneg.mpr hy.le)
    exact ⟨y,⟨hy,hb⟩,by linarith [h x y hx.1 hy.le hb, sq_nonneg (y-x)]⟩
variable {g f : ℝ → ℝ} (P : Delay g f) {i : Bool}
include P
theorem reverse_tangent {x y : ℝ} (hx : leftEnd i ≤ x) (hy : x ≤ y) :
    (y-x)*slope g f i y ≤ level g f i x - level g f i y := by
  have hp := P.slope_pos (hx.trans hy)
  have hd : level g f i y + y*slope g f i y ≤ level g f i x + x*slope g f i y := by
    apply weak_descent (F:=fun t => level g f i t + t*slope g f i y) hy
    · intro a ha
      refine ⟨_,hp, fun b hb => ?_⟩
      linarith [P.mono (hx.trans hb.1) hb.2]
    · intro a ha ε hε
      obtain ⟨δ,hδ,hδ'⟩ := P.right i a (hx.trans ha.1) ε hε
      let b := min y (a+δ/2)
      have hb : a < b := lt_min ha.2 (by linarith)
      have hu : b < a+δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨b,⟨hb,min_le_left _ _⟩,?_⟩
      linarith [hδ' b ⟨hb,hu⟩,mul_le_mul_of_nonneg_left
        (P.slope_mono (hx.trans ha.1) ha.2.le) (sub_nonneg.mpr hb.le)]
  linarith
theorem curvature_local {x y M : ℝ} (hx : leftEnd i ≤ x) (hy : x ≤ y)
    (hm : curvature g f i x ≤ M)
    (hcell : leftEnd (!i) ≤ x-1 ∨ (i=true ∧ y ≤ 3)) :
    slope g f i x - slope g f i y ≤ M*(y-x) := by
  have hd : level g f (!i) (x-1) ≤ level g f (!i) (y-1) + (y-x)*slope g f (!i) (x-1) := by
    rcases hcell with h|⟨h,h3⟩
    · simpa only [sub_sub_sub_cancel_right] using
        P.support (!i) (x-1) (y-1) h (by linarith)
    subst i
    change g (x-1) ≤ g (y-1)+(y-x)*slope g f false (x-1)
    rw [P.cap _ (by linarith),P.cap (y-1) (by linarith)]
    rcases lt_or_eq_of_le (show x-1 ≤ 2 by linarith) with h|h
    · simp [slope,h]
    · rw [h,P.slope_top]
      linarith
  have hp := (left_pos i).trans_le hx
  have h1 : x*slope g f i x = level g f i x + level g f (!i) (x-1) := by
    rw [slope_eq hx, mul_div_cancel₀ _ hp.ne']
  have h2 : y*slope g f i y = level g f i y + level g f (!i) (y-1) := by
    rw [slope_eq (hx.trans hy),mul_div_cancel₀ _ (hp.trans_le hy).ne']
  have hn : ¬((!i) = true ∧ x < 2) := by
    cases i
    · change 2 ≤ x at hx
      simp [not_lt.mpr hx]
    · simp
  rw [curvature, ite_eq_right hn, div_le_iff₀ hp] at hm
  apply le_of_mul_le_mul_left _ hp
  linarith [P.support i x y hx hy, mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left (P.slope_mono hx hy) (sub_nonneg.mpr hy)]
theorem curvature_band {x y M : ℝ} (hx : leftEnd i ≤ x) (hy : x ≤ y)
    (hm : ∀ t, x ≤ t → t ≤ y → curvature g f i t ≤ M) :
    slope g f i x - slope g f i y ≤ M*(y-x) := by
  cases i
  · change 2 ≤ x at hx
    exact curvature_local P hx hy (hm x le_rfl hy)
      (.inl (by change 19/20 ≤ x-1; linarith))
  · rcases le_total y 3 with h|h
    · exact curvature_local P hx hy (hm x le_rfl hy) (.inr ⟨rfl,h⟩)
    rcases le_total 3 x with h'|h'
    · exact curvature_local P hx hy (hm x le_rfl hy)
        (.inl (by change 2 ≤ x-1; linarith))
    have h1 := curvature_local P hx h' (hm x le_rfl hy) (.inr ⟨rfl,le_rfl⟩)
    have h2 := curvature_local P (hx.trans h') h (hm 3 h' h)
      (.inl (by change (2:ℝ) ≤ 3-1; norm_num))
    linarith
theorem forward {r t M : ℝ} (hr : leftEnd i ≤ r) (ht : r ≤ t) (hm : 0 ≤ M)
    (hc : ∀ u, r ≤ u → u ≤ t → curvature g f i u ≤ M) :
    level g f i t ≤ level g f i r - slope g f i r * (t-r) + M*(t-r)^2/2 := by
  let F := fun x => level g f i x + slope g f i r * (x-r) - M*(x-r)^2/2
  have h : F t ≤ F r := by
    apply quad_descent ht hm
    intro x y hx hxy hy
    have hs := reverse_tangent P (hr.trans hx) hxy
    have hl := curvature_band P hr (hx.trans hxy)
      (fun u hu hu' => hc u hu (hu'.trans hy))
    unfold F
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy),
      mul_nonneg hm (sq_nonneg (y-x))]
  unfold F at h
  linarith
theorem backward {r t M : ℝ} (ht : leftEnd i ≤ t) (hr : t ≤ r) (hm : 0 ≤ M)
    (hc : ∀ u, t ≤ u → u ≤ r → curvature g f i u ≤ M) :
    level g f i t ≤ level g f i r - slope g f i r * (t-r) + M*(t-r)^2/2 := by
  let F := fun x => -level g f i x - slope g f i r * (x-r) + M*(x-r)^2/2
  have h : F r ≤ F t := by
    apply quad_descent hr hm
    intro x y hx hxy hy
    have hs := P.support i x y (ht.trans hx) hxy
    have hl := curvature_band P (ht.trans hx) (hxy.trans hy)
      (fun u hu hu' => hc u (hx.trans hu) hu')
    unfold F
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy),
      mul_nonneg hm (sq_nonneg (y-x))]
  unfold F at h
  linarith
theorem taylor {r e M : ℝ} (hr : i = true → 975/1000 ≤ r) (he : |e| ≤ 25/1000)
    (hm : 0 ≤ M) (hc : ∀ u : ℝ, r - 25/1000 ≤ u → u ≤ r + 25/1000 →
      curvature g f i u ≤ M) :
    level g f i (r+e) ≤ level g f i r - slope g f i r * e + M * e^2 / 2 := by
  rw [abs_le] at he
  by_cases h : leftEnd i ≤ r
  · rcases le_total r (r+e) with hp|hp
    · have ha := forward P h hp hm (fun u hu hu' => hc u (by linarith) (by linarith))
      rwa [show r+e-r=e by ring] at ha
    rcases le_total (leftEnd i) (r+e) with hl|hl
    · have ha := backward P hl hp hm (fun u hu hu' => hc u (by linarith) (by linarith))
      rwa [show r+e-r=e by ring] at ha
    cases i
    · change r+e ≤ 2 at hl
      change 2 ≤ r at h
      have ha := backward P (i:=false) (t:=2) le_rfl h hm
        (fun u hu hu' => hc u (by linarith) (by linarith))
      have hs := P.slope_pos (i:=false) (t:=r) h
      have hsq : (2-r)^2 ≤ e^2 := by
        linarith [mul_nonneg (by linarith : 0 ≤ 2-r-e) (by linarith : 0 ≤ r-2-e)]
      change g 2 ≤ g r - _ + _ at ha
      change g (r+e) ≤ g r - _ + _
      rw [P.cap _ hl]
      linarith [mul_le_mul_of_nonneg_left (by linarith : e ≤ 2-r) hs.le,
        mul_le_mul_of_nonneg_left hsq hm]
    · change r+e ≤ 19/20 at hl
      have hs := hr rfl
      have heq : r+e = 19/20 := by linarith
      have ha := backward P (i:=true) (t:=r+e) (by exact heq.ge) hp hm
        (fun u hu hu' => hc u (by linarith) (by linarith))
      rwa [show r+e-r=e by ring] at ha
  cases i
  · change ¬ (2 ≤ r) at h
    change g (r+e) ≤ g r - slope g f false r * e + M*e^2/2
    have hs : slope g f false r = 0 := by simp [slope,not_le.mp h]
    rw [hs,P.cap r (by linarith)]
    have hle : g (r+e) ≤ g 2 := by
      rcases le_total (r+e) 2 with hu|hu
      · exact (P.cap _ hu).le
      exact P.lower_mono 2 _ hu
    linarith [mul_nonneg hm (sq_nonneg e)]
  · change ¬ (19/20 ≤ r) at h
    linarith [hr rfl]
end
end Erdos708.ProductClock.Moment
end

-- MomentOpposite.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {t u z x b K K0 w M L : ℝ}
theorem child_term (P : Delay g f) (B : ChildBounds t (phase w b) x z b)
    (hz : 0 < z) (hb : z ≤ b) (hk : K-11/100000 ≤ K0) (h0 : 0 ≤ K0)
    (hl : 0 ≤ L)
    (hL : L = 0 ∨ (t ≤ 9 ∧ 2 ≤ t-1-25/1000 ∧
       ∀ v : ℝ, t-1-25/1000 ≤ v → v ≤ t-1+25/1000 → L ≤ slope g f i (v-1))) :
    slot g f (!i) K0 w b / b ≤ level g f (!i) (phase w b) +
       z^2*(1004/1000*correction (t-1-25/1000) - (K-11/100000)*L) := by
  have hb0 := hz.trans_le hb
  unfold slot
  rw [Bool.not_not]
  split
  · rename_i h
    have he : L = 0 := hL.resolve_right (fun h1 ↦
      (not_lt_of_ge (h1.2.1.trans B.lower)) h.2)
    rw [h.1,he]
    change b*g 2/b ≤ g (phase w b) + _
    rw [mul_div_cancel_left₀ _ hb0.ne',P.cap _ h.2.le,mul_zero,sub_zero]
    have hh := correction_pos (t-1-25/1000)
    exact le_add_of_nonneg_right (by positivity)
  · rename_i h
    have hs : L ≤ slope g f i (phase w b - 1) := by
      rcases hL with h1|h1
      · rw [h1]
        apply (abs_slope P _).1
        intro hi
        have he : 2 ≤ phase w b := le_of_not_gt fun ht ↦ h ⟨hi,ht⟩
        linarith
      · exact h1.2.2 _ B.lower (B.upper h1.1)
    have h1 := child_credit hz hb B.ratio h0 hk hs hl (correction_pos _).le
      (correction_mono B.lower)
    unfold bound
    rw [Bool.not_not]
    rw [show (b * level g f (!i) (phase w b) + b^3 *
        (correction (phase w b) - K0 * slope g f i (phase w b - 1))) / b =
        level g f (!i) (phase w b) + b^2 *
        (correction (phase w b) - K0 * slope g f i (phase w b - 1)) by
          field_simp]
    exact add_le_add_right h1 _
theorem child_profile (P : Delay g f) (B : ChildBounds t u x z b)
    (hz : 0 < z) (ht : leftEnd i ≤ t) (hm : 0 ≤ M)
    (hc : ∀ v : ℝ, t-1-25/1000 ≤ v → v ≤ t-1+25/1000 →
      curvature g f (!i) v ≤ M) :
    level g f (!i) u ≤ level g f (!i) (t-1) -
       slope g f (!i) (t-1) * ((1/z-x)*z) + M*((1/z-x)*z)^2/2 := by
  have hr : (!i) = true → 975/1000 ≤ t-1 := by
    cases i
    · change 2 ≤ t at ht
      intro _; linarith
    · simp
  apply le_trans _ (taylor P hr B.drift hm hc)
  rcases le_or_gt (x*z) t with h|h
  · cases i
    · apply P.upper_mono _ _ _ (B.forward h)
      change 2 ≤ t at ht
      linarith only [ht,(abs_le.mp B.drift).1]
    · exact P.lower_mono _ _ (B.forward h)
  · have h1 := (abs_le.mp B.drift).1
    rw [sub_mul,one_div,inv_mul_cancel₀ hz.ne'] at h1
    cases i
    · change 2 ≤ t at ht
      linarith
    · obtain ⟨h2,h3⟩ := B.flat h
      exact le_of_eq ((P.cap _ h2.le).trans (P.cap _ h3.le).symm)
end
end Erdos708.ProductClock.Moment
end

-- MomentStep.lean
section
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
structure Step (K q a b p x : ℝ) : Prop where
  order : a ≤ b
  args : ∀ z ∈ Icc a b, ClockArgs a b p x z
  range : ∀ z ∈ Icc a b, 0 ≤ line K q b z ∧ line K q b z ≤ 9/100
  shift : ∀ z ∈ Icc a b, line K q b z - 11/100000 ≤ K
  drift : ∀ z ∈ Icc a b, q-(1/z-x) ≤ 8/100*z
theorem curve_nonneg {g f : ℝ → ℝ} (P : Delay g f) {i : Bool} {t : ℝ}
    (ht : i = true → 19/20 ≤ t) : 0 ≤ curvature g f i t := by
  unfold curvature
  split
  · exact le_rfl
  · rename_i h
    have ha : leftEnd i ≤ t := by
      cases i
      · change 2 ≤ t
        exact le_of_not_gt (fun h1 ↦ h ⟨rfl,h1⟩)
      · exact ht rfl
    have h1 := P.slope_pos ha
    have h2 := (abs_slope P (opp_domain ha)).1
    have h3 := (left_pos i).trans_le ha
    positivity
namespace Step
variable {K q a b p x w z : ℝ} {g f : ℝ → ℝ} {i : Bool}
theorem initial (H : Step K q a b p x) : 0 ≤ K := by
  simpa [line] using (H.range b ⟨H.order,le_rfl⟩).1
theorem increase (H : Step K q a b p x) (P : Delay g f)
    (hz : z ∈ Icc a b) (ht : leftEnd i ≤ phase w z) (U : Controls g f i (phase w z)) :
    slot g f (!i) K (w-x) b / b < gain g f i (line K q b z) q w z := by
  obtain ⟨M,L,hM,hL,hm,hl,hc⟩ := U
  have C := H.args _ hz
  have ha : 19/20 ≤ phase w z := (show 19/20 ≤ leftEnd i by
    cases i <;> norm_num [leftEnd]).trans ht
  have B : ChildBounds (phase w z) (phase (w-x) b) x z b := C.compare w ha
  have h1 := child_term (i := i) P B C.pos hz.2 (H.shift _ hz) H.initial hL hl
  have h2 := child_profile P B C.pos ht hM hm
  have h3 := h1.trans (add_le_add_left h2 _)
  have hr := opp_domain ht
  have h6 := decay_nonneg (phase w z)
  have hv : phase w z ≤ phase w z + 6*z^2 := by linarith only [sq_nonneg z]
  have hv' := add_le_add_right B.extra (phase w z)
  exact pressure C.pos (abs_slope P hr).1 hM (curve_nonneg P hr) h6
    (H.range _ hz).1 (H.range _ hz).2 hv hv' C.range (H.drift _ hz) h3 hc
end Step
end
end Erdos708.ProductClock.Moment
end

-- MomentEdge.lean
section
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
structure Edge (a b p : ℝ) : Prop where
  large : 600 < p
  clock : a = b-b/p
  pos : 0 < a
  top : b ≤ 5/32
namespace Edge
variable {a b p x K K' q : ℝ}
theorem order (H : Edge a b p) : a ≤ b := by
  have hp : 1 < p := by linarith [H.large]
  have hb : 0 < b := by
    have ho := H.pos
    rw [H.clock,show b-b/p=b*(1-1/p) by ring] at ho
    exact pos_of_mul_pos_left ho (sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0<p)).mpr (by linarith)))
  exact H.clock.le.trans (sub_le_self _ (div_nonneg hb.le (by linarith)))
theorem endpoint (H : Edge a b p) (K q : ℝ) : line K (a*q) b a = K+q/p := by
  have ha := H.pos
  have hb := ha.trans_le H.order
  have hp : 0 < p := by linarith [H.large]
  unfold line
  field_simp
  rw [H.clock]
  field_simp
  ring
theorem bounds (H : Edge a b p) {z : ℝ} (hz : z ∈ Icc a b) :
    1/b ≤ 1/z ∧ 1/z ≤ 1/a := by
  exact ⟨one_div_le_one_div_of_le (H.pos.trans_le hz.1) hz.2,
    one_div_le_one_div_of_le H.pos hz.1⟩
theorem compile (H : Edge a b p)
    (hr : ∀ z ∈ Icc a b, |1/z-x| ≤ 16/100 ∧
      ((0 ≤ 1/z-x ∧ 1/z-x ≤ 6/100) ∨ (250000 < p ∧ z < 1/12)))
    (hK : 0 ≤ K ∧ K ≤ 9/100) (hK' : 0 ≤ K' ∧ K' ≤ 9/100)
    (he : K' = line K q b a) (hinc : K' - K ≤ 11/100000)
    (hd : q-(1/b-x) ≤ 8/100*a) : Step K q a b p x := by
  have hm (z : ℝ) (hz : z ∈ Icc a b) :
      (K ≤ line K q b z ∧ line K q b z ≤ K') ∨
      (K' ≤ line K q b z ∧ line K q b z ≤ K) := by
    rw [he]
    unfold line
    obtain ⟨h₁,h₂⟩ := H.bounds hz
    rcases le_total 0 q with hq|hq
    · left
      exact ⟨le_add_of_nonneg_right (mul_nonneg hq (sub_nonneg.mpr h₁)),
        (add_le_add_right) (mul_le_mul_of_nonneg_left (show 1/z-1/b ≤ 1/a-1/b by linarith only [h₂]) hq) _⟩
    · right
      exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left (show 1/z-1/b ≤ 1/a-1/b by linarith only [h₂]) hq) _,
        (add_le_of_nonpos_right) (mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr h₁))⟩
  refine ⟨H.order,fun z hz ↦ ⟨H.large,H.clock,hz,H.pos.trans_le hz.1,hz.2.trans H.top,
    (hr z hz).1,(hr z hz).2⟩,?_,?_,?_⟩
  · intro z hz
    rcases hm z hz with h|h
    · exact ⟨hK.1.trans h.1,h.2.trans hK'.2⟩
    · exact ⟨hK'.1.trans h.1,h.2.trans hK.2⟩
  · intro z hz
    rcases hm z hz with h|h <;> linarith only [h.2,hinc]
  · intro z hz
    linarith only [hd,(H.bounds hz).1,hz.1]
theorem ramp (H : Edge a b p) (hl : x ≤ 1/b) (hu : 1/a ≤ x+6/100)
    (hK : 0 ≤ K) (hK' : K' ≤ 9/100) (he : K' = K+(64/1000)/p) :
    Step K (a*(64/1000)) a b p x ∧ K' = line K (a*(64/1000)) b a := by
  have hp : 0 < p := by linarith [H.large]
  have hs : 0 ≤ (64/1000)/p := by positivity
  have he' := he.trans (H.endpoint _ _).symm
  refine ⟨H.compile ?_ ⟨hK,by linarith⟩ ⟨by linarith,hK'⟩ he' ?_ ?_,he'⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := H.bounds hz
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, Or.inl ⟨by linarith,by linarith⟩⟩
  · rw [he,add_sub_cancel_left]
    exact (div_le_iff₀ hp).mpr (by linarith [H.large])
  · linarith only [hl,H.pos]
end Edge
end
end Erdos708.ProductClock.Moment
end

-- MomentShape.lean
section
namespace Erdos708.ProductClock.Moment
noncomputable section
structure Terminal (g f h : ℝ → ℝ) (κ : ℝ) : Prop where
  short : ∀ t z b : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ b → b ≤ 1/10 →
    2+(z+b) ≤ t → 294/100*(z/2-z^2/12)+14/10*b ≤ t*(κ-g t)
  long : ∀ t : ℝ, 3 ≤ t → t*(g t+f t) ≤ 615/1000 ∧ t*h t ≤ 28/100
  hcap : ∀ t : ℝ, 0 ≤ h t ∧ h t ≤ 85/1000
structure Endpoint (a x e : ℝ) : Prop where
  large : 639/100 ≤ x
  pos : 0 < a
  high : a ≤ 5/32
  drift : |1/a-x| ≤ 16/100
  err : |e| ≤ 11/100
  band : (1/a-x ≤ 6/100 ∧ x ≤ 20) ∨ 1/a-x ≤ e+25/1000
def extra (x e : ℝ) := (31/100-2*e)/x
def polyHalf (z : ℝ) := z/2-z^2/12
namespace Endpoint
variable {a x e w v : ℝ}
theorem weight (H : Endpoint a x e) :
    975/1000 ≤ a*x ∧ a*x ≤ 1025/1000 := by
  have hs := mul_le_mul (H.drift) H.high H.pos.le (by norm_num)
  have hx : |(1/a-x)*a| ≤ 16/100*(5/32) := by
    rw [abs_mul, abs_of_pos H.pos]
    exact hs
  rw [sub_mul,one_div,inv_mul_cancel₀ H.pos.ne',mul_comm x a] at hx
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
theorem extra_range (H : Endpoint a x e) : 0 ≤ extra x e ∧ extra x e ≤ 1/10 := by
  have hx : 0 < x := by linarith only [H.large]
  obtain ⟨hl,hu⟩ := abs_le.mp H.err
  unfold extra
  exact ⟨div_nonneg (by linarith) hx.le,(div_le_iff₀ hx).mpr (by linarith only [hl,H.large])⟩
theorem drift_cost (H : Endpoint a x e) (hv : 2 ≤ v) (hv' : v ≤ 3) :
    v*(1/a-x) ≤ 2*e+185/1000 + 5*a := by
  obtain ⟨hl,hu⟩ := abs_le.mp H.err
  rcases H.band with ⟨hd,hx⟩|hd
  · have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ v by linarith)
    have hz := mul_le_mul_of_nonneg_left hx H.pos.le
    linarith only [hl,hh,hz,H.weight.1,hv']
  · have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ v by linarith)
    have hy := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hv)
    linarith only [hh,hy,hv',H.pos]
theorem shift (H : Endpoint a x e) (hv : 2 ≤ v) (hv' : v ≤ 3) :
    v + extra x e ≤ phase (v*x+1/2) a := by
  have hx : 0 < x := by linarith only [H.large]
  have h₁ := H.drift_cost hv hv'
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp H.drift).2 H.extra_range.1
  have h₃ : extra x e * x = 31/100-2*e := div_mul_cancel₀ _ hx.ne'
  have h₄ : 16/100 * extra x e ≤ a := by
    apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc,h₃]
    linarith only [(abs_le.mp H.err).1,H.weight.1]
  unfold phase
  rw [←div_le_iff₀' H.pos]
  rw [div_eq_mul_one_div]
  linarith only [h₁,h₂,h₃,h₄,H.pos]
theorem ratio (H : Endpoint a x e) (hw : 2*x ≤ w) :
    89/100*(w+1/2+6*a) ≤ w := by linarith only [H.large,H.high,hw]
theorem long_time (H : Endpoint a x e) (hw : 3*x ≤ w) :
    3 ≤ phase (w+1/2) a := by
  have hs := H.shift (v:=3) (by norm_num) le_rfl
  exact (le_add_of_nonneg_right H.extra_range.1).trans
    (hs.trans (mul_le_mul_of_nonneg_left (by linarith only [hw]) H.pos.le))
end Endpoint
end
end Erdos708.ProductClock.Moment
end

-- MomentHigh.lean
section
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
structure High (a b p x E : ℝ) : Prop extends Edge a b p where
  huge : 250000 < p
  low : 122/10 ≤ x
  small : x^2 ≤ 2/100*p
  err : |E| ≤ 11/100
  lower : E - x/p - 61/1000/x ≤ 1/b-x
  upper : 1/a-x ≤ E+25/1000
namespace High
variable {a b p x E K K' : ℝ}
theorem tiny (H : High a b p x E) : 0 ≤ x/p ∧ x/p ≤ 1/500 := by
  have hp : 0 < p := by linarith [H.huge]
  refine ⟨div_nonneg (by linarith [H.low]) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  nlinarith only [H.small,mul_nonneg (show 0 ≤ x by linarith [H.low])
    (show 0 ≤ x-10 by linarith [H.low])]
theorem drift (H : High a b p x E) :
    a*(x*(E-x/(2*p)))-(1/b-x) ≤ 8/100*a := by
  have hp : 0 < p := by linarith [H.huge]
  have hx : 0 < x := by linarith [H.low]
  have hb := H.pos.trans_le H.order
  have h1 := mul_le_mul_of_nonneg_left H.lower hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at h1
  have h2 := (div_le_iff₀ hp).mpr H.small
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp H.err).1 H.tiny.1
  have h4 := mul_le_mul_of_nonneg_left H.tiny.2 H.tiny.1
  have h5 := H.tiny.2
  apply le_of_mul_le_mul_left _ (show 0 < 1/b by positivity)
  have he : 1/b*a = 1-1/p := by rw [H.clock]; field_simp
  rw [mul_sub, ← mul_assoc, he,mul_left_comm (1/b) (8/100),he,←mul_assoc, sub_mul,one_mul,
    show 1/p*x=x/p by ring]
  have h6 : 1/p ≤ x/p := div_le_div_of_nonneg_right (by linarith [H.low]) hp.le
  rw [show x/(2*p)=x/p/2 by ring]
  rw [show x^2/p = x*(x/p) by ring] at h2
  linarith only [h1,h2,h3,h4,h5,h6,sq_nonneg (1/b-x)]
theorem args (H : High a b p x E) {z : ℝ} (hz : z ∈ Icc a b) :
    |1/z-x| ≤ 16/100 ∧ 250000 < p ∧ z < 1/12 := by
  have hx : 0 < x := by linarith [H.low]
  have h1 : 61/1000/x ≤ 6/1000 := (div_le_iff₀ hx).mpr (by linarith [H.low])
  obtain ⟨h2,h3⟩ := H.bounds hz
  obtain ⟨h4,h5⟩ := abs_le.mp H.err
  have h6 : -(16/100) ≤ 1/z-x := by linarith only [h1,h2,h4,H.lower,H.tiny.2]
  refine ⟨abs_le.mpr ⟨h6,by linarith only [H.upper,h3,h5]⟩,H.huge,?_⟩
  have h7 : 12 < 1/z := by linarith only [h6,H.low]
  exact (lt_div_iff₀ (by norm_num : (0:ℝ)<12)).mpr
    (by linarith only [(lt_div_iff₀ (H.pos.trans_le hz.1)).mp h7])
theorem endpoint (H : High a b p x E) : Endpoint a x E :=
  ⟨by linarith [H.low], H.pos,H.order.trans H.top,(H.args ⟨le_rfl,H.order⟩).1,H.err,Or.inr H.upper⟩
theorem assemble (H : High a b p x E) (hK : 0 ≤ K ∧ K ≤ 9/100)
    (hK' : 0 ≤ K' ∧ K' ≤ 9/100) (he : K' = K + x/p*(E-x/(2*p))) :
    Step K (a*(x*(E-x/(2*p)))) a b p x ∧ K' = line K (a*(x*(E-x/(2*p)))) b a := by
  have he' : K' = line K (a*(x*(E-x/(2*p)))) b a := by
    rw [H.toEdge.endpoint,he]
    ring
  refine ⟨H.compile (fun z hz ↦ ⟨(H.args hz).1,Or.inr (H.args hz).2⟩) hK hK' he' ?_ H.drift,he'⟩
  have hp : 0 < p := by linarith [H.huge]
  have h1 : x ≤ 1/2000*p := by
    nlinarith only [H.small,H.huge,sq_nonneg (x-40)]
  have h2 := (div_le_iff₀ hp).mpr h1
  have h3 : E-x/(2*p) ≤ 11/100 := by
    rw [show x/(2*p)=x/p/2 by ring]
    linarith only [(abs_le.mp H.err).2,H.tiny.1]
  linarith only [he,h2,mul_le_mul_of_nonneg_left h3 H.tiny.1]
end High
end
end Erdos708.ProductClock.Moment
end

-- MomentOffset.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
def Signed (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := E a n (Real.log n) γ
def Primitive (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :=
  F a (fun k ↦ Real.log k) n (Real.log n) γ
def Weights (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a n = if IsPrimePow n then Real.log n.minFac else 0
def Truncation (a : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 250000 ≤ N →
    0 ≤ -Real.log (density N) - Cancel.A a N ∧
    -Real.log (density N) - Cancel.A a N ≤ (16/1000)/Real.log N
theorem log_floor {p : ℝ} (hp : 250000 ≤ p) : 122/10 ≤ Real.log p := by
  have h1 : (40/39:ℝ)^488 ≤ p := by
    rw [show (488:ℕ) = 61*8 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(40/39)^61)
      (by norm_num : (40/39:ℝ)^61 ≤ 47/10) 8).trans ((by norm_num : (47/10:ℝ)^8 ≤ 250000).trans hp)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<39/40)
  rw [show (39/40:ℝ)=(40/39)⁻¹ by norm_num,Real.log_inv] at h3
  push_cast at h2
  linarith only [h2,h3]
theorem log_square {p : ℝ} (hp : 250000 ≤ p) : (Real.log p)^2 ≤ 2/100*p := by
  have hp' : 0 < p := by linarith
  have hx : 0 < Real.log p/13 := by linarith [log_floor hp]
  by_contra! h
  have h1 : p ≤ 250000*(Real.log p/13)^2 := by linarith
  have h2 := Real.log_le_log hp' h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log p ≤ 13 := by linarith only [h2,cap_real,Real.log_le_sub_one_of_pos hx]
  nlinarith only [log_floor hp,hp,h3,h]
theorem weighted_prime {a : ℕ → ℝ} (ha : Weights a) {p : ℕ} (hp : p.Prime) :
    a p = Real.log p := by
  rw [ha,ite_eq_left hp.prime.isPrimePow,hp.minFac_eq]
theorem log_offset {κ γ x : ℝ} (hκ : 0 < κ) (hk : Real.log κ = -γ)
    (n : ℕ) (hx : 0 < x) :
    Real.log ((1/(density n / κ))/x) = -Real.log (density n) - Real.log x - γ := by
  have hd := density_pos n
  rw [Real.log_div (by positivity) hx.ne',Real.log_div (by norm_num) (by positivity),
    Real.log_div hd.ne' hκ.ne',Real.log_one,hk]
  ring
theorem lower_offset {x b e : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hl : e ≤ x*Real.log ((1/b)/x)) : e ≤ 1/b-x := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < (1/b)/x)) hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at h
  linarith
theorem upper_offset {x a e : ℝ} (hx : 122/10 ≤ x) (ha : 0 < a)
    (he : |e| ≤ 11/100)
    (hu : x*Real.log ((1/a)/x) ≤ e+16/1000+61/1000/x) :
    1/a-x ≤ e+25/1000 := by
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((1/a)/x)⁻¹)
  rw [Real.log_inv,inv_div] at h1
  have h2 : 61/1000/x ≤ 5/1000 := (div_le_iff₀ hx0).mpr (by linarith)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hx0.le)
    (show 0 ≤ 1/a by positivity)
  have h4 := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1/a by positivity)
  have hh : x * (x/(1/a)-1) * (1/a) = x*(x-1/a) := by field_simp
  rw [hh] at h3
  have h5 : x*(1/a-x) ≤ (e+21/1000)*(1/a) := by
    linarith only [h3,h4,mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1/a by positivity)]
  have he' := abs_le.mp he
  by_contra! h
  have h6 := mul_lt_mul_of_pos_left h (show 0 < x-(e+21/1000) by linarith [he'.2])
  have h8 := mul_nonneg (show 0 ≤ 11/100-e by linarith [he'.2])
    (show 0 ≤ e+11/100 by linarith [he'.1])
  linarith only [h5,h6,h8,hx,he'.2]
end
end Erdos708.ProductClock.Moment
end
