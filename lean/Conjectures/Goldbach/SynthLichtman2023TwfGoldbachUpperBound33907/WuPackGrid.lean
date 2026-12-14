import Mathlib
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackCost

/- Finite upper sums for the prime-pair fourth-step correction.
   All endpoints and costs are natural numbers. The checked sums
   use no floating point evaluation.
   Goldbach-Proofs contributors, Apache-2.0. -/

namespace WuChen.Pack.Grid

inductive Region
  | high
  | low
  | cut
  deriving DecidableEq

def S : ℕ := 10000000
def T : ℕ := 10000000000000
def d : ℕ := 5824490
def D : ℕ := 5824510
def A : ℕ := 2445010
def B : ℕ := 1520010
def C : ℕ := 830490
def V : ℕ := 4998340

def up (a b : ℕ) : ℕ := a / b + 1

def aggregate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => aggregate f n + f n

theorem aggregate_eq (n : ℕ) (f : ℕ → ℕ) :
    aggregate f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [aggregate]
  | succ n ih => rw [aggregate,ih,Finset.sum_range_succ]

def rows : Region → ℕ
  | .cut => 30
  | _ => 34

def cols : Region → ℕ
  | .high => 34
  | .low => 17
  | .cut => 30

def edge (b : Region) (i : ℕ) : ℕ :=
  match b with
  | .cut => 650000*i/30
  | .high => 4970000*i*i/(34*34)
  | .low => 650000+4320000*i*i/(34*34)

def left (b : Region) (r : ℕ) : ℕ :=
  match b with
  | .high => C
  | _ => (d-A-B)*S/(3*S+r)

def right (b : Region) (p : ℕ) : ℕ :=
  match b with
  | .high => min (up (D*S) (5*S+p)) (up ((D-V)*S) (S/2+p))
  | _ => up ((D-V)*S) (S+p)

def line (b : Region) (p r j : ℕ) : ℕ :=
  left b r + (right b p - left b r)*j/(cols b)

def sLo (r z Z : ℕ) : ℕ := max (2*z) (d - up ((3*S+r)*Z) S)
def sHi (p z : ℕ) : ℕ := min (A+B) (D - (3*S+p)*z/S)

def width (s t z c : ℕ) : ℕ :=
  min t (2*B) - 2*max z (s-c)

def angle (s t z c : ℕ) : ℕ :=
  let k := max z (s-c)
  up (S*S*width s t z c) (4*k*(s-k))

def both (p r z Z : ℕ) : ℕ :=
  let s := sLo r z Z
  let t := sHi p z
  angle s t z A + angle s t z B

def cap (b : Region) (p z Z : ℕ) : ℕ :=
  let u := up (2*(4970000-p)) 5
  let a := up ((D-V)*S) z
  match b with
  | .high => min (min u (a-(S/2+p))) (S-C*S/Z)
  | _ => min u (a-(S+p))

def den (b : Region) (p Z h : ℕ) : ℕ :=
  match b with
  | .high => min (S/2+p+5*h/4+418500*S/Z) (4*p+5*h+1674200*S/Z-S)
  | _ => min (3*S/4+3*p/2+9*h/4+5400*S/Z) (6*p+12*h+21500*S/Z)

def fee (b : Region) (p Z h : ℕ) : ℕ :=
  3000 + max (up (527*S*S) (9473*(S+p))) (up (S*S) (den b p Z h) - S*S/(S+p+h))

def panel (b : Region) (p Z h H : ℕ) : ℕ :=
  up ((H-h)*fee b p Z h) (S-H)

def inner (b : Region) (p r z Z : ℕ) : ℕ :=
  match b with
  | .cut => up (S*(r+3000)) (2*S+p)
  | _ =>
    let H := cap b p z Z
    aggregate (fun i => panel b p Z (H*i/16) (H*(i+1)/16)) 16

def bill (b : Region) (p r z Z : ℕ) : ℕ :=
  up (4*(r-p)*(Z-z)*both p r z Z*inner b p r z Z) (100000000*z)

def row (b : Region) (i : ℕ) : ℕ :=
  let p := edge b i
  let r := edge b (i+1)
  aggregate (fun j => bill b p r (line b p r j) (line b p r (j+1))) (cols b)

def total (b : Region) := aggregate (row b) (rows b)

def pass (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => pass f n && f n

theorem pass_of_lt {f : ℕ → Bool} {n i : ℕ} (hp : pass f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pass,Bool.and_eq_true] at hp
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
    · rw [he]; exact hp.2
    · exact ih hp.1 hl

def valid (b : Region) (i : ℕ) : Bool :=
  let p := edge b i
  let r := edge b (i+1)
  decide (p ≤ r ∧ r ≤ 4970000 ∧ 520000 ≤ left b r ∧
    left b r ≤ right b p ∧ right b p ≤ 1165000)

theorem rows_valid (b : Region) : pass (valid b) (rows b) = true := by
  cases b <;> decide +kernel

theorem cut_total : total .cut ≤ 5608046371 := by decide +kernel

theorem low_total : total .low ≤ 7619876763 := by decide +kernel

theorem high_total : total .high ≤ 45624199854 := by decide +kernel

theorem grand_total : total .high + total .low + total .cut ≤ 59000000000 := by
  have h := high_total
  have l := low_total
  have c := cut_total
  omega

end WuChen.Pack.Grid


/- Outward rounding and conversion of the fourth-step grid to real intervals. -/

noncomputable section
namespace WuChen.Pack.Grid

def val (n : ℕ) : ℝ := n / 10000000

theorem val_nonneg (n : ℕ) : 0 ≤ val n := by unfold val; positivity

theorem val_le {m n : ℕ} : val m ≤ val n ↔ m ≤ n := by
  unfold val
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<10000000)]
  exact Nat.cast_le

theorem val_pos {n : ℕ} : 0 < val n ↔ 0 < n := by
  unfold val
  rw [div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<10000000)]
  exact Nat.cast_pos

@[simp] theorem val_S : val S = 1 := by norm_num [val,S]

@[simp] theorem val_add (m n : ℕ) : val (m+n) = val m + val n := by
  simp only [val,Nat.cast_add,add_div]

theorem val_sub {m n : ℕ} (h : n ≤ m) : val (m-n) = val m - val n := by
  simp only [val,Nat.cast_sub h,sub_div]

theorem val_sub_lower (m n : ℕ) : val m - val n ≤ val (m-n) :=
  by rw [sub_le_iff_le_add,← val_add,val_le]; omega

theorem val_sub_upper {n m : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : val m - val n ≤ x) :
    val (m-n) ≤ x := by
  by_cases hl : n ≤ m
  · rwa [val_sub hl]
  simpa only [Nat.sub_eq_zero_of_le (le_of_not_ge hl),val,Nat.cast_zero,zero_div] using hx

@[simp] theorem val_mul (m n : ℕ) : val (m*n) = m * val n := by
  simp only [val,Nat.cast_mul,mul_div_assoc]

@[simp] theorem val_min (m n : ℕ) : val (min m n) = min (val m) (val n) := by
  rcases le_total m n with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (val_le.mpr h)]

@[simp] theorem val_max (m n : ℕ) : val (max m n) = max (val m) (val n) := by
  rcases le_total m n with h|h
  · rw [max_eq_right h,max_eq_right (val_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (val_le.mpr h)]

theorem down_mul (m n : ℕ) : ((m/n : ℕ):ℝ)*n ≤ m := by
  exact_mod_cast Nat.div_mul_le_self m n

theorem up_mul (m : ℕ) {n : ℕ} (hn : 0 < n) : (m:ℝ) ≤ (up m n:ℝ)*n := by
  have hm : m < (m/n+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (by omega)
  unfold up
  exact_mod_cast hm.le

theorem down_frac (m : ℕ) {n : ℕ} (hn : 0 < n) :
    val (m/n) ≤ val m / n := by
  rw [le_div_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)]
  unfold val
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (down_mul _ _) (by norm_num)

theorem up_frac (m : ℕ) {n : ℕ} (hn : 0 < n) :
    val m / n ≤ val (up m n) := by
  rw [div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)]
  unfold val
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (up_mul _ hn) (by norm_num)

theorem down_scaled (m : ℕ) {n : ℕ} (hn : 0 < n) :
    val (m*S/n) ≤ val m / val n := by
  apply (down_frac (m*S) hn).trans
  rw [val_mul,val_S,mul_one]
  unfold val
  rw [div_div_div_cancel_right₀ (by norm_num : (10000000:ℝ) ≠ 0)]

theorem up_scaled (m : ℕ) {n : ℕ} (hn : 0 < n) :
    val m / val n ≤ val (up (m*S) n) := by
  apply le_trans _ (up_frac (m*S) hn)
  rw [val_mul,val_S,mul_one]
  unfold val
  rw [div_div_div_cancel_right₀ (by norm_num : (10000000:ℝ) ≠ 0)]

theorem down_prod (m n : ℕ) : val (m*n/S) ≤ val m * val n := by
  apply (down_frac (m*n) (show 0 < S by decide)).trans
  rw [val_mul,show (S:ℝ) = 10000000 by norm_num [S]]
  unfold val
  exact le_of_eq (by ring)

theorem up_prod (m n : ℕ) : val m * val n ≤ val (up (m*n) S) := by
  apply le_trans _ (up_frac (m*n) (show 0 < S by decide))
  rw [val_mul,show (S:ℝ) = 10000000 by norm_num [S]]
  unfold val
  exact le_of_eq (by ring)

end WuChen.Pack.Grid
end


/- Coverage of the rectangular grid in the transformed coordinates. -/

noncomputable section
namespace WuChen.Pack.Grid

variable {p r z Z i j : ℕ} {b : Region}

structure Box (p r z Z : ℕ) : Prop where
  pr : p ≤ r
  ru : r ≤ 4970000
  zl : 520000 ≤ z
  zz : z ≤ Z
  Zu : Z ≤ 1165000

theorem line_mono (b : Region) (p r : ℕ) : Monotone (line b p r) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)) _

theorem region_cols (b : Region) : 0 < cols b := by cases b <;> decide

theorem region_rows (b : Region) : 0 < rows b := by cases b <;> decide

theorem line_first (b : Region) (p r : ℕ) : line b p r 0 = left b r := by
  simp [line]

theorem row_valid (hi : i < rows b) :
    edge b i ≤ edge b (i+1) ∧ edge b (i+1) ≤ 4970000 ∧
      520000 ≤ left b (edge b (i+1)) ∧
      left b (edge b (i+1)) ≤ right b (edge b i) ∧ right b (edge b i) ≤ 1165000 := by
  have hr := pass_of_lt (rows_valid b) hi
  simpa only [valid,decide_eq_true_eq] using hr

theorem line_last (hi : i < rows b) :
    line b (edge b i) (edge b (i+1)) (cols b) = right b (edge b i) := by
  have hr := (row_valid hi).2.2.2.1
  rw [line,Nat.mul_div_cancel _ (region_cols b)]
  omega

theorem cell_valid (hi : i < rows b) (hj : j < cols b) :
    Box (edge b i) (edge b (i+1)) (line b (edge b i) (edge b (i+1)) j)
      (line b (edge b i) (edge b (i+1)) (j+1)) := by
  obtain ⟨hp,hr,hz,_,hu⟩ := row_valid hi
  have hm := line_mono b (edge b i) (edge b (i+1))
  refine ⟨hp,hr,?_,hm (Nat.le_succ j),?_⟩
  · exact hz.trans ((line_first _ (edge b i) _).symm.le.trans (hm (Nat.zero_le j)))
  · exact (hm (show j+1 ≤ cols b from hj)).trans ((line_last hi).le.trans hu)

theorem Box.lpos (h : Box p r z Z) : 0 < val z :=
  val_pos.mpr (by have := h.zl; omega)

theorem Box.upos (h : Box p r z Z) : 0 < val Z :=
  h.lpos.trans_le (val_le.mpr h.zz)

theorem Box.p_le (h : Box p r z Z) : val p ≤ 497/1000 :=
  (val_le.mpr (h.pr.trans h.ru)).trans (by norm_num [val])

theorem Box.Z_le (h : Box p r z Z) : val Z ≤ 1165/10000 :=
  (val_le.mpr h.Zu).trans (by norm_num [val])

theorem Box.z_le (h : Box p r z Z) : 52/1000 ≤ val z :=
  le_trans (by norm_num [val] : (52:ℝ)/1000 ≤ val 520000) (val_le.mpr h.zl)

theorem locate {n : ℕ} (hn : 0 < n) (u : ℕ → ℝ) {x : ℝ}
    (ha : u 0 ≤ x) (hb : x ≤ u n) : ∃ i < n, u i ≤ x ∧ x ≤ u (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (u n) x with h|h
    · exact ⟨n,Nat.lt_succ_self n,h,hb⟩
    have hx : 0 < n := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at h
      exact h.not_ge ha
    obtain ⟨i,hi,hl,hu⟩ := ih hx h.le
    exact ⟨i,Nat.lt_succ_of_lt hi,hl,hu⟩

theorem locate_line (hi : i < rows b) {w : ℝ}
    (ha : val (left b (edge b (i+1))) ≤ w)
    (hb : w ≤ val (right b (edge b i))) :
    ∃ j < cols b, val (line b (edge b i) (edge b (i+1)) j) ≤ w ∧
      w ≤ val (line b (edge b i) (edge b (i+1)) (j+1)) :=
  locate (region_cols b) (fun k => val (line b (edge b i) (edge b (i+1)) k))
    (by simpa only [line_first] using ha) (by simpa only [line_last hi] using hb)

end WuChen.Pack.Grid
end


/- Coordinate windows for the three portions of the short correction. -/

noncomputable section
namespace WuChen.Pack.Grid

variable {x y z t : ℝ} {p r l L i j : ℕ} {b : Region}

structure Input (x y z : ℝ) : Prop where
  pos : 0 < z
  zy : z ≤ y
  yx : y ≤ x
  xa : x ≤ WuChen.a
  yb : y ≤ WuChen.b
  cube : x+y+3*z ≤ WuChen.D

def Hit (b : Region) (x y z t : ℝ) : Prop :=
  match b with
  | .high => 582885/1000000 ≤ x+y+z+t+3/2*t ∧
      8305/100000 ≤ t ∧ 499835/1000000 ≤ x+y+z+t+z/2
  | .low => 582885/1000000 ≤ x+y+z+t+3/2*t ∧ z ≤ 8305/100000 ∧
      499835/1000000 ≤ x+y+z+t ∧ x+y+3065/1000*z ≤ WuChen.D
  | .cut => z ≤ 8305/100000 ∧ 499835/1000000 ≤ x+y+2*z ∧
      WuChen.D ≤ x+y+3065/1000*z

def uCoord (x y z : ℝ) : ℝ := (WuChen.D-(x+y+3*z))/z
def hCoord (z t : ℝ) : ℝ := (z-t)/z

structure Cover (p r l L : ℕ) (x y z : ℝ) : Prop extends Box p r l L where
  lo : val p ≤ uCoord x y z
  hi : uCoord x y z ≤ val r
  low : val l ≤ z
  top : z ≤ val L

theorem Input.uz (h : Input x y z) : uCoord x y z * z = WuChen.D-(x+y+3*z) :=
  div_mul_cancel₀ _ h.pos.ne'

theorem Input.hz (h : Input x y z) (t : ℝ) : hCoord z t*z = z-t :=
  div_mul_cancel₀ _ h.pos.ne'

theorem Input.z_top (h : Input x y z) : z ≤ 1165/10000 := by
  have hh := h.cube
  unfold WuChen.D at hh
  linarith only [h.zy,h.yx,hh]

theorem Input.u_nonneg (h : Input x y z) : 0 ≤ uCoord x y z :=
  div_nonneg (sub_nonneg.mpr h.cube) h.pos.le

theorem Input.live (h : Input x y z)
    (hh : 582885/1000000 ≤ x+y+z+t+3/2*t) :
    uCoord x y z + 5/2*hCoord z t ≤ 497/1000 := by
  have hs := h.uz
  unfold WuChen.D at hs
  apply le_of_mul_le_mul_right _ h.pos
  rw [add_mul,mul_assoc, h.hz]
  linarith only [hs,h.z_top,hh]

theorem Input.u_window (h : Input x y z) (ht : t ≤ z) (hh : Hit b x y z t) :
    val (Grid.edge b 0) ≤ uCoord x y z ∧ uCoord x y z ≤ val (Grid.edge b (rows b)) := by
  have h0 := h.u_nonneg
  have hg : 0 ≤ hCoord z t := div_nonneg (sub_nonneg.mpr ht) h.pos.le
  cases b with
  | high =>
    norm_num [Grid.edge,rows,val]
    exact ⟨h0,by linarith only [hg,h.live hh.1]⟩
  | low =>
    norm_num [Grid.edge,rows,val]
    constructor
    · rw [uCoord,le_div_iff₀ h.pos]
      linarith only [hh.2.2.2]
    · linarith only [hg,h.live hh.1]
  | cut =>
    norm_num [Grid.edge,rows,val]
    refine ⟨h0,?_⟩
    rw [uCoord,div_le_iff₀ h.pos]
    linarith only [hh.2.2]

theorem Input.left_edge (h : Input x y z) (ht : t ≤ z)
    (hh : Hit b x y z t) (hr : uCoord x y z ≤ val r) : val (left b r) ≤ z := by
  have hsum : x+y ≤ 3965/10000 := by
    have h₁ := h.xa
    have h₂ := h.yb
    unfold WuChen.a at h₁
    unfold WuChen.b at h₂
    linarith
  have hgr := mul_le_mul_of_nonneg_right hr h.pos.le
  have hu := h.uz
  unfold WuChen.D at hu
  have bound : val ((d-A-B)*S/(3*S+r)) ≤ z := by
    have hp : 0 < 3*S+r := by unfold S; omega
    apply (down_scaled _ hp).trans
    rw [div_le_iff₀ (val_pos.mpr hp),val_add,val_mul,val_S]
    rw [show val (d-A-B) = 185947/1000000 by norm_num [d,A,B,val]]
    push_cast
    linarith only [hgr,hu,hsum]
  cases b with
  | high =>
    rw [left]
    have hC : val C = 83049/1000000 := by norm_num [val,C]
    linarith only [hC,hh.2.1,ht]
  | low => exact bound
  | cut => exact bound

theorem Input.right_edge (h : Input x y z) (ht : t ≤ z)
    (hh : Hit b x y z t) (hp : val p ≤ uCoord x y z) : z ≤ val (right b p) := by
  have hgp := mul_le_mul_of_nonneg_right hp h.pos.le
  have hu := h.uz
  unfold WuChen.D at hu
  have hD : val D = 582451/1000000 := by norm_num [D,val]
  have hK : val (D-V) = 82617/1000000 := by norm_num [D,V,val]
  have other (hv : 499835/1000000 ≤ x+y+2*z) : z ≤ val (up ((D-V)*S) (S+p)) := by
    have hm : 0 < S+p := by unfold S; omega
    apply le_trans _ (up_scaled _ hm)
    rw [le_div_iff₀ (val_pos.mpr hm),val_add,val_S]
    linarith only [hgp,hu,hK,hv]
  cases b with
  | high =>
    rw [right,val_min]
    refine le_min ?_ ?_
    · have hm : 0 < 5*S+p := by unfold S; omega
      apply le_trans _ (up_scaled _ hm)
      rw [le_div_iff₀ (val_pos.mpr hm),val_add,val_mul,val_S]
      push_cast
      linarith only [hgp,hu,hD,h.zy,h.yx]
    · have hm : 0 < S/2+p := by unfold S; omega
      apply le_trans _ (up_scaled _ hm)
      rw [le_div_iff₀ (val_pos.mpr hm),val_add,
        show val (S/2) = 1/2 by norm_num [val,S]]
      linarith only [hgp,hu,hK,ht,hh.2.2]
  | low => exact other (by linarith only [hh.2.2.1,ht])
  | cut => exact other hh.2.1

theorem Input.locate (h : Input x y z) (ht : t ≤ z) (hh : Hit b x y z t) :
    ∃ i < rows b, ∃ j < cols b,
      Cover (edge b i) (edge b (i+1)) (line b (edge b i) (edge b (i+1)) j)
        (line b (edge b i) (edge b (i+1)) (j+1)) x y z := by
  obtain ⟨ha,hb⟩ := h.u_window ht hh
  obtain ⟨i,hi,hu,hv⟩ := Grid.locate (region_rows b) (fun i => val (edge b i)) ha hb
  obtain ⟨j,hj,hl,hL⟩ := locate_line hi (h.left_edge ht hh hv) (h.right_edge ht hh hu)
  exact ⟨i,hi,j,hj,cell_valid hi hj,hu,hv,hl,hL⟩

theorem Cover.s_lower (h : Cover p r l L x y z) (ht : Input x y z) :
    val (sLo r l L) ≤ x+y := by
  have hd := ht.uz
  unfold WuChen.D at hd
  have h₁ := mul_le_mul_of_nonneg_right h.hi ht.pos.le
  have h₂ := mul_le_mul_of_nonneg_left h.top
    (show 0 ≤ val (3*S+r) from val_nonneg _)
  have h₃ := up_prod (3*S+r) L
  rw [val_add,val_mul,val_S] at h₂ h₃
  push_cast at h₂ h₃
  rw [sLo,val_max,val_mul]
  refine max_le ?_ (val_sub_upper (by linarith only [ht.pos,ht.zy,ht.yx]) ?_)
  · push_cast
    linarith only [h.low,ht.zy,ht.yx]
  rw [show val d = 582449/1000000 by norm_num [d,val]]
  linarith only [hd,h₁,h₂,h₃]

theorem Cover.s_upper (h : Cover p r l L x y z) (ht : Input x y z) :
    x+y ≤ val (sHi p l) := by
  have hd := ht.uz
  unfold WuChen.D at hd
  have h₁ := mul_le_mul_of_nonneg_right h.lo ht.pos.le
  have h₂ := mul_le_mul_of_nonneg_left h.low (val_nonneg (3*S+p))
  have h₃ := down_prod (3*S+p) l
  rw [val_add,val_mul,val_S] at h₂ h₃
  push_cast at h₂ h₃
  rw [sHi,val_min]
  refine le_min ?_ (le_trans ?_ (val_sub_lower _ _))
  · have hA := ht.xa
    have hB := ht.yb
    unfold WuChen.a at hA
    unfold WuChen.b at hB
    norm_num [val,A,B]
    linarith
  rw [show val D = 582451/1000000 by norm_num [D,val]]
  linarith only [hd,h₁,h₂,h₃]

theorem Cover.h_cap (h : Cover p r l L x y z) (ht : Input x y z)
    (hh : Hit b x y z t) (hne : b ≠ .cut) (hle : t ≤ z) :
    hCoord z t ≤ val (cap b p l L) := by
  have hg : 0 ≤ hCoord z t := div_nonneg (sub_nonneg.mpr hle) ht.pos.le
  have hm : 0 < l := val_pos.mp h.toBox.lpos
  have hM : 0 < L := val_pos.mp h.toBox.upos
  have h₀ := ht.uz
  unfold WuChen.D at h₀
  have hb : val (D-V) = 82617/1000000 := by norm_num [D,V,val]
  have hp := mul_le_mul_of_nonneg_right h.lo ht.pos.le
  have hcp : hCoord z t ≤ val (up (2*(4970000-p)) 5) := by
    have hhard : 582885/1000000 ≤ x+y+z+t+3/2*t := by
      cases b with
      | high => exact hh.1
      | low => exact hh.1
      | cut => contradiction
    apply le_trans _ (up_frac _ (show (0:ℕ)<5 by decide))
    rw [val_mul,val_sub (h.pr.trans h.ru)]
    rw [show val 4970000 = 497/1000 by norm_num [val]]
    push_cast
    linarith only [ht.live hhard,h.lo]
  have hlt (s : ℝ) (hs : 0 ≤ s) (hw : 499835/1000000 ≤ x+y+(3-s)*z-(z-t)) :
      hCoord z t + (s+val p) ≤ val (up ((D-V)*S) l) := by
    apply le_trans _ (up_scaled _ hm)
    rw [le_div_iff₀ h.toBox.lpos,hb]
    apply (mul_le_mul_of_nonneg_left h.low
      (show 0 ≤ hCoord z t + (s+val p) by exact add_nonneg hg (add_nonneg hs (val_nonneg _)))).trans
    linarith only [ht.hz t,hp,h₀,hw]
  cases b with
  | high =>
    simp only [cap,val_min]
    refine le_min (le_min hcp (le_trans ?_ (val_sub_lower _ _)))
      (le_trans ?_ (val_sub_lower _ _))
    · rw [val_add,show val (S/2) = 1/2 by norm_num [val,S]]
      exact le_sub_iff_add_le.mpr (hlt (1/2) (by norm_num) (by linarith only [hh.2.2]))
    rw [val_S,le_sub_iff_add_le]
    apply le_trans (add_le_add_right (down_scaled C hM) _)
    have hc : val C = 83049/1000000 := by norm_num [val,C]
    rw [hc]
    have hdiv := div_le_div_of_nonneg_left
      (show 0 ≤ (83049:ℝ)/1000000 by norm_num) ht.pos h.top
    apply le_trans (add_le_add_right hdiv _)
    rw [hCoord,← add_div,div_le_iff₀ ht.pos]
    linarith only [hh.2.1]
  | low =>
    simp only [cap,val_min]
    refine le_min hcp (le_trans ?_ (val_sub_lower _ _))
    rw [val_add,val_S]
    exact le_sub_iff_add_le.mpr (hlt 1 zero_le_one (by linarith only [hh.2.2.1]))
  | cut => contradiction

def ordinate (s l c : ℕ) : ℕ := max l (s-c)

def upperY (s : ℕ) : ℕ := min s (2*B)

theorem Cover.y_window (h : Cover p r l L x y z) (ht : Input x y z)
    {c : ℕ} (hc : x ≤ val c) :
    val (ordinate (sLo r l L) l c) ≤ y ∧ y ≤ val (upperY (sHi p l))/2 := by
  have hy : 0 ≤ y := ht.pos.le.trans ht.zy
  constructor
  · rw [ordinate,val_max]
    exact max_le (h.low.trans ht.zy) (val_sub_upper hy (by linarith only [hc,h.s_lower ht]))
  · rw [upperY,val_min,le_div_iff₀ (by norm_num : (0:ℝ)<2),val_mul]
    refine le_min (by linarith only [h.s_upper ht,ht.yx]) ?_
    have hb := ht.yb
    unfold WuChen.b at hb
    norm_num [val,B]
    linarith only [hb]

theorem Cover.x_window (h : Cover p r l L x y z) (ht : Input x y z) :
    WuChen.D-(3+val r)*z-y ≤ x ∧ x ≤ WuChen.D-(3+val p)*z-y := by
  have hl := mul_le_mul_of_nonneg_right h.lo ht.pos.le
  have hu := mul_le_mul_of_nonneg_right h.hi ht.pos.le
  constructor <;> linarith only [hl,hu,ht.uz]

theorem ordinate_bounds (h : Box p r l L) {c : ℕ} (hc : 0 < c) :
    0 < ordinate (sLo r l L) l c ∧ ordinate (sLo r l L) l c < sLo r l L := by
  have hl : 0 < l := val_pos.mp h.lpos
  unfold ordinate sLo
  omega

theorem Cover.xy_floor (h : Cover p r l L x y z) (ht : Input x y z)
    {c : ℕ} (hc : x ≤ val c) :
    val (ordinate (sLo r l L) l c) *
      (val (sLo r l L) - val (ordinate (sLo r l L) l c)) ≤ x*y := by
  let k := val (ordinate (sLo r l L) l c)
  have hk : 0 ≤ k := val_nonneg _
  have hky : k ≤ y := (h.y_window ht hc).1
  have hxy := mul_nonneg (sub_nonneg.mpr (hky.trans ht.yx)) (sub_nonneg.mpr hky)
  have hs := mul_le_mul_of_nonneg_left (h.s_lower ht) hk
  change k * (val (sLo r l L) - k) ≤ x*y
  linarith only [hxy,hs]

def angleDen (s l c : ℕ) : ℝ :=
  val (ordinate s l c) * (val s - val (ordinate s l c))

theorem denominator_pos (h : Box p r l L) {c : ℕ} (hc : 0 < c) :
    0 < angleDen (sLo r l L) l c := by
  obtain ⟨hk,hks⟩ := ordinate_bounds h hc
  exact mul_pos (val_pos.mpr hk) (sub_pos.mpr (lt_of_not_ge
    (fun hn => (not_le_of_gt hks) (val_le.mp hn))))

theorem width_estimate (s t l c : ℕ) :
    val (upperY t)/2 - val (ordinate s l c) ≤ val (width s t l c)/2 := by
  have h := val_sub_lower (upperY t) (2*ordinate s l c)
  rw [val_mul] at h
  push_cast at h
  change _ ≤ val (upperY t - 2*ordinate s l c)/2
  linarith only [h]

theorem angle_estimate (h : Box p r l L) {c : ℕ} (hc : 0 < c) :
    val (width (sLo r l L) (sHi p l) l c) ≤
      4 * angleDen (sLo r l L) l c * val (angle (sLo r l L) (sHi p l) l c) := by
  let s := sLo r l L
  let t := sHi p l
  let k := ordinate s l c
  obtain ⟨hp,hs⟩ := ordinate_bounds h hc
  have hm : 0 < 4*k*(s-k) := Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.sub_pos_of_lt hs)
  have ha := up_mul (S*S*width s t l c) hm
  change ((S*S*width s t l c : ℕ):ℝ) ≤ (angle s t l c : ℝ)*((4*k*(s-k) : ℕ):ℝ) at ha
  have he : k ≤ s := hs.le
  push_cast [Nat.cast_sub he] at ha
  change val (width s t l c) ≤ 4*(val k*(val s - val k))*val (angle s t l c)
  unfold val
  rw [show (S:ℝ) = 10000000 by norm_num [S]] at ha
  linarith only [ha]

theorem bill_estimate (h : Box p r l L) (b : Region) :
    4*(val r-val p)*(val L-val l)*val (both p r l L)*val (inner b p r l L) / val l ≤
      (bill b p r l L : ℝ)/T := by
  have hm : 0 < 100000000*l := Nat.mul_pos (by decide) (val_pos.mp h.lpos)
  have ha := up_mul (4*(r-p)*(L-l)*both p r l L*inner b p r l L) hm
  change ((4*(r-p)*(L-l)*both p r l L*inner b p r l L : ℕ):ℝ)
    ≤ (bill b p r l L : ℝ)*((100000000*l : ℕ):ℝ) at ha
  push_cast [Nat.cast_sub h.pr,Nat.cast_sub h.zz] at ha
  rw [div_le_iff₀ h.lpos]
  unfold val
  rw [show (T:ℝ) = 10000000000000 by norm_num [T]]
  linarith only [ha]

end WuChen.Pack.Grid
end
