import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.WindowLists
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerWindows
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AngularTaylor

section PartSimdAxes

namespace Tri.Price

open LayerBox Simd Finset

def Box.kAt (b : Box) (t : Bool) := if t then b.k₁ else b.k₀
def Box.pAt (b : Box) (t : Bool) := if t then b.p₁ else b.p₀
def Box.uAt (b : Box) (t : Bool) := if t then b.row.hi else b.row.lo
def Box.jAt (b : Box) (t : Bool) := if t then b.j+1 else b.j
def Box.rem (b : Box) (k p : Bool) := budget - b.kAt k - b.pAt p
def Box.pNum (b : Box) (i : Vertex) := b.coords * b.pAt i.2.1
def Box.zNum (b : Box) (i : Vertex) := 120*b.n * (b.rem i.1 i.2.1 * b.uAt i.2.2.1)
def Box.kNum (b : Box) (i : Vertex) :=
  if b.row.stage = 0 then budget*b.coords - b.pNum i - 3*b.zNum i
  else b.coords * b.kAt i.1
def Box.wNum (b : Box) (i : Vertex) :=
  if b.late then b.rem i.1 i.2.1 * b.later (b.uAt i.2.2.1) (b.jAt i.2.2.2) else 0
def Box.uWt (b : Box) (t : Bool) := if t then b.row.center else 65536 - b.row.center
def Box.vWt (b : Box) (t : Bool) := if t then b.vNumer else b.vDen - b.vNumer
def Box.wt (b : Box) (i : Vertex) := b.uWt i.2.2.1 * b.vWt i.2.2.2

private def addr (k p : Bool) := k.toNat + 3*p.toNat
private def tab (r : ℕ) (f : Bool → Bool → ℕ) :=
  plane r (f false false) (f true false) (f false true) (f true true)
private def rev (r : ℕ) (f : Bool → Bool → ℕ) :=
  plane r (f true true) (f false true) (f true false) (f false false)

private theorem plane_eq (r a b c d : ℕ) :
    plane r a b c d = a + b*(2^width)^r + (c+d*(2^width)^r)*(2^width)^(3*r) := by
  change a + (b <<< (width*r)) + ((c + (d <<< (width*r))) <<< (width*(3*r))) = _
  simp only [Nat.shiftLeft_eq,pow_mul]

private theorem tab_eq (r : ℕ) (f : Bool → Bool → ℕ) :
    tab r f = ∑ k : Bool, ∑ p : Bool, f k p * (2^width)^(r * addr k p) := by
  simp only [tab,plane_eq,Fintype.sum_bool,addr,Bool.toNat_true,Bool.toNat_false,
    mul_add,mul_zero,mul_one,pow_zero,pow_add]
  rw [show 3*r = r*3 from mul_comm _ _]
  ring

private theorem rev_eq (r : ℕ) (f : Bool → Bool → ℕ) :
    rev r f = ∑ k : Bool, ∑ p : Bool, f k p * (2^width)^(r * (4-addr k p)) := by
  simp only [rev,plane_eq,Fintype.sum_bool,addr,Bool.toNat_true,Bool.toNat_false]
  norm_num only
  rw [show r*4 = r+3*r by omega, show r*3 = 3*r from mul_comm _ _,pow_add]
  ring

private theorem tabs (f g : Bool → Bool → ℕ) :
    tab 1 f * tab 9 g =
    vec (fun i => f i.1 i.2.1 * g i.2.2.1 i.2.2.2) := by
  rw [tab_eq,tab_eq]
  simp only [vec,pack,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have he : address (k,p,u,v) = 1*addr k p + 9*addr u v := by
    simp only [address,addr]
    ring
  rw [he,pow_add]
  ring

theorem frame_weights (b : Box) (r : ℕ) :
    b.weights r = weights width 40 r univ address b.wt := by
  change rev r (fun _ _ => 1) * rev (9*r) (fun u v => b.uWt u * b.vWt v) = _
  rw [rev_eq,rev_eq]
  simp only [weights,pack,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have he : 40-address (k,p,u,v) = (4-addr k p) + 9*(4-addr u v) := by
    cases k <;> cases p <;> cases u <;> cases v <;> decide
  rw [he,mul_add,show r*(9*(4-addr u v)) = 9*r*(4-addr u v) by ring,pow_add]
  simp only [Box.wt,one_mul]
  ring

theorem frame_p (b : Box) : (frame b).p = vec b.pNum := by
  change b.coords * (tab 1 (fun _ p => b.pAt p) * tab 9 (fun _ _ => 1)) = _
  rw [tabs,mul_vec]
  simp only [mul_one]
  rfl

theorem frame_z (b : Box) : (frame b).z = vec b.zNum := by
  change 120*b.n * (tab 1 b.rem * tab 9 (fun u _ => b.uAt u)) = _
  rw [tabs,mul_vec]
  rfl

theorem frame_w (b : Box) : (frame b).w = vec b.wNum := by
  change (if b.late then tab 1 b.rem *
    tab 9 (fun u v => b.later (b.uAt u) (b.jAt v)) else 0) = _
  rw [tabs]
  split
  next h => simp only [Box.wNum,vec,pack,h,ite_true]
  next h => simp [Box.wNum,vec,pack,h]

theorem frame_k (b : Box) (hp : ∀ i, b.pNum i ≤ budget*b.coords)
    (hz : ∀ i, 3*b.zNum i ≤ budget*b.coords - b.pNum i) :
    (frame b).k = vec b.kNum := by
  change b.kDir (frame b).p (frame b).z = _
  rw [Box.kDir,frame_p,frame_z]
  simp only [Nat.beq_eq_true_eq]
  split
  next h =>
    rw [fill_vec,sub_vec hp,mul_vec,sub_vec hz]
    exact congrArg vec (funext fun i => by simp [Box.kNum,h])
  next h =>
    change b.coords * (tab 1 (fun k _ => b.kAt k) * tab 9 (fun _ _ => 1)) = _
    rw [tabs,mul_vec]
    exact congrArg vec (funext fun i => by simp [Box.kNum,h])

end Tri.Price

end PartSimdAxes

section PartSimdBox

namespace Tri.Price

open LayerBox Simd

structure Valid (b : Box) : Prop where
  den : 0 < b.row.den
  denMax : b.row.den ≤ 2000
  nMax : b.n ≤ 64
  bin : b.j < b.n
  ordU : b.row.lo ≤ b.row.hi
  hi : 3*b.row.hi ≤ b.row.den
  ordK : b.k₀ ≤ b.k₁
  k : 8*b.k₁ ≤ scale
  ordP : b.p₀ ≤ b.p₁
  kp : b.p₁ + b.k₁ ≤ budget
  safety : b.row.stage = 0 →
    8*((budget-b.p₀)*(b.row.den-3*b.row.lo)+3*b.k₁*b.row.lo) ≤ scale*b.row.den

namespace Valid

variable {b : Box} (h : Valid b)
include h

theorem npos : 0 < b.n := Nat.zero_lt_of_lt h.bin

theorem insideU (a : Bool) : b.row.lo ≤ b.uAt a ∧ 3*b.uAt a ≤ b.row.den := by
  have := h.ordU
  have := h.hi
  unfold Box.uAt
  split <;> omega

theorem insideJ (a : Bool) : b.jAt a ≤ b.n := by
  have := h.bin
  unfold Box.jAt
  split <;> omega

theorem insideKP (a c : Bool) :
    b.p₀ ≤ b.pAt c ∧ b.pAt c + b.kAt a ≤ budget ∧ b.kAt a ≤ b.k₁ := by
  have := h.ordP
  have := h.ordK
  have := h.kp
  unfold Box.pAt Box.kAt
  split_ifs <;> omega

theorem rem_at (a c : Bool) :
    b.rem a c + b.kAt a + b.pAt c = budget := by
  have := h.insideKP a c
  unfold Box.rem
  omega

theorem pos : 0 < b.scale := by
  have := h.den
  have := h.npos
  unfold Box.scale scale
  positivity

theorem size : b.scale ≤ 2^60 := by
  unfold Box.scale
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.denMax) h.nMax).trans (by decide)

omit h in
theorem dvd : 168 ∣ b.scale := by
  unfold Box.scale
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _

theorem p_le (i : Vertex) : b.pNum i ≤ budget*b.coords := by
  have hp := (h.insideKP i.1 i.2.1).2.1
  rw [Box.pNum,mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem z_le (i : Vertex) : 3*b.zNum i ≤ budget*b.coords - b.pNum i := by
  let a := i.1
  let c := i.2.1
  have hr : b.rem a c + b.pAt c ≤ budget := by have := h.rem_at a c; omega
  have hu := (h.insideU i.2.2.1).2
  have hf : 3*b.zNum i = b.rem a c * (3*b.uAt i.2.2.1) * (120*b.n) := by
    unfold a c Box.zNum
    ring
  have hp : b.pNum i = b.pAt c * b.row.den * (120*b.n) := by
    unfold c Box.pNum Box.coords
    ring
  have hh := Nat.mul_le_mul_right (120*b.n) (Nat.mul_le_mul_right b.row.den hr)
  rw [hf,hp]
  apply Nat.le_sub_of_add_le
  calc
    _ ≤ b.rem a c * b.row.den * (120*b.n) + b.pAt c*b.row.den*(120*b.n) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)) _
    _ = (b.rem a c + b.pAt c) * b.row.den * (120*b.n) := by ring
    _ ≤ budget*b.row.den*(120*b.n) := hh
    _ = _ := by unfold Box.coords; ring

omit h in
theorem scale_eq (b : Box) : b.scale = scale*b.coords := by
  unfold Box.scale Box.coords
  ring

private theorem k_boundary (i : Vertex) (h₀ : b.row.stage = 0) :
    8*b.kNum i ≤ b.scale := by
  let k := b.kAt i.1
  let p := b.pAt i.2.1
  let u := b.uAt i.2.2.1
  let l := b.row.lo
  let r := b.rem i.1 i.2.1
  have hu : l ≤ u ∧ 3*u ≤ b.row.den := h.insideU i.2.2.1
  have hk : p+k ≤ budget ∧ k ≤ b.k₁ := (h.insideKP i.1 i.2.1).2
  have hp : b.p₀ ≤ p := (h.insideKP i.1 i.2.1).1
  have hr : r + k + p = budget := h.rem_at i.1 i.2.1
  have hu' : 3*l ≤ b.row.den := by omega
  have h₁ : r + k ≤ budget-b.p₀ := by omega
  have a := Nat.mul_le_mul_right (b.row.den-3*l) h₁
  have d := Nat.mul_le_mul_right l (Nat.mul_le_mul_left 3 hk.2)
  have e := Nat.mul_le_mul_left r (Nat.mul_le_mul_left 3 hu.1)
  have g : (r+k)*b.row.den ≤
      ((budget-b.p₀)*(b.row.den-3*l)+3*b.k₁*l) + r*(3*u) := by
    calc
      _ = (r+k)*(b.row.den-3*l) + 3*k*l + r*(3*l) := by
        rw [show (r+k)*(b.row.den-3*l) =
          (r+k)*b.row.den-(r+k)*(3*l) by rw [Nat.mul_sub]]
        have := Nat.mul_le_mul_left (r+k) hu'
        rw [add_assoc,show 3*k*l+r*(3*l)=(r+k)*(3*l) by ring,Nat.sub_add_cancel this]
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add a d) e
  have hs : 8*((r+k)*b.row.den) ≤ scale*b.row.den + 8*(r*(3*u)) := by
    have hg := Nat.mul_le_mul_left 8 g
    rw [mul_add] at hg
    exact hg.trans (Nat.add_le_add_right (h.safety h₀) _)
  have hs' := Nat.mul_le_mul_right (120*b.n) hs
  have h₂ : b.kNum i + 3*b.zNum i + b.pNum i = budget*b.coords := by
    rw [Box.kNum,ite_eq_left h₀,Nat.sub_add_cancel (h.z_le i),Nat.sub_add_cancel (h.p_le i)]
  have ff : b.kNum i + 3*b.zNum i = (r+k)*b.row.den*(120*b.n) := by
    have f : (r+k)*b.row.den*(120*b.n) + b.pNum i = budget*b.coords := by
      rw [← hr]
      change _ + b.coords*p = _
      unfold Box.coords
      ring
    omega
  have hz : r*(3*u)*(120*b.n) = 3*b.zNum i := by unfold r u Box.zNum; ring
  have hsc : scale*b.row.den*(120*b.n) = b.scale := by unfold Box.scale; ring
  rw [add_mul (scale*b.row.den),mul_assoc 8,mul_assoc 8,← ff,hz,hsc] at hs'
  omega

theorem k_le (i : Vertex) : 8*b.kNum i ≤ b.scale := by
  by_cases h₀ : b.row.stage = 0
  · exact h.k_boundary i h₀
  rw [Box.kNum,ite_eq_right h₀,scale_eq b,mul_comm b.coords,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (h.insideKP i.1 i.2.1).2.2).trans h.k)

omit h in
theorem k_dvd (i : Vertex) : 3 ∣ b.kNum i := by
  have hc : 3 ∣ b.coords := by
    unfold Box.coords
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  unfold Box.kNum
  split
  · exact Nat.dvd_sub (Nat.dvd_sub (dvd_mul_of_dvd_right hc _)
      (dvd_mul_of_dvd_left hc _)) (dvd_mul_right _ _)
  · exact dvd_mul_of_dvd_left hc _

omit h in
theorem p_dvd (i : Vertex) : 2 ∣ b.pNum i := by
  unfold Box.pNum Box.coords
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _

end Valid
end Tri.Price

end PartSimdBox

section PartSimdWindow

namespace Tri.Price

open LayerBox Simd

namespace Box

theorem corner_k (b : Box) (i : Vertex) :
    (corner b.lo b.hi i).k = (b.kAt i.1 : ℝ)/Tri.Price.scale := by
  simp only [corner,lo,hi,kAt]
  split <;> rfl

theorem corner_p (b : Box) (i : Vertex) :
    (corner b.lo b.hi i).p = (b.pAt i.2.1 : ℝ)/Tri.Price.scale := by
  simp only [corner,lo,hi,pAt]
  split <;> rfl

theorem corner_u (b : Box) (i : Vertex) :
    (corner b.lo b.hi i).u = (b.uAt i.2.2.1 : ℝ)/b.row.den := by
  simp only [corner,lo,hi,uAt]
  split <;> rfl

theorem corner_v (b : Box) (i : Vertex) :
    (corner b.lo b.hi i).v = (b.jAt i.2.2.2 : ℝ)/b.n := by
  simp only [corner,lo,hi,jAt]
  split <;> simp

end Box

namespace Valid

variable {b : Box} (h : Valid b)
include h

theorem p_size (i : Vertex) : b.pNum i ≤ b.scale := by
  rw [scale_eq]
  exact (h.p_le i).trans (Nat.mul_le_mul_right _ (by decide))

theorem z_size (i : Vertex) : b.zNum i ≤ b.scale := by
  have hbudget : budget*b.coords ≤ scale*b.coords := Nat.mul_le_mul_right _ (by decide)
  have := h.z_le i
  rw [scale_eq]
  omega

theorem later_le (i : Vertex) :
    b.later (b.uAt i.2.2.1) (b.jAt i.2.2.2) ≤ b.coords := by
  let u := b.uAt i.2.2.1
  let j := b.jAt i.2.2.2
  have hu : 3*u ≤ b.row.den := (h.insideU _).2
  have hj : j ≤ b.n := h.insideJ _
  have htop : b.laterTop u ≤ 120*b.row.den := by
    unfold Box.laterTop
    split <;> omega
  have hbot : (if b.row.stage == 1 then 30 else 24)*(b.row.den-u) ≤ 120*b.row.den := by
    split <;> omega
  exact (Nat.add_le_add (Nat.mul_le_mul_right (b.n-j) hbot) (Nat.mul_le_mul_right j htop)).trans
    (by rw [← mul_add,Nat.sub_add_cancel hj]; exact le_rfl)

theorem w_size (i : Vertex) : b.wNum i ≤ b.scale := by
  have hrem : b.rem i.1 i.2.1 ≤ scale := by
    have := h.rem_at i.1 i.2.1
    exact le_trans (by omega : b.rem i.1 i.2.1 ≤ budget) (by decide)
  rw [scale_eq]
  unfold Box.wNum
  split
  · exact Nat.mul_le_mul hrem (h.later_le i)
  · exact Nat.zero_le _

theorem rem_real (i : Vertex) :
    (b.rem i.1 i.2.1:ℝ)/scale = level (corner b.lo b.hi i) - (corner b.lo b.hi i).p := by
  have hr : (b.rem i.1 i.2.1:ℝ) + b.kAt i.1 + b.pAt i.2.1 = budget := by
    exact_mod_cast h.rem_at i.1 i.2.1
  rw [level,b.corner_k,b.corner_p]
  norm_num only [budget,scale,Nat.cast_ofNat] at hr ⊢
  linarith

theorem p_real (i : Vertex) :
    (b.pNum i : ℝ)/b.scale = (corner b.lo b.hi i).p := by
  have hC : 0 < (b.coords : ℝ) := by
    have := h.den
    have := h.npos
    unfold Box.coords
    positivity
  rw [scale_eq, Box.pNum,b.corner_p]
  push_cast
  rw [mul_comm (b.coords:ℝ),mul_div_mul_right _ _ hC.ne']

theorem z_real (i : Vertex) :
    (b.zNum i : ℝ)/b.scale = third (corner b.lo b.hi i) := by
  have hd : 0 < (b.row.den:ℝ) := by exact_mod_cast h.den
  have hn : 0 < (b.n:ℝ) := by exact_mod_cast h.npos
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  rw [third,← h.rem_real,b.corner_u,Box.zNum,Box.scale]
  push_cast
  field_simp

theorem k_real (i : Vertex) :
    (b.kNum i : ℝ)/b.scale = 5/8 - b.L (corner b.lo b.hi i) := by
  unfold Box.kNum Box.L
  split
  · rw [LayerBox.safety,← h.z_real,← h.p_real,Nat.cast_sub (h.z_le i), Nat.cast_sub (h.p_le i),
      Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,sub_div,sub_div]
    have hC : 0 < (b.coords:ℝ) := by
      have := h.den
      have := h.npos
      unfold Box.coords
      positivity
    have hbudget : (budget:ℝ)*b.coords/b.scale = 5/8 := by
      rw [scale_eq,Nat.cast_mul,mul_div_mul_right _ _ hC.ne']
      norm_num [budget,scale]
    rw [hbudget]
    ring
  · have hC : 0 < (b.coords:ℝ) := by
      have := h.den
      have := h.npos
      unfold Box.coords
      positivity
    rw [level,b.corner_k,scale_eq,Nat.cast_mul,Nat.cast_mul,mul_comm (b.coords:ℝ),
      mul_div_mul_right _ _ hC.ne']
    ring

theorem w_real (i : Vertex) :
    (b.wNum i:ℝ)/b.scale = b.W (corner b.lo b.hi i) := by
  have hd : 0 < (b.row.den:ℝ) := by exact_mod_cast h.den
  have hn : 0 < (b.n:ℝ) := by exact_mod_cast h.npos
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hu : b.uAt i.2.2.1 ≤ b.row.den := by have := h.insideU i.2.2.1; omega
  have hj := h.insideJ i.2.2.2
  simp only [Box.wNum,Box.late,Box.later,Box.laterTop,Box.W,third,← h.rem_real,
    Box.corner_v,Box.corner_u,Bool.or_eq_true,Nat.beq_eq_true_eq,decide_eq_true_eq]
  rw [Box.scale]
  by_cases h₁ : b.row.stage = 1
  · simp only [h₁,ite_true,true_or,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,edge,
      Nat.cast_sub hu,Nat.cast_sub hj]
    field_simp
    ring
  by_cases h₂ : b.row.stage = 2
  · have hne : (2:ℕ) ≠ 1 := by decide
    simp only [h₂,hne,ite_true,ite_false,false_or]
    split <;> simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,edge,
      Nat.cast_sub hu,Nat.cast_sub hj] <;> field_simp <;> ring
  · simp [h₁,h₂]

theorem input : WindowInput (frame b) b.lo b.hi b.L b.W :=
  ⟨h.pos,h.size,dvd,
    ⟨b.kNum,frame_k b h.p_le h.z_le,fun i => ⟨k_dvd i,h.k_le i,h.k_real i⟩⟩,
    ⟨b.pNum,frame_p b,fun i => ⟨p_dvd i,h.p_size i,h.p_real i⟩⟩,
    ⟨b.zNum,frame_z b,fun i => ⟨h.z_size i,h.z_real i⟩⟩,
    ⟨b.wNum,frame_w b,fun i => ⟨h.w_size i,h.w_real i⟩⟩⟩

end Valid
end Tri.Price

end PartSimdWindow

section PartSimdFetch

namespace Tri.Simd

open Finset

variable {ι κ : Type*} {b : ℕ} {I : Finset ι} {e x : ι → ℕ}

theorem fetch_eq (b t X : ℕ) : fetch b t X = X / (2^b)^t % 2^b := by
  change (X >>> (b*t)) &&& ((1:ℕ) <<< b - 1) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul]

/-- Recover a coefficient when the sum of all coefficients fits one radix digit. -/
theorem fetch_pack (t : ℕ) (h : (∑ i ∈ I, x i) < 2^b) :
    fetch b t (pack b I e x) = ∑ i ∈ I, if e i = t then x i else 0 := by
  let B := 2^b
  have hp : 0 < B := by unfold B; positivity
  let l (i : ι) := if e i < t then x i * B^(e i) else 0
  let m (i : ι) := if e i = t then x i else 0
  let r (i : ι) := if t < e i then x i * B^(e i - (t+1)) else 0
  have splitAt (i : ι) :
      x i * B^(e i) = l i + B^t * (m i + B*r i) := by
    rcases lt_trichotomy (e i) t with hl|hm|hr
    · simp [l,m,r,hl,hl.ne,hl.not_gt]
    · simp [l,m,r,hm,mul_comm]
    · simp only [l,m,r,ite_eq_right hr.not_gt,ite_eq_right hr.ne',ite_eq_left hr,zero_add]
      calc x i * B^(e i) = x i * B^(t + (1 + (e i - (t+1)))) :=
             congrArg (fun a => x i * B^a) (by omega)
           _ = _ := by rw [pow_add,pow_add,pow_one]; ring
  have hs : pack b I e x =
      (∑ i ∈ I, l i) + B^t *((∑ i ∈ I, m i) + B*(∑ i ∈ I, r i)) := by
    rw [mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => splitAt i
  have hlo : (∑ i ∈ I, l i) < B^t := by
    by_cases ht : t = 0
    · simp [l,ht]
    calc
      (∑ i ∈ I, l i) ≤ ∑ i ∈ I, x i * B^(t-1) := by
        refine sum_le_sum fun i _ => ?_
        unfold l
        split
        next h₁ => exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
        next => exact Nat.zero_le _
      _ = (∑ i ∈ I, x i) * B^(t-1) := (sum_mul _ _ _).symm
      _ < B * B^(t-1) := Nat.mul_lt_mul_of_pos_right h (pow_pos hp _)
      _ = B^t := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hmid : (∑ i ∈ I, m i) < B := by
    refine lt_of_le_of_lt (sum_le_sum (s:=I) (g:=x) ?_) h
    intro i _
    unfold m
    split <;> omega
  rw [fetch_eq,hs,Nat.add_mul_div_left _ _ (pow_pos hp _),Nat.div_eq_of_lt hlo,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hmid]

theorem pack_product (b : ℕ) (I : Finset ι) (e x : ι → ℕ)
    (J : Finset κ) (d y : κ → ℕ) :
    pack b I e x * pack b J d y =
      pack b (I ×ˢ J) (fun p => e p.1 + d p.2) (fun p => x p.1 * y p.2) := by
  rw [pack,pack,pack,sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [pow_add]
  ring

end Tri.Simd

end PartSimdFetch

section PartSimdMoment

namespace Tri.Simd
open Finset

variable {ι : Type*} {b h : ℕ} {I : Finset ι} {e x w : ι → ℕ}

theorem first_pack (he : Layout h I e)
    (hx : (∑ i ∈ I, x i) * (∑ i ∈ I, w i) < 2^b) :
    firstMoment b h (pack b I e x) (weights b h 1 I e w) = ∑ i ∈ I, w i * x i := by
  classical
  change fetch b h (pack b I e x * pack b I (fun i => 1*(h-e i)) w) = _
  rw [pack_product,fetch_pack]
  · rw [sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem i hi]
    · have := he.bound i hi
      simp [Nat.add_sub_of_le this,mul_comm]
    · intro j hj hji
      have hij : e i ≠ e j := fun h => hji (he.injOn hj hi h.symm)
      have := he.bound j hj
      dsimp only
      exact ite_eq_right (by omega)
  · rw [sum_product]
    simp only [← mul_sum,← sum_mul]
    exact hx

theorem second_pack (he : Layout h I e)
    (hx : (∑ i ∈ I, x i)^2 * (∑ i ∈ I, w i) < 2^b) :
    secondMoment b h (pack b I e x) (weights b h 2 I e w) =
      ∑ i ∈ I, w i * (x i)^2 := by
  classical
  change fetch b (2*h) (pack b I e x * pack b I e x * pack b I (fun i => 2*(h-e i)) w) = _
  rw [pack_product,pack_product,fetch_pack]
  · rw [sum_product,sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem i hi]
    · rw [sum_eq_single_of_mem i hi]
      · have := he.bound i hi
        dsimp only
        rw [ite_eq_left (by omega)]
        ring
      · intro j hj hji
        dsimp only
        refine ite_eq_right ?_
        intro heq
        have := he.bound j hj
        exact hji (he.diagonal i hi i hi j hj (by omega)).1.symm
    · intro j hj hji
      refine sum_eq_zero fun k hk => ?_
      dsimp only
      refine ite_eq_right ?_
      intro heq
      have := he.bound k hk
      obtain ⟨h₁,h₂⟩ := he.diagonal i hi j hj k hk (by omega)
      exact hji (h₂.trans h₁.symm)
  · rw [sum_product,sum_product]
    simp only [← mul_sum,← sum_mul]
    simpa only [sq] using hx

theorem variance_cast (I : Finset ι) (x w : ι → ℕ) (c : ℕ) :
    (variance (∑ i ∈ I, w i) c (∑ i ∈ I, w i * x i)
      (∑ i ∈ I, w i * (x i)^2) : ℝ) = ∑ i ∈ I, (w i : ℝ) * (x i - (c:ℝ))^2 := by
  have he : 2 * c * (∑ i ∈ I, w i * x i) ≤
      (∑ i ∈ I, w i * (x i)^2) + (∑ i ∈ I, w i) * (c*c) := by
    rw [mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h : 2*c*x i ≤ (x i)^2+c*c := by nlinarith [sq_nonneg ((x i:ℤ)-c)]
    simpa only [mul_add,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (w i) h
  change (((∑ i ∈ I, w i * (x i)^2) + (∑ i ∈ I, w i)*(c*c) -
      2*c*(∑ i ∈ I, w i*x i) : ℕ) : ℝ) = _
  rw [Nat.cast_sub he]
  push_cast
  rw [sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

end Tri.Simd

end PartSimdMoment

section PartSimdWeighted

namespace Tri.Price

open Simd Finset LayerBox

def Fit (x : Vertex → ℕ) : Prop := ∀ i, x i ≤ 2^60

private theorem sum_bound {x : Vertex → ℕ} (hx : Fit x) :
    (∑ i, x i) ≤ 2^64 := by
  calc
    (∑ i, x i) ≤ ∑ _i : Vertex, 2^60 := sum_le_sum fun i _ => hx i
    _ = 2^64 := by simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool]; decide

theorem read_vec {x : Vertex → ℕ} (hx : Fit x) (i : Vertex) :
    fetch width (address i) (vec x) = x i := by
  unfold vec
  rw [fetch_pack _ ((sum_bound hx).trans_lt (by decide)),
    sum_eq_single_of_mem i (mem_univ _)]
  · exact ite_eq_left rfl
  · intro j hj hji
    exact ite_eq_right fun e => hji (vertexLayout.injOn hj (mem_univ i) e)

private theorem vmax_spec (x : ℕ) : vmax x = univ.sup (fun i => fetch width (address i) x) := by
  have hv : ∀ f : Vertex → ℕ,
      univ.sup f = max
        (max (max (max (f (false,false,false,false)) (f (true,false,false,false)))
          (max (f (false,true,false,false)) (f (true,true,false,false))))
          (max (max (f (false,false,true,false)) (f (true,false,true,false)))
            (max (f (false,true,true,false)) (f (true,true,true,false)))))
        (max (max (max (f (false,false,false,true)) (f (true,false,false,true)))
          (max (f (false,true,false,true)) (f (true,true,false,true))))
          (max (max (f (false,false,true,true)) (f (true,false,true,true)))
            (max (f (false,true,true,true)) (f (true,true,true,true))))) := by
    intro f
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      rcases i with ⟨k,p,u,v⟩
      cases v
      · apply le_max_of_le_left
        cases u <;> [apply le_max_of_le_left; apply le_max_of_le_right] <;>
          (cases p <;> [apply le_max_of_le_left; apply le_max_of_le_right]) <;>
            cases k <;> first | exact le_max_left _ _ | exact le_max_right _ _
      · apply le_max_of_le_right
        cases u <;> [apply le_max_of_le_left; apply le_max_of_le_right] <;>
          (cases p <;> [apply le_max_of_le_left; apply le_max_of_le_right]) <;>
            cases k <;> first | exact le_max_left _ _ | exact le_max_right _ _
    · simp only [max_le_iff]
      repeat' first | apply And.intro | exact Finset.le_sup (f := f) (mem_univ _)
  rw [hv]
  rfl

theorem vmax_vec {x : Vertex → ℕ} (hx : Fit x) :
    vmax (vec x) = univ.sup x := by
  rw [vmax_spec]
  exact sup_congr rfl fun i _ => read_vec hx i

theorem le_vmax {x : Vertex → ℕ} (hx : Fit x) (i : Vertex) :
    x i ≤ vmax (vec x) := by
  rw [vmax_vec hx]
  exact le_sup (mem_univ i)

theorem wt_sum {b : Box} (hc : b.row.center ≤ 65536) :
    ∑ i, b.wt i = b.weight := by
  have hv : b.vNumer ≤ b.vDen := by
    unfold Box.vNumer Box.vDen
    split <;> omega
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Box.wt,Box.uWt,Box.vWt,
    ite_true, Bool.false_eq_true, ite_false,Box.weight]
  have h : (b.row.center + (65536 - b.row.center)) * (b.vNumer + (b.vDen-b.vNumer)) =
      65536*b.vDen := by rw [Nat.add_sub_of_le hc, Nat.add_sub_of_le hv]
  nlinarith only [congrArg (fun x => 4*x) h]

theorem weight_le {b : Box} (hj : b.j < b.n) (hn : b.n ≤ 64) :
    b.weight ≤ 2^27 := by
  unfold Box.weight Box.vDen
  split <;> omega

theorem frame_first {b : Box} (hc : b.row.center ≤ 65536)
    (hj : b.j < b.n) (hn : b.n ≤ 64) {x : Vertex → ℕ} (hx : Fit x) :
    firstMoment width 40 (vec x) (frame b).w₁ = ∑ i, b.wt i * x i := by
  change firstMoment width 40 (vec x) (b.weights 1) = _
  rw [frame_weights]
  apply first_pack vertexLayout
  rw [wt_sum hc]
  exact (Nat.mul_le_mul (sum_bound hx) (weight_le hj hn)).trans_lt (by decide)

theorem frame_second {b : Box} (hc : b.row.center ≤ 65536)
    (hj : b.j < b.n) (hn : b.n ≤ 64) {x : Vertex → ℕ} (hx : Fit x) :
    secondMoment width 40 (vec x) (frame b).w₂ = ∑ i, b.wt i * (x i)^2 := by
  change secondMoment width 40 (vec x) (b.weights 2) = _
  rw [frame_weights]
  apply second_pack vertexLayout
  rw [wt_sum hc]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (sum_bound hx) _) (weight_le hj hn)).trans_lt (by decide)

end Tri.Price

end PartSimdWeighted

section PartSimdBary

namespace Tri.Price

open Simd LayerBox Finset

theorem Box.L_affine (b : Box) : MultiAffine b.L := by
  unfold Box.L
  split
  · exact safety_affine
  · exact level_affine

theorem Box.W_eq (b : Box) : b.W =
    if b.row.stage = 1 then highStrip
    else if b.row.stage = 2 then
      (if 5*b.row.hi ≤ b.row.den then lowStrip else fullStrip)
    else fun _ => 0 := by
  funext r
  unfold Box.W
  split_ifs <;> simp only [highStrip,lowStrip,fullStrip,edge,remaining] <;> ring

theorem Box.W_affine (b : Box) : MultiAffine b.W := by
  rw [b.W_eq]
  split_ifs
  · exact highStrip_affine
  · exact lowStrip_affine
  · exact fullStrip_affine
  · intro lo hi s
    exact (interp_const _ _).symm

theorem Box.v_pos (b : Box) : 0 < b.vDen := by
  unfold Box.vDen
  split <;> omega

theorem Box.v_le (b : Box) : b.vNumer ≤ b.vDen := by
  unfold Box.vNumer Box.vDen
  split <;> omega

theorem Box.weight_pos (b : Box) : 0 < b.weight := Nat.mul_pos (by decide) b.v_pos

theorem Valid.full_pos {b : Box} (h : Valid b) : 0 < b.full :=
  Nat.mul_pos h.pos b.weight_pos

theorem Box.mean_unit {b : Box} (hc : b.row.center ≤ 65536) : UnitPoint b.mean := by
  have hv : 0 < (b.vDen:ℝ) := by exact_mod_cast b.v_pos
  refine ⟨⟨by norm_num [mean],by norm_num [mean]⟩,
    ⟨by norm_num [mean],by norm_num [mean]⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp only [mean]; positivity
  · simp only [mean]
    exact (div_le_one (by norm_num)).mpr (by exact_mod_cast hc)
  · simp only [mean]; positivity
  · exact (div_le_one hv).mpr (by exact_mod_cast b.v_le)

private theorem bit_nat {u d : ℕ} (hu : u ≤ d) (hd : 0 < d) (a : Bool) :
    bit ((u:ℝ)/d) a = ((if a then u else d-u:ℕ):ℝ)/d := by
  cases a
  · have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    simp only [bit,Bool.false_eq_true,ite_false,Nat.cast_sub hu]
    field_simp
  · rfl

private theorem bit_half (a : Bool) : bit (1/2) a = 1/2 := by
  cases a <;> norm_num [bit]

theorem Box.basis_eq {b : Box} (hc : b.row.center ≤ 65536) (i : Vertex) :
    basis b.mean i = (b.wt i:ℝ)/b.weight := by
  simp only [basis,Box.mean,bit_half]
  have h : bit ((b.row.center:ℝ)/65536) i.2.2.1 = (b.uWt i.2.2.1:ℝ)/65536 := by
    simpa only [Box.uWt,Nat.cast_ofNat] using bit_nat hc (by decide) i.2.2.1
  rw [h,bit_nat b.v_le b.v_pos,Box.wt,Box.weight]
  unfold Box.vWt
  push_cast
  ring

theorem variance_real (s : Point) (f : Vertex → ℝ) :
    interp (fun i => (f i-interp f s)^2) s = interp (fun i => (f i)^2) s - (interp f s)^2 := by
  let c := interp f s
  have h (i : Vertex) : (f i-c)^2 = (f i)^2 - (2*c)*f i + c^2 := by ring
  change interp (fun i => (f i-c)^2) s = _ - c^2
  simp_rw [h]
  rw [interp_add,interp_const,interp_sub,interp_mul]
  change _ - 2*c*c + c^2 = _ - c^2
  ring

namespace Valid

variable {b : Box} (hb : Valid b)
    (hc : b.row.center ≤ 65536) {x : Vertex → ℕ} (hx : Fit x)
    {f : Vertex → ℝ} (hf : ∀ i, (x i:ℝ)/b.scale = f i)

include hb hc hx hf

theorem mean_real :
    (firstMoment width 40 (vec x) (frame b).w₁:ℝ) / b.full = interp f b.mean := by
  rw [frame_first hc hb.bin hb.nMax hx,Nat.cast_sum,sum_div,interp]
  refine sum_congr rfl fun i _ => ?_
  rw [Box.basis_eq hc i,← hf i,Box.full,Nat.cast_mul,Nat.cast_mul]
  ring

theorem square_real :
    (secondMoment width 40 (vec x) (frame b).w₂:ℝ) * (frame b).weight / (b.full:ℝ)^2 =
      interp (fun i => (f i)^2) b.mean := by
  have hw : 0 < (b.weight:ℝ) := by exact_mod_cast b.weight_pos
  have hs : 0 < (b.scale:ℝ) := by exact_mod_cast hb.pos
  rw [frame_second hc hb.bin hb.nMax hx,Nat.cast_sum,sum_mul,sum_div,interp]
  refine sum_congr rfl fun i _ => ?_
  rw [Box.basis_eq hc i,← hf i,Box.full,show (frame b).weight = b.weight from rfl]
  push_cast
  field_simp

theorem var_real :
    ((secondMoment width 40 (vec x) (frame b).w₂:ℝ) * (frame b).weight -
       (firstMoment width 40 (vec x) (frame b).w₁:ℝ)^2) / (b.full:ℝ)^2 =
      interp (fun i => (f i - interp f b.mean)^2) b.mean := by
  rw [sub_div,hb.square_real hc hx hf,← div_pow,hb.mean_real hc hx hf,variance_real]

end Valid
end Tri.Price

end PartSimdBary

section PartPackWindowsBridge

namespace Tri.Price
open LayerBox

namespace Valid

variable {b : Box}

theorem tBands_ok (h : Valid b) :
    Win.Result b.scale angleLow angleHigh (TGood b.lo b.hi b.L b.W b.late)
      (tBands (frame b)) :=
  Win.Site.Input.tBands_ok (c := ⟨b.lo,b.hi,b.L,b.W⟩) (F := frame b) h.input

theorem dBands_ok (h : Valid b) :
    ∃ (j : DBound) (high : Values),
      high = (fun i => let r := corner b.lo b.hi i; max 0 (j.raw (b.L r) r.p (third r))) ∧
      Win.Word b.scale (dBands (frame b)).1 high ∧
      (∀ i, high i ≤ 1) ∧
      Win.Result b.scale 0 high (DGood b.lo b.hi b.L b.W b.late)
        (dBands (frame b)).2 := by
  let c : Win.Site := ⟨b.lo,b.hi,b.L,b.W⟩
  have hin : c.Input (frame b) := h.input
  obtain ⟨d,hd,hr⟩ := hin.dBands_ok
  exact ⟨d,c.top d,rfl,hd,hin.top_bound d,hr⟩

end Valid

end Tri.Price

end PartPackWindowsBridge

section PartPackWindowsHalf

namespace Tri.LayerBox

noncomputable section
open scoped Classical

def evaluated (Is : List Span) (s : Point) : Set ℝ :=
  Angle.realBands (Finset.univ : Finset (Fin Is.length))
    (fun i => interp (Is.get i).a s) (fun i => interp (Is.get i).b s)

theorem mem_evaluated {Is : List Span} {s : Point} {x : ℝ} :
    x ∈ evaluated Is s ↔ ∃ J ∈ Is, x ∈ Set.Ico (interp J.a s) (interp J.b s) := by
  rw [evaluated,Angle.mem_realBands]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨_,List.get_mem _ i,hi⟩
  · rintro ⟨J,hJ,hx⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hJ
    exact ⟨i,Finset.mem_univ _,hx⟩

/-- Half-open coverage. If all gaps have zero width, this forces the
charged set to be empty, including for a degenerate box. -/
theorem gaps_cover_ico {low high : Values} {ws : List Span} {s : Point} {x : ℝ}
    (hs : UnitPoint s) (hx : x ∈ Set.Ico (interp low s) (interp high s))
    (hout : ∀ I ∈ ws, ¬ I.Contains s x) :
    x ∈ evaluated (liveGaps low high ws) s := by
  rw [mem_evaluated]
  suffices ∃ J ∈ gaps low high ws, J.alive ∧
      x ∈ Set.Ico (interp J.a s) (interp J.b s) by
    obtain ⟨J,hJ,ha,hc⟩ := this
    exact ⟨J,List.mem_filter.mpr ⟨hJ,decide_eq_true ha⟩,hc⟩
  induction ws generalizing low with
  | nil =>
    have hu : x < interp (low ⊔ high) s := hx.2.trans_le (interp_mono hs (fun _ => le_sup_right))
    exact ⟨⟨low,low ⊔ high⟩,List.mem_cons_self,
      fun h => hu.not_ge ((interp_mono hs h).trans hx.1),hx.1,hu⟩
  | cons I ws ih =>
    rcases lt_or_ge x (interp I.a s) with ha|ha
    · have hu : x < interp (low ⊔ I.a) s := ha.trans_le (interp_mono hs (fun _ => le_sup_right))
      exact ⟨⟨low,low ⊔ I.a⟩,List.mem_cons_self,
        fun h => hu.not_ge ((interp_mono hs h).trans hx.1),hx.1,hu⟩
    have hb : interp I.b s < x := lt_of_not_ge fun h =>
      hout I List.mem_cons_self ⟨ha,h⟩
    have hc : interp (cap high (I::ws)) s < x :=
      (interp_mono hs (fun _ => inf_le_left)).trans_lt hb
    obtain ⟨J,hJ,hrest⟩ := ih ⟨hc.le,hx.2⟩ fun K hK =>
      hout K (List.mem_cons_of_mem _ hK)
    exact ⟨J,List.mem_cons_of_mem _ hJ,hrest⟩

variable {lo hi s : Point} {f g : Point → ℝ} {late : Bool} {ws : List Span}
  {x y t : ℝ}

theorem d_cover_ico {high : Values} (i : DBound)
    (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s)
    (hwin : ∀ I ∈ ws, DGood lo hi f g late I)
    (hhigh : ∀ j, let r := corner lo hi j; i.raw (f r) r.p (third r) ≤ high j)
    (hp : x+y=(coord lo hi s).p)
    (hL : f (coord lo hi s) ≤ 5/8) (hx : x < 5/24)
    (hy : y ≤ x) (hz : third (coord lo hi s) < y)
    (h₃ : ¬ LayerX (f (coord lo hi s)) x y (third (coord lo hi s)))
    (h₄ : late = true → ¬ FourthX (f (coord lo hi s)) x y (third (coord lo hi s))
      (g (coord lo hi s))) :
    x-(x+y)/2 ∈ evaluated (liveGaps 0 high ws) s := by
  apply gaps_cover_ico hs _ (fun I hI => (hwin I hI).excludes hf hg hs hp h₃ h₄)
  have hl : x < 2*f (coord lo hi s)-1 := by
    by_contra! he
    exact h₃ (Or.inl ⟨he,by linarith only [hL,hx]⟩)
  have hu : x-(x+y)/2 < i.raw (f (coord lo hi s)) (x+y) (third (coord lo hi s)) := by
    cases i <;> simp only [DBound.raw] <;> linarith
  refine ⟨?_,hu.trans_le ?_⟩
  · change interp (fun _ => 0) s ≤ _
    rw [interp_const]
    linarith
  rw [hp]
  exact (i.raw_affine hf).le_interp hs hhigh

theorem t_cover_ico (hf : MultiAffine f) (hg : MultiAffine g) (hs : UnitPoint s)
    (hwin : ∀ I ∈ ws, TGood lo hi f g late I)
    (hp : x+y=(coord lo hi s).p) (hL : f (coord lo hi s) ≤ 5/8)
    (hx : x ≤ 5/24) (hy : y ≤ x)
    (hd : ¬ LayerX (f (coord lo hi s)) x y (third (coord lo hi s)))
    (ht : t ∈ Set.Ico (2/7:ℝ) (3/7))
    (h₃ : ¬ LayerT (f (coord lo hi s)) (x+y) (third (coord lo hi s)) t)
    (h₄ : late = true → ¬ FourthT (f (coord lo hi s)) (x+y)
      (third (coord lo hi s)) (g (coord lo hi s)) t) :
    t ∈ evaluated (liveGaps angleLow angleHigh ws) s := by
  have hsmall := p_small hL hx hy hd
  rw [hp] at hsmall h₃ h₄
  refine gaps_cover_ico hs ?_ (fun I hI => (hwin I hI).excludes hf hg hs hL hsmall h₃ h₄)
  change t ∈ Set.Ico (interp (fun _ => 2/7) s) (interp (fun _ => 3/7) s)
  rw [interp_const,interp_const]
  exact ht

end
end Tri.LayerBox

end PartPackWindowsHalf
