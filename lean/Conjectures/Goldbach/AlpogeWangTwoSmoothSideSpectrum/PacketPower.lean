import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellPoissonTruncation
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSModel
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellSmoothingBoxes

private alias wangPackAddLeAdd := add_le_add

/- PacketPower -/
section SourcePacketPower

namespace WangDS.Rectangle
open Finset WangSieve
noncomputable section

theorem T_power {X : ℝ} (hx : 0 < X) (r : ℝ) (n : ℕ) :
    (X^r)^n = X^((n:ℝ)*r) := by
  rw [mul_comm,Real.rpow_mul hx.le,Real.rpow_natCast]

theorem scale_budget {X d s A B F Y : ℝ} (hx : 1 ≤ X) (hd : 1000 ≤ d) (hs : 0 < s)
    (hsq : s^2 = X) (ha : 0 < A) (hb : 0 < B) (hf : 1 ≤ F)
    (hy : F ≤ Y*d) (hy' : Y*d^100 ≤ X)
    (hlo : X ≤ F*A*B*d^2) (hhi : F*A*B ≤ X*d) :
    ∃ P : ℕ, 0 < P ∧ ⌊8*F⌋₊ ≤ P ∧ (s*d^12)^2/(A*B) ≤ P ∧
      (P:ℝ) ≤ Y*d^100 ∧ (P:ℝ) ≤ X ∧
      ∀ h : ℝ, 0 < h → s/d^2 ≤ h →
        (P:ℝ)*(A*B/h) ≤ s*d^100 := by
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hf0 : 0 < F := zero_lt_one.trans_le hf
  have hy0 : 0 < Y := pos_of_mul_pos_left (hf0.trans_le hy) hd0.le
  let P := ⌈F*d^26⌉₊
  have hp0 : 0 < P := Nat.ceil_pos.mpr (by positivity)
  have hp : F*d^26 ≤ P := Nat.le_ceil _
  have hp' : (P:ℝ) ≤ F*d^27 := by
    have hz : 1 ≤ F*d^26 := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hd1)
    calc
      _ ≤ F*d^26 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ F*d^26)).le
      _ ≤ F*d^26 * 2 := by linarith only [hz]
      _ ≤ F*d^26 * d := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hpy : (P:ℝ) ≤ Y*d^100 := by
    calc
      _ ≤ Y*d*d^27 := hp'.trans (mul_le_mul_of_nonneg_right hy (by positivity))
      _ = Y*d^28 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 (by decide)) hy0.le
  have h8 : ⌊8*F⌋₊ ≤ P := by
    have h8' : 8 ≤ d^26 := (show 8 ≤ d by linarith).trans (le_self_pow₀ hd1 (by decide : (26:ℕ) ≠ 0))
    have hu := (Nat.floor_le (show 0 ≤ 8*F by positivity)).trans
      ((show 8*F ≤ F*d^26 by rw [mul_comm]; gcongr).trans hp)
    exact_mod_cast hu
  have hE : (s*d^12)^2/(A*B) ≤ P := by
    apply le_trans _ hp
    rw [div_le_iff₀ (by positivity : 0 < A*B),mul_pow,hsq]
    calc
      _ ≤ F*A*B*d^2*(d^12)^2 := mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
      _ = _ := by ring
  refine ⟨P,hp0,h8,hE,hpy,hpy.trans hy',?_⟩
  intro h hh hh'
  rw [← mul_div_assoc,div_le_iff₀ hh]
  calc
    _ ≤ F*d^27*(A*B) := mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = F*A*B*d^27 := by ring
    _ ≤ X*d*d^27 := mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = s*d^30*(s/d^2) := by rw [← hsq]; field_simp
    _ ≤ s*d^100*h := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 (by decide)) hs.le)
      hh' (by positivity) (by positivity)

theorem var_budget {d s : ℝ} (hd : 1000 ≤ d) (hs : 0 < s) :
    2*d*(d^2*(9*d^3)) + (2*d*(d^2*(108*Real.pi*d^3*(s*d^12))))/(s/d^2) ≤ d^100 := by
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  calc
    _ = 18*d^6 + (216*Real.pi)*d^20 := by field_simp; ring
    _ ≤ 18*d^20 + (216*4)*d^20 :=
      wangPackAddLeAdd (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 (by decide)) (by norm_num))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num))
          (by positivity))
    _ = 882*d^20 := by ring
    _ ≤ d*d^20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = d^21 := by ring
    _ ≤ _ := pow_le_pow_right₀ hd1 (by decide)

theorem error_budget {X C P d : ℝ} (hx : 1 ≤ X) (hd : 1000 ≤ d) (hdx : d ≤ X)
    (hC : 0 < C) (hCd : C ≤ d) (hp : 0 ≤ P) (hpX : P ≤ X) :
    P*(2*(C*X^(-50:ℝ)*(P*d^2))) ≤ X^(-2:ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  have hd0 : 0 < d := by linarith
  have h2 : 2 ≤ X := by linarith
  have hcX := hCd.trans hdx
  calc
    _ ≤ X*(X*(X*X^(-50:ℝ)*(X*X^2))) := by gcongr
    _ = X^(6:ℝ)*X^(-50:ℝ) := by
      rw [show X^(6:ℝ) = X^(6:ℕ) by norm_cast]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

end
end WangDS.Rectangle

end SourcePacketPower

/- PacketSize -/
section SourcePacketSize

namespace WangDS.Rectangle.Packet
open Finset WangRationalEnergy WangSieve DS5Plan
noncomputable section

def root (z : Packet) := x z.X ^ (1/2:ℝ)
def margin (z : Packet) (r : ℝ) := x z.X ^ r

structure Size (z : Packet) (y r : ℝ) : Prop where
  x1 : 1 ≤ x z.X
  d1 : 1000 ≤ z.margin r
  y1 : y + 100*r ≤ 1
  r1 : 100*r ≤ 1/2
  gg : 0 < z.g
  aa : z.root ≤ x z.X*z.A
  bb : z.root ≤ x z.X*z.B
  ff : 1 ≤ z.F
  fy : z.F ≤ (x z.X)^y*z.margin r
  flo : x z.X ≤ z.F*z.A*z.B*(z.margin r)^2
  fhi : z.F*z.A*z.B ≤ x z.X*z.margin r
  e : z.E = z.root*(z.margin r)^12
  r0 : z.R = z.root/(z.margin r)^2

structure Active (z : Packet) (q h : ℕ) : Prop where
  multiply : q = z.g*h
  gcd : q.gcd z.V = z.g
  dvd : z.d ∣ q
  lo : z.R ≤ h
  hi : (h:ℝ) ≤ z.root

structure Capacity (z : Packet) (y r : ℝ) (P : ℕ) : Prop where
  p0 : 0 < P
  ps : (P:ℝ) ≤ x z.X ^ (y+100*r)
  px : (P:ℝ) ≤ x z.X
  suitable : ∀ (q h : ℕ) [NeZero h], z.Active q h →
    z.Valid P q h r ∧ (P:ℝ)*z.pref h ≤ x z.X ^ (1/2+100*r)

variable {z : Packet} {y r : ℝ}

lemma root_sq (hx : 0 < x z.X) : z.root^2 = x z.X := by
  rw [root,sq,← Real.rpow_add hx,show (1:ℝ)/2+1/2=1 by ring,Real.rpow_one]

lemma cap_log {X : ℕ} (hx : 1 ≤ x X) : 0 ≤ L X ∧ L X ≤ 2*x X := by
  unfold L
  constructor
  · linarith only [Real.log_nonneg (show 1 ≤ 2*x X by linarith)]
  · linarith only [Real.log_le_sub_one_of_pos (show 0 < 2*x X by linarith)]

lemma Size.pos (hz : z.Size y r) :
    0 < x z.X ∧ 0 < z.root ∧ 0 < z.margin r ∧ 0 < z.A ∧ 0 < z.B ∧ 0 < z.R ∧ 0 ≤ z.E := by
  have hx := zero_lt_one.trans_le hz.x1
  have hs : 0 < z.root := Real.rpow_pos_of_pos hx _
  have hd : 0 < z.margin r := Real.rpow_pos_of_pos hx _
  exact ⟨hx,hs,hd,pos_of_mul_pos_right (hs.trans_le hz.aa) hx.le,
    pos_of_mul_pos_right (hs.trans_le hz.bb) hx.le,by rw [hz.r0]; positivity,
    by rw [hz.e]; positivity⟩

lemma Size.exponents (hz : z.Size y r) :
    (x z.X)^y*(z.margin r)^100 = (x z.X)^(y+100*r) ∧
    z.root*(z.margin r)^100 = (x z.X)^(1/2+100*r) ∧
    (z.margin r)^12 = (x z.X)^(12*r) := by
  unfold margin root
  rw [T_power hz.pos.1 r 100,T_power hz.pos.1 r 12,← Real.rpow_add hz.pos.1,← Real.rpow_add hz.pos.1]
  norm_num

set_option maxHeartbeats 750000 in
theorem Size.capacity (hz : z.Size y r) : ∃ P, z.Capacity y r P := by
  obtain ⟨hx,hs,hd,ha,hb,hr,_⟩ := hz.pos
  obtain ⟨hy,hu,he⟩ := hz.exponents
  have hy' : (x z.X)^y*(z.margin r)^100 ≤ x z.X :=
    hy.le.trans ((Real.rpow_le_rpow_of_exponent_le hz.x1 hz.y1).trans_eq (Real.rpow_one _))
  obtain ⟨P,hP,hF,hE,hpy,hpx,hpf⟩ := scale_budget hz.x1 hz.d1 hs (root_sq hx)
    ha hb hz.ff hz.fy hy' hz.flo hz.fhi
  refine ⟨P,hP,hpy.trans_eq hy,hpx,?_⟩
  intro q h _ act
  have hh0 : 0 < (h:ℝ) := hr.trans_le act.lo
  have hhh : z.root / (z.margin r)^2 ≤ h := hz.r0.ge.trans act.lo
  have cost : (P:ℝ)*z.pref h ≤ x z.X ^ (1/2+100*r) := (hpf h hh0 hhh).trans_eq hu
  have hE' : (x z.X)^(12*r)*h ≤ z.E := by
    rw [hz.e,←he,mul_comm]
    exact mul_le_mul_of_nonneg_right act.hi (by positivity)
  have hside (D : ℝ) (hD : z.root ≤ x z.X*D) : (x z.X)⁻¹ ≤ D/h := by
    rw [le_div_iff₀ hh0, inv_mul_le_iff₀ hx]
    exact act.hi.trans hD
  have hpf' : z.pref h ≤ (x z.X)^2 := by
    have hpr : 0 ≤ z.pref h := by unfold pref; positivity
    have h1 : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
    have hex : 1/2+100*r ≤ (1:ℝ) := by linarith only [hz.r1]
    calc
      _ ≤ _ := le_mul_of_one_le_left hpr h1
      _ ≤ _ := cost
      _ ≤ x z.X := (Real.rpow_le_rpow_of_exponent_le hz.x1 hex).trans_eq (Real.rpow_one _)
      _ ≤ _ := le_self_pow₀ hz.x1 (by decide)
  obtain ⟨hl,hl'⟩ := cap_log hz.x1
  exact ⟨⟨hz.x1,hl,hl',hz.gg,act.multiply,act.gcd,act.dvd,act.lo,hE',ha,hb,
    zero_lt_one.trans_le hz.ff,hside _ hz.aa,hside _ hz.bb,hpf',hF,hz.e.symm ▸ hE⟩,cost⟩

end
end WangDS.Rectangle.Packet

end SourcePacketSize

/- PacketPiece -/
section SourcePacketPiece

namespace WangDS.Rectangle.Packet
open Finset WangRationalEnergy WangSieve DS5Plan Function
noncomputable section

structure Supply (z : Packet) (y r C : ℝ) (D : ℕ → ℝ) : Prop where
  size : z.Size y r
  tail : Uniform r D C
  c0 : 0 < C
  c : C ≤ z.margin r
  d : D 0 ≤ z.margin r
  ell : L z.X ≤ z.margin r
  smooth : z.Smooth r D
  weight : z.Weight ((z.margin r)^2)
  tau : ∀ m : ℕ, 0 < m → m ≤ z.X → (m.divisors.card:ℝ) ≤ z.margin r

variable {z : Packet} {y r C : ℝ} {D : ℕ → ℝ}

theorem Supply.trivial (hp : z.Supply y r C D) (n : ℕ) (p : ℝ × ℝ) :
    ‖uncurry (z.W n) p‖ ≤ z.margin r ^ 3 := by
  have h := hp.smooth.2.2 n 0 p
  rw [norm_iteratedFDeriv_zero,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] at h
  have hd := hp.size.pos.2.2.1
  have hL := (cap_log hp.size.x1).1
  refine h.trans ?_
  calc
    _ ≤ z.margin r * (z.margin r)^2 :=
      mul_le_mul hp.d (pow_le_pow_left₀ hL hp.ell 2) (sq_nonneg _) hd.le
    _ = _ := by ring

theorem Supply.var (hp : z.Supply y r C D) {P H : ℕ} (hP : (P:ℝ) ≤ x z.X) :
    Variation P H z.coeff ((z.X:ℝ)^(100*r)) := by
  have hpn : P ≤ z.X := by exact_mod_cast (show (P:ℝ) ≤ (z.X:ℝ) from hP)
  have hz := hp.size
  obtain ⟨hx,hs,hd,ha,hb,hr,he⟩ := hz.pos
  have hv := z.coeff_variation (H:=H) (P:=P) hr he ha hb (sq_nonneg (z.margin r))
    (pow_nonneg hd.le 3) hd.le hp.weight hp.smooth.2.1
    (fun n => (hp.smooth.1 n).continuous) hp.trivial
    (fun m hm hmp => hp.tau m hm (hmp.trans hpn))
  apply Variation.mono hv
  rw [hz.e,hz.r0]
  apply (var_budget hz.d1 hs).trans_eq
  unfold margin
  rw [T_power hx]
  norm_num [x]

theorem Supply.point (hp : z.Supply y r C D) {P q h : ℕ} [NeZero q] [NeZero h]
    (hc : z.Capacity y r P) (ha : z.Active q h) {j : ℕ} (hj : j ∈ unitsBelow q) :
    (P:ℝ)*‖project z.chartSum (toUnit q j)‖ ≤
      (z.X:ℝ)^(1/2+100*r)*‖adjusted P z.g z.coeff z.signedInvParam (h-1) j‖ +
        (z.X:ℝ)^(-2:ℝ) := by
  obtain ⟨hv,hcost⟩ := hc.suitable q h ha
  have htt := hp.tail z P q h _ (sq_nonneg _) hp.weight hv hp.smooth (toUnit q j)
  rw [val_toUnit hj] at htt
  have hdx : z.margin r ≤ x z.X :=
    (Real.rpow_le_rpow_of_exponent_le hp.size.x1
      (show r ≤ 1 by linarith only [hp.size.r1])).trans_eq (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_left htt (Nat.cast_nonneg _)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))
    (error_budget hp.size.x1 hp.size.d1 hdx hp.c0 hp.c (Nat.cast_nonneg _) hc.px)

def Agrees (z : Packet) (F : ℕ → ℕ → ℂ) (h j : ℕ) : Prop :=
  let q := z.g*h
  ∃ hq : NeZero q, z.Active q h ∧
    F h j = @project q hq (@chartSum z q hq) (toUnit q j)

theorem Supply.piece (hp : z.Supply y r C D) {H : ℕ} {A : Finset ℤ} {η : ℝ}
    {S : ℕ → Finset ℕ} {β : ℕ → ℝ} {F : ℕ → ℕ → ℂ}
    (hk : Kept A η z.g H β S)
    (hf : ∀ i ∈ range H, ∀ j ∈ S (i+1), z.Agrees F (i+1) j) :
    ShellPiece z.X y (100*r) A η z.g H F S := by
  obtain ⟨P,hP⟩ := hp.size.capacity
  refine ⟨P,z.coeff,z.signedInvParam,β,hP.p0,hP.ps,hp.var hP.px,hk,?_⟩
  intro i hi j hj
  obtain ⟨hq,ha,he⟩ := hf i hi j hj
  let : NeZero (z.g*(i+1)) := hq
  rw [he]
  exact hp.point hP ha ((hk i hi).1 hj)

end
end WangDS.Rectangle.Packet

end SourcePacketPiece

/- DSTupleSupply -/
section SourceDSTupleSupply

namespace WangDS.Rectangle

open WangSieve Finset DS5Plan

/-- At fixed β and after fixing all five divisor parameters, the same W works
for every h. The denominator q is reconstructed from g and h. -/
def TupleSupply (X : ℕ) (b : TwoSmoothBox) (r : ℝ) (W : ℕ → ℝ → ℝ → ℂ)
    (i : DivisorTuple) (g : ℕ) (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ j ∈ range X.sqrt, ∀ a ∈ S (j+1),
    let h := j+1
    let q := g*h
    ∃ _hq : NeZero q,
      q ≤ X.sqrt ∧ q.gcd (tupleProd i) = g ∧ i.1 ∣ q ∧
      x X^(1/2-2*r) ≤ (h:ℝ) ∧
      F h a = project (smoothChart X b i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 W)
        (toUnit q a)

end WangDS.Rectangle

end SourceDSTupleSupply

/- TupleGeometry -/
section SourceTupleGeometry

namespace WangDS.Rectangle
open Finset WangSieve DS5Plan
noncomputable section

def atTuple (X : ℕ) (b : TwoSmoothBox) (r : ℝ) (W : ℕ → ℝ → ℝ → ℂ)
    (i : DivisorTuple) (g : ℕ) : Packet where
  X := X
  b := b
  W := W
  d := i.1
  d₁ := i.2.1
  d₂ := i.2.2.1
  t₁ := i.2.2.2.1
  t₂ := i.2.2.2.2
  g := g
  R := x X^(1/2-2*r)
  E := x X^(1/2+12*r)

theorem denom_factors {d a b : ℕ} {t : ℝ} (hv : 0 < d*a*b) (ht : ((d*a*b:ℕ):ℝ) ≤ t) :
    (1 ≤ (d:ℝ) ∧ (d:ℝ) ≤ t) ∧
      (1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ t) ∧ (1 ≤ (b:ℝ) ∧ (b:ℝ) ≤ t) := by
  have hd : 1 ≤ (d:ℝ) := by
    exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by intro h; simp [h] at hv))
  have ha : 1 ≤ (a:ℝ) := by
    exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by intro h; simp [h] at hv))
  have hb : 1 ≤ (b:ℝ) := by
    exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by intro h; simp [h] at hv))
  push_cast at ht
  have hda := one_le_mul_of_one_le_of_one_le hd ha
  have hab := (le_mul_of_one_le_right (zero_le_one.trans hda) hb).trans ht
  exact ⟨⟨hd,(le_mul_of_one_le_right (zero_le_one.trans hd) ha).trans hab⟩,
    ⟨ha,(le_mul_of_one_le_left (zero_le_one.trans ha) hd).trans hab⟩,
    ⟨hb,(le_mul_of_one_le_left (zero_le_one.trans hb) hda).trans ht⟩⟩

theorem reduce_sides {X s t Y D₁ D₂ d m n : ℝ}
    (hs : 0 < s) (hsx : s^2 = X) (ht : 1000 ≤ t) (hts : t ≤ s)
    (hY : t ≤ Y) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hd : 1 ≤ d ∧ d ≤ t) (hm : 1 ≤ m ∧ m ≤ t) (hn : 1 ≤ n ∧ n ≤ t)
    (hv : d*m*n ≤ t) (hlo : X/64 ≤ Y*D₁*D₂) (hhi : Y*D₁*D₂ ≤ 64*X) :
    s ≤ X*(D₁/m) ∧ s ≤ X*(D₂/n) ∧ 1 ≤ Y/d ∧ Y/d ≤ Y ∧
    X ≤ Y/d*(D₁/m)*(D₂/n)*t^2 ∧ Y/d*(D₁/m)*(D₂/n) ≤ X*t := by
  have hx : 0 < X := by rw [← hsx]; positivity
  have ht0 : 0 < t := by linarith
  have hy := ht0.trans_le hY
  have hd0 := zero_lt_one.trans_le hd.1
  have hm0 := zero_lt_one.trans_le hm.1
  have hn0 := zero_lt_one.trans_le hn.1
  have hside (D k : ℝ) (hD : 1 ≤ D) (hk0 : 0 < k) (hk : k ≤ t) :
      s ≤ X*(D/k) := by
    rw [← mul_div_assoc, le_div_iff₀ hk0]
    exact (mul_le_mul_of_nonneg_left (hk.trans hts) hs.le).trans
      ((show s*s = X by rw [← sq,hsx]).le.trans (le_mul_of_one_le_right hx.le hD))
  have he : Y/d*(D₁/m)*(D₂/n)*(d*m*n) = Y*D₁*D₂ := by field_simp
  have hp := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd.1 hm.1) hn.1
  have hp0 : 0 ≤ Y/d*(D₁/m)*(D₂/n) := by positivity
  refine ⟨hside D₁ m hD₁ hm0 hm.2,hside D₂ n hD₂ hn0 hn.2,
    (one_le_div hd0).mpr (hd.2.trans hY),div_le_self hy.le hd.1,?_,?_⟩
  · calc
      _ ≤ (Y*D₁*D₂)*64 := (div_le_iff₀ (by norm_num : (0:ℝ)<64)).mp hlo
      _ = Y/d*(D₁/m)*(D₂/n)*(d*m*n*64) := by rw [← mul_assoc,he]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [sq]
        exact mul_le_mul hv (by linarith) (by norm_num) ht0.le) hp0
  · refine (le_mul_of_one_le_right hp0 hp).trans (he.le.trans (hhi.trans ?_))
    rw [mul_comm X]
    exact mul_le_mul_of_nonneg_right (by linarith) hx.le

set_option maxHeartbeats 700000 in
theorem tuple_size {X : ℕ} {b : TwoSmoothBox} {r y : ℝ} {i : DivisorTuple} {g : ℕ}
    (W : ℕ → ℝ → ℝ → ℂ) (hx : 1 ≤ x X) (ht : 1000 ≤ x X^r)
    (hy : y+100*r ≤ 1) (hr : 100*r ≤ 1/2)
    (hb : FixedBox X b 64) (hY : x X^r ≤ b.short) (hY' : b.short ≤ x X^y * x X^r)
    (hi : i ∈ smallTuples (x X) r) (hg : g ∈ (tupleProd i).divisors) :
    (atTuple X b r W i g).Size y r := by
  let z := atTuple X b r W i g
  obtain ⟨hv0,hv⟩ := smallTuples_prod hx le_rfl i hi
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hv0
  have hx0 := zero_lt_one.trans_le hx
  have hs : 0 < z.root := Real.rpow_pos_of_pos hx0 _
  have hts : z.margin r ≤ z.root :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hr] : r ≤ 1/2)
  obtain ⟨h₁,h₂,h₃⟩ := denom_factors (d:=z.d) (a:=z.d₁*z.t₁) (b:=z.d₂*z.t₂)
    (t:=z.margin r) hv0 hv
  have hv' : (z.d:ℝ)*(z.d₁*z.t₁:ℕ)*(z.d₂*z.t₂:ℕ) ≤ z.margin r := by
    have h : (((z.d*(z.d₁*z.t₁)*(z.d₂*z.t₂)):ℕ):ℝ) ≤ z.margin r := hv
    push_cast at h ⊢
    exact h
  obtain ⟨_,ha,hb',hlo,hhi,_⟩ := hb
  obtain ⟨a,c,d,e,f,h⟩ := reduce_sides hs (Packet.root_sq hx0) ht hts hY ha hb' h₁ h₂ h₃ hv' hlo hhi
  refine ⟨hx,ht,hy,hr,hg0,a,c,d,e.trans hY',f,h,?_,?_⟩
  · change x X^(1/2+12*r) = x X^(1/2:ℝ)*(x X^r)^12
    rw [T_power hx0,Real.rpow_add hx0]
    norm_num
  · change x X^(1/2-2*r) = x X^(1/2:ℝ)/(x X^r)^2
    rw [T_power hx0,Real.rpow_sub hx0]
    norm_num

end
end WangDS.Rectangle

end SourceTupleGeometry

/- DoubleSieve5TypeI2ShellSmoothingDerivative -/
section SourceDoubleSieve5TypeI2ShellSmoothingDerivative

/- Adapted from A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Compiler version 4.36.0, in namespace WangDS, with only needed auxiliary estimates. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset Filter DS5Plan
open scoped Classical ContDiff Topology

noncomputable section

private def amplitudeSupport : Set (ℝ × ℝ) :=
  Set.Icc (1 / 2 : ℝ) 3 ×ˢ Set.Icc (1 / 2 : ℝ) 3

private theorem amplitudeSupport_compact : IsCompact amplitudeSupport := isCompact_Icc.prod isCompact_Icc

private def convolveDerivBounds (F G : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range (j + 1), (j.choose i : ℝ) * F i * G (j - i)

private theorem convolveDerivBounds_nonneg {F G : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i)
    (hG : ∀ i, 0 ≤ G i) (j : ℕ) : 0 ≤ convolveDerivBounds F G j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF i)) (hG (j - i))

private def DerivativeEstimate (F : (ℝ × ℝ) → ℂ) (z : ℝ × ℝ) (C : ℕ → ℝ) (R L : ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∀ j, 0 ≤ C j) ∧ 0 ≤ L ∧
    ∀ j, ‖iteratedFDeriv ℝ j F z‖ ≤ C j * R ^ j * L

private theorem DerivativeEstimate.mul {F G : (ℝ × ℝ) → ℂ} {z : ℝ × ℝ}
    {C D : ℕ → ℝ} {R L M : ℝ} (hR : 0 ≤ R)
    (hF : DerivativeEstimate F z C R L) (hG : DerivativeEstimate G z D R M) :
    DerivativeEstimate (fun z => F z * G z) z (convolveDerivBounds C D) R (L * M) := by
  obtain ⟨hf, hC, hL, hf'⟩ := hF
  obtain ⟨hg, hD, hM, hg'⟩ := hG
  exact ⟨hf.mul hg, convolveDerivBounds_nonneg hC hD, mul_nonneg hL hM,
    fun j => derivative_mul_le hf hg hR hL hC z j hf' hg'⟩

private theorem inward_comp_derivatives {g : (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℕ → ℝ, ∀ (z : ℝ × ℝ) (δ lo hi k R : ℝ), z ∈ amplitudeSupport →
      1 ≤ R → |k / δ| ≤ R →
      DerivativeEstimate (fun z => (inwardCut δ lo hi (k * g z) : ℂ)) z C R 1 := by
  obtain ⟨M, hM, hB⟩ := shifted_scaled_comp_bound amplitudeSupport_compact complexTransition_contDiff hg
    complexTransition_derivative_bound
  refine ⟨convolveDerivBounds M M, fun z δ lo hi k R hz hR hk => ?_⟩
  let F (z : ℝ × ℝ) := complexTransition (-lo / δ + k / δ * g z)
  let G (z : ℝ × ℝ) := complexTransition (hi / δ + (-k / δ) * g z)
  have hF : DerivativeEstimate F z M R 1 := by
    have hf : ContDiff ℝ ∞ F :=
      complexTransition_contDiff.comp (contDiff_const.add (contDiff_const.mul hg))
    exact ⟨hf, hM, zero_le_one, fun j => by simpa only [mul_one] using hB j _ _ R z hz hR hk⟩
  have hG : DerivativeEstimate G z M R 1 := by
    have hg' : ContDiff ℝ ∞ G :=
      complexTransition_contDiff.comp (contDiff_const.add (contDiff_const.mul hg))
    have hk' : |(-k) / δ| ≤ R := by rwa [neg_div, abs_neg]
    exact ⟨hg', hM, zero_le_one, fun j => by simpa only [mul_one] using hB j _ _ R z hz hR hk'⟩
  have he : (fun z => (inwardCut δ lo hi (k * g z) : ℂ)) = fun z => F z * G z := by
    funext z
    unfold inwardCut F G complexTransition
    rw [Complex.ofReal_mul, show (k * g z - lo) / δ = -lo / δ + k / δ * g z by ring,
      show (hi - k * g z) / δ = hi / δ + (-k / δ) * g z by ring]
  rw [he]
  simpa only [one_mul] using hF.mul (zero_le_one.trans hR) hG

private theorem scaledLog_comp_derivatives {g : (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℕ → ℝ, ∀ (z : ℝ × ℝ) (D R L : ℝ) (withLog : Bool), z ∈ amplitudeSupport →
      1 ≤ R → 1 ≤ L → |Real.log D| ≤ L →
      DerivativeEstimate (fun z => scaledLog withLog D (g z)) z C R L := by
  obtain ⟨M, hM, hB⟩ := shifted_scaled_comp_bound amplitudeSupport_compact guardedLog_contDiff hg guardedLog_derivative_bound
  refine ⟨fun j => 1 + M j, fun z D R L log nz hR hL hlog => ?_⟩
  have hC (j : ℕ) : 0 ≤ 1 + M j := by positivity [hM j]
  have hL₀ := zero_le_one.trans hL
  have hR₀ := zero_le_one.trans hR
  have hb (j : ℕ) : ‖iteratedFDeriv ℝ j (fun z => guardedLog (g z)) z‖ ≤ M j * R ^ j := by
    simpa using hB j 0 1 R z nz hR (by simpa using hR)
  refine ⟨(scaledLog_contDiff log D).comp hg, hC, hL₀, ?_⟩
  intro j
  cases log with
  | false =>
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero, scaledLog]; nlinarith only [hL, hM 0, mul_nonneg (hM 0) hL₀]
    | succ j => simp [scaledLog, iteratedFDeriv_succ_const]; positivity [hC (j + 1)]
  | true =>
    change ‖iteratedFDeriv ℝ j (fun x => (Real.log D : ℂ) + guardedLog (g x)) z‖ ≤ _
    cases j with
    | zero =>
      have hb₀ := hb 0
      simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hb₀ ⊢
      have h := (norm_add_le (Real.log D : ℂ) (guardedLog (g z))).trans
        (add_le_add (by simpa [Real.norm_eq_abs] using hlog) hb₀)
      nlinarith only [h, mul_le_mul_of_nonneg_left hL (hM 0)]
    | succ j =>
      have hlocal : ContDiffAt ℝ (↑(j + 1 : ℕ)) (fun x => guardedLog (g x)) z :=
        (guardedLog_contDiff.comp hg).contDiffAt.of_le (by exact_mod_cast (le_top : (j + 1 : ℕ∞) ≤ ⊤))
      rw [fun_iteratedFDeriv_add_apply (i := j + 1) (f := fun _ => (Real.log D : ℂ))
        contDiffAt_const hlocal,
        iteratedFDeriv_succ_const, Pi.zero_apply, zero_add]
      refine (hb (j + 1)).trans ?_
      apply (le_mul_of_one_le_right (by positivity [hM (j + 1)]) hL).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR₀ _)) hL₀

set_option maxHeartbeats 800000 in
/-- The single smoothing profile works at every retained modulus and divisor
stratum. The derivative budget is uniform in the cut endpoints and offset. -/
theorem smoothedAmplitude_derivatives (K r : ℝ) (hK : 1 ≤ K) (hr : 0 < r) :
    ∃ Derv : ℕ → ℝ, ∀ (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (β : ℝ),
      3 ≤ X → FixedBox X b K → RetainedSides X b r → x X * |β| ≤ 2 * x X ^ r →
      ∀ n j (z : ℝ × ℝ),
        ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => smoothedAmplitude X b E (x X ^ (-10 * r)) β n z.1 z.2) z‖ ≤
          Derv j * x X ^ (11 * r * j) * L X ^ 2 := by
  let g₁ : (ℝ × ℝ) → ℝ := Prod.fst
  let g₂ : (ℝ × ℝ) → ℝ := Prod.snd
  let g₃ : (ℝ × ℝ) → ℝ := fun z => z.1 * z.2
  have hg₁ : ContDiff ℝ ∞ g₁ := contDiff_fst
  have hg₂ : ContDiff ℝ ∞ g₂ := contDiff_snd
  have hg₃ : ContDiff ℝ ∞ g₃ := contDiff_fst.mul contDiff_snd
  obtain ⟨C₁, h₁⟩ := inward_comp_derivatives hg₁
  obtain ⟨C₂, h₂⟩ := inward_comp_derivatives hg₂
  obtain ⟨C₃, h₃⟩ := inward_comp_derivatives hg₃
  obtain ⟨C₄, h₄⟩ := scaledLog_comp_derivatives hg₁
  obtain ⟨C₅, h₅⟩ := scaledLog_comp_derivatives hg₂
  have he : ContDiff ℝ ∞ e := by
    have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold e
    fun_prop
  obtain ⟨C₆, hC₆, h₆⟩ := shifted_scaled_comp_bound amplitudeSupport_compact he hg₃ phase_derivative_bound
  let C := convolveDerivBounds
    (convolveDerivBounds (convolveDerivBounds
      (convolveDerivBounds (convolveDerivBounds C₁ C₂) C₃) C₄) C₅) C₆
  let Derv (j : ℕ) := max 0 (C j) * (4 * K) ^ j
  refine ⟨Derv, fun X b E β hX hb hs hβ n j z => ?_⟩
  let δ := x X ^ (-10 * r)
  let R := 4 * K * x X ^ (11 * r)
  let U := (n : ℝ) * b.left * b.right
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hl := zero_lt_one.trans_le hb.2.1
  have hw := zero_lt_one.trans_le hb.2.2.1
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx₀ _
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hx (by positivity))
  have hR₀ := zero_le_one.trans hR
  have hD : 0 ≤ Derv j := by dsimp [Derv]; positivity
  by_cases hn : n ∈ dyad X b.short ∧ (n : ℝ) ∈ b.nCut
  · by_cases hz : z ∈ amplitudeSupport
    · have hTR : δ⁻¹ ≤ x X ^ (11 * r) := by
        dsimp [δ]
        rw [← Real.rpow_neg hx₀.le]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have hsideScale (D : ℝ) (hD : 0 < D) : |D / (δ * D)| ≤ R := by
        rw [show D / (δ * D) = δ⁻¹ by field_simp, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
        exact hTR.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      have hU : 0 ≤ U := by dsimp [U]; positivity
      have hU' : U ≤ 2 * K * x X := calc
        _ ≤ 2 * b.short * b.left * b.right :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hn.1).2.2.le hl.le) hw.le
        _ = 2 * (b.short * b.left * b.right) := by ring
        _ ≤ _ := by linarith only [hb.2.2.2.2.1]
      have hprodScale : |U / (δ * x X)| ≤ R := by
        rw [abs_of_nonneg (div_nonneg hU (by positivity))]
        calc
          _ ≤ (2 * K * x X) / (δ * x X) := div_le_div_of_nonneg_right hU' (by positivity)
          _ = 2 * K * δ⁻¹ := by field_simp
          _ ≤ _ := by
            exact mul_le_mul (show 2 * K ≤ 4 * K by linarith) hTR (inv_nonneg.mpr hδ.le) (by positivity)
      have hphaseScale : |β * U| ≤ R := by
        rw [abs_mul, abs_of_nonneg hU]
        calc
          _ ≤ |β| * (2 * K * x X) := mul_le_mul_of_nonneg_left hU' (abs_nonneg _)
          _ = (2 * K) * (x X * |β|) := by ring
          _ ≤ (2 * K) * (2 * x X ^ r) := mul_le_mul_of_nonneg_left hβ (by positivity)
          _ = 4 * K * x X ^ r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (show r ≤ 11 * r by linarith)) (by positivity)
      have hL : 1 ≤ L X := le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hx]))
      have logBound (d : ℝ) (hd : 1 ≤ d) (hdX : d ≤ x X ^ (1 / 2 - 5 * r)) : |Real.log d| ≤ L X := by
        rw [abs_of_nonneg (Real.log_nonneg hd)]
        have hX' : d ≤ x X := hdX.trans
          ((Real.rpow_le_rpow_of_exponent_le hx (show 1 / 2 - 5 * r ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
        exact (Real.log_le_log (zero_lt_one.trans_le hd)
          (hX'.trans (show x X ≤ 2 * x X by linarith only [hx]))).trans (by unfold L; linarith)
      have h₁' := h₁ z (δ * b.left) (max b.left E.leftLo) (min (2 * b.left) E.leftHi) b.left R hz hR (hsideScale _ hl)
      have h₂' := h₂ z (δ * b.right) (max b.right E.rightLo) (min (2 * b.right) E.rightHi) b.right R hz hR (hsideScale _ hw)
      have h₃' := h₃ z (δ * x X) E.productLo E.productHi U R hz hR hprodScale
      have h₄' := h₄ z b.left R (L X) b.leftLog hz hR hL (logBound _ hb.2.1 hs.1)
      have h₅' := h₅ z b.right R (L X) b.rightLog hz hR hL (logBound _ hb.2.2.1 hs.2.1)
      have h₆' : DerivativeEstimate (fun z => e ((β * U) * g₃ z)) z C₆ R 1 :=
        ⟨he.comp (contDiff_const.mul hg₃), hC₆, zero_le_one,
          fun j => by simpa using h₆ j 0 (β * U) R z hz hR hphaseScale⟩
      have h := (((((h₁'.mul hR₀ h₂').mul hR₀ h₃').mul hR₀ h₄').mul hR₀ h₅').mul hR₀ h₆').2.2.2 j
      simp only [one_mul, mul_one] at h
      have eqP (s : ℝ × ℝ) : (n : ℝ) * (b.left * s.1) * (b.right * s.2) = U * g₃ s := by
        unfold U g₃
        ring
      have eqE (s : ℝ × ℝ) : β * (U * g₃ s) = (β * U) * g₃ s := by ring
      simp_rw [smoothedAmplitude, ite_eq_left hn, boxTaper, eqP, eqE, Complex.ofReal_mul]
      refine h.trans ?_
      calc
        _ ≤ max 0 (C j) * R ^ j * (L X * L X) := by
          apply mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 0 (C j)) (pow_nonneg hR₀ j)) (by positivity)
        _ = _ := by
          unfold R Derv
          rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le, pow_two]
          ring
    · have hz' : ∀ᶠ s in 𝓝 z, s ∉ amplitudeSupport :=
        amplitudeSupport_compact.isClosed.isOpen_compl.mem_nhds hz
      have h0 : (fun s : ℝ × ℝ => smoothedAmplitude X b E δ β n s.1 s.2) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hz'] with s h
        apply smoothedAmplitude_support hδ hl hw
        simpa only [amplitudeSupport, Set.mem_prod, not_and_or] using h
      rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simpa [norm_iteratedFDeriv_zero] using show 0 ≤ Derv 0 * x X ^ (11 * r * (0 : ℕ)) * L X ^ 2 by positivity
      | succ j => simp; positivity
  · simp [smoothedAmplitude, hn]
    cases j with
    | zero => simp; positivity
    | succ j => simp; positivity

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellSmoothingDerivative
