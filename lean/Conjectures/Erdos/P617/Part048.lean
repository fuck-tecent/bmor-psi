import Mathlib
import Conjectures.Erdos.P617.Part047
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! Signed coefficients and the final interval of a box. -/

namespace Bounty

/- Sharing a coefficient grid and subdividing the last interval -/

namespace Bits

/- Use a sign and magnitude for the large intermediate integers. The map
   FastWord.read below verifies every operation against IntWord. -/
inductive SignedDigit where
  | pos (v : Nat)
  | neg (v : Nat)

namespace SignedDigit

def diff (a b : Nat) : SignedDigit := bif Nat.ble b a then pos (Nat.sub a b) else neg (Nat.sub b a)
def add : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => pos (Nat.add a b)
  | neg a, neg b => neg (Nat.add a b)
  | pos a, neg b => diff a b
  | neg a, pos b => diff b a
def sub : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => diff a b
  | neg a, neg b => diff b a
  | pos a, neg b => pos (Nat.add a b)
  | neg a, pos b => neg (Nat.add a b)
def mul : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => pos (Nat.mul a b)
  | neg a, neg b => pos (Nat.mul a b)
  | pos a, neg b => neg (Nat.mul a b)
  | neg a, pos b => neg (Nat.mul a b)
def liftN (k : Nat) : SignedDigit → SignedDigit
  | pos a => pos (Nat.add a (Nat.shiftLeft a k))
  | neg a => neg (Nat.add a (Nat.shiftLeft a k))
def withMask (m : Nat) : SignedDigit → Nat
  | pos a => Nat.add m a
  | neg a => Nat.sub m a
end SignedDigit

structure FastWord where
  size : Nat
  val : SignedDigit

def FastWord.plus (p q : FastWord) : FastWord := ⟨Nat.add p.size q.size,p.val.add q.val⟩
def FastWord.minus (p q : FastWord) : FastWord := ⟨Nat.add p.size q.size,p.val.sub q.val⟩
def FastWord.times (p q : FastWord) : FastWord := ⟨Nat.mul p.size q.size,p.val.mul q.val⟩
def FastWord.const (m : Nat) : FastWord := ⟨m,SignedDigit.pos m⟩
def FastWord.aff (b u L H : Nat) : FastWord :=
  ⟨Nat.add L H,SignedDigit.pos (Nat.add L (Nat.shiftLeft H (Nat.mul (Nat.succ b) u)))⟩
def FastWord.bump (p : FastWord) (b u : Nat) : FastWord :=
  ⟨Nat.add p.size p.size,SignedDigit.liftN (Nat.mul (Nat.succ b) u) p.val⟩
def FastWord.pass (b n : Nat) (p : FastWord) : Bool :=
  let m := mask b n
  Nat.ble (Nat.succ p.size) (mid b) && ((m &&& (p.val.withMask m)) == m)

namespace SignedDigit

def value : SignedDigit → ℤ
  | pos n => n
  | neg n => -(n:ℤ)

theorem difference (a b : ℕ) : (diff a b).value = (a:ℤ)-b := by
  by_cases h : b ≤ a
  · rw [diff,Nat.ble_eq_true_of_le h]
    change ((a-b:ℕ):ℤ) = _
    omega
  · have hb : Nat.ble b a = false := by
      cases t : Nat.ble b a with
      | false => rfl
      | true => exact False.elim (h (Nat.le_of_ble_eq_true t))
    rw [diff,hb]
    change -((b-a:ℕ):ℤ) = _
    omega

theorem sum (p q : SignedDigit) : (p.add q).value=p.value+q.value := by
  cases p <;> cases q <;> simp only [add,difference] <;> simp [value] <;> omega

theorem subtr (p q : SignedDigit) : (p.sub q).value=p.value-q.value := by
  cases p <;> cases q <;> simp only [sub,difference] <;> simp [value] <;> omega

theorem product (p q : SignedDigit) : (p.mul q).value=p.value*q.value := by
  cases p <;> cases q <;> simp [mul,value]

theorem increase (k : ℕ) (p : SignedDigit) :
    (p.liftN k).value=p.value+(p.value <<< k) := by
  cases p <;> simp [liftN,value,Int.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

theorem masked (m : ℕ) (p : SignedDigit) :
    p.withMask m = (p.value + (m:ℤ)).toNat := by
  cases p <;> simp [withMask,value] <;> omega

end SignedDigit

namespace FastWord

def read (p : FastWord) : IntWord := ⟨p.size,p.val.value⟩

theorem sum (p q : FastWord) : (p.plus q).read=p.read.plus q.read := by
  simp [read,plus,IntWord.plus,SignedDigit.sum]

theorem subtr (p q : FastWord) : (p.minus q).read=p.read.minus q.read := by
  simp [read,minus,IntWord.minus,SignedDigit.subtr]

theorem product (p q : FastWord) : (p.times q).read=p.read.times q.read := by
  simp [read,times,IntWord.times,SignedDigit.product]

theorem increase (p : FastWord) (b u : ℕ) : (p.bump b u).read=p.read.bump b u := by
  simp [read,bump,IntWord.bump,SignedDigit.increase]

theorem passed {p : FastWord} {b m : ℕ} (h : pass b m p = true) :
    IntWord.pass b m p.read = true := by
  unfold pass at h
  have arg := Bool.and_eq_true_iff.mp h
  have size := Nat.le_of_ble_eq_true arg.1
  have test := arg.2
  simp only [SignedDigit.masked] at test
  simp only [IntWord.pass,read,Bool.and_eq_true]
  exact ⟨decide_eq_true (show p.size < mid b from size),test⟩

end FastWord

variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ}
    {p q : FastWord} {y z : ℝ} {a b m r D : ℕ}

def SR (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : FastWord) (a : ℕ) (y : ℝ) : Prop := QR x s b d p.read a y

theorem SR.add (h : SR x s b d p a y) (h' : SR x s b e q a z) (eq : e=d) :
    SR x s b d (p.plus q) a (y+z) := by
  unfold SR at *
  rw [FastWord.sum]
  exact h.add h' eq

theorem SR.sub (h : SR x s b d p a y) (h' : SR x s b e q a z) (eq : e=d) :
    SR x s b d (p.minus q) a (y-z) := by
  unfold SR at *
  rw [FastWord.subtr]
  exact h.sub h' eq

theorem SR.mul (h : SR x s b d p a y) (h' : SR x s b e q m z) :
    SR x s b (d+e) (p.times q) (a*m) (y*z) := by
  unfold SR at *
  rw [FastWord.product]
  exact h.mul h'

theorem SR.scale (h : SR x s b d p a y) (m : ℕ) :
    SR x s b d (p.times (FastWord.const m)) (a*m) y := by
  unfold SR at *
  rw [FastWord.product]
  exact h.scale m

theorem SR.lift (h : SR x s b d p a y) (i : Fin n) :
    SR x s b (d + unit i) (p.bump b (s i)) a y := by
  unfold SR at *
  rw [FastWord.increase]
  exact h.lift i

theorem SR.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    SR x s b 0 (FastWord.const m) a y := QR.atom m a y h

theorem SR.yes (h : SR x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : FastWord.pass b m p = true) : 0 ≤ y :=
  QR.yes h hg hx pa (FastWord.passed ok)

lemma Inside.signedWord {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      SR t s b (unit i) (FastWord.aff b (s i) (B i).1 (B i).2) D (x i) :=
  h.compressed s b

end Bits


namespace Bits

/-- A common grid can be used for several polynomials of different degrees.
The order only controls the layout of the digits. -/
lemma Grid.reorder {n m : ℕ} {s d : Fin n → ℕ}
    (p q : Fin n → Fin n) (e : Fin n → ℕ)
    (hp : ∀ i, p (q i) = i) (hq : ∀ i, q (p i) = i)
    (hd : ∀ i, d (p i) ≤ e i)
    (g : Grid (fun i => s (p i)) e m) : Grid s d m := by
  let σ : Equiv.Perm (Fin n) := ⟨p,q,hq,hp⟩
  have hc (u : Fin n → ℕ) : code (fun i => s (p i)) (fun i => u (p i)) = code s u :=
    Equiv.sum_comp σ (fun i => s i * u i)
  have bound {u : Fin n → ℕ} (hu : u ≤ d) : (fun i => u (p i)) ≤ e :=
    fun i => (hu (p i)).trans (hd i)
  constructor
  · intro u hu
    rw [← hc]
    exact g.fits (bound hu)
  · intro u v hu hv he
    rw [← hc u, ← hc v] at he
    have eq := g.inj (bound hu) (bound hv) he
    funext i
    simpa only [hp] using congrFun eq (q i)

/-- For the last subdivision, hold the other coordinates fixed. Each
fork now partitions just one real interval, regardless of its index. -/
def Tree.slice {n : ℕ} (test : Pair → ℕ → Bool) : Tree n → ℕ → ℕ → Bool
  | .leaf i, l, h => test (l,h) i
  | .fork _ m a b, l, h => slice test a l m && slice test b m h

lemma Tree.point {n : ℕ} {test : Pair → ℕ → Bool} (t : Tree n)
    {l h : ℕ} (x : ℝ) (lo : (l:ℝ) ≤ x) (hi : x ≤ (h:ℝ))
    (ok : t.slice test l h = true) :
    ∃ I i, ((I.1:ℝ) ≤ x ∧ x ≤ (I.2:ℝ)) ∧ test I i = true := by
  induction t generalizing l h with
  | leaf i => exact ⟨(l,h),i,⟨lo,hi⟩,ok⟩
  | fork j m a b ha hb =>
    have w := Bool.and_eq_true_iff.mp ok
    rcases le_total x (m:ℝ) with hm|hm
    · exact ha lo hm w.1
    · exact hb hm hi w.2

end Bits

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Gale.Soar
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)








def soar0On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))
  let a49 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a82 := FastWord.const 0x61a7
  let a95 := ((((((((FastWord.const 31).times a27).times a15).times a46).times (FastWord.const 50)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a82.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60)
  let a96 := FastWord.const 1
  let a101 := (FastWord.const gW).times a3
  let a102 := a101.times a15
  let a105 := (FastWord.const gV).times a3
  let a111 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a119 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a124 := (((a111.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a119.bump b 15)
  let a165 := (((a95.times (FastWord.const 0x5d21dba000)).minus ((((a54.times (FastWord.const 2)).plus (a62.times a96)).times ((((((((((a1.times a102).times a105).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a105.times a105).times a124)).times a59).bump b 60).plus ((((((a101.times a101).times a15).times a46).times (FastWord.const 0x186a0)).bump b 15).bump b 15))).bump b 1)).bump b 60).minus ((((((((FastWord.const gM).times a3).times (a27.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46)))).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 15).bump b 3)
  let a167 := (FastWord.const gU).times a3
  let a174 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a177 := ((a174.times (FastWord.const 1000)).bump b 60).plus a34
  let a178 := a27.times a177
  let a182 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a178.bump b 3)
  let a208 := (FastWord.const rX).times a3
  let a230 := a62.times ((FastWord.const rY).times a3)
  let a245 := ((a54.times a208).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a52.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a208).bump b 240))).plus ((a230.times ((((((a52.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a96).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a254 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a285 := ((a17.times (((a245.times (FastWord.const 20)).bump b 3).plus ((((a1.times a54).times a208).plus a230).times ((((((a102.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a105.times ((a124.bump b 240).minus a254)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a111.minus a49).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a119).bump b 15)).bump b 240).minus a254)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a303 := (((a165.plus ((((((a54.times a167).times (((((a1.times a182).times a59).times (FastWord.const 20)).bump b 60).minus ((a167.times ((((((a178.times a177).minus ((((a27.times a174).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).times (FastWord.const 20)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 0x4a817c800)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a285.bump b 60).plus ((((((((((a1.times a17).times a167).times a54).times a208).times a182).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a306 := (FastWord.const rP).times a3
  FastWord.pass b 960 ((a25.times a303).minus (((((((((((a17.times ((((a6.minus a306).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a82.times ((FastWord.const rO).times a3)))).times a25).plus ((a306.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 0x8e1bc9bf040000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240))

def soar0 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar0On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar0_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar0 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 5
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 0x2e90edd000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 0x186a0
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 0x186a0
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 0x2540be400
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 0x56bc75e2d63100000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 50
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p83 := p82.mul p17
  have p84 := p15.scale 0x2540be400
  have p85 := p84.lift 1
  have p86 := p85.sub p83 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.scale 0x2540be400
  have p89 := p88.lift 0
  have p90 := p89.lift 0
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 3
  have p95 := p80.sub p94 (by decide +kernel)
  have p96 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p97 := p62.mul p96
  have p98 := p54.scale 2
  have p99 := p98.add p97 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p101 := p100.mul p3
  have p102 := p101.mul p15
  have p103 := p1.mul p102
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p105 := p104.mul p3
  have p106 := p103.mul p105
  have p107 := p105.mul p105
  have p108 := p0.scale 0x2540be400
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.sub p17 (by decide +kernel)
  have p112 := p27.mul p15
  have p113 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p114 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p115 := p114.mul p15
  have p116 := p113.scale 0x13880
  have p117 := p116.lift 2
  have p118 := p117.add p115 (by decide +kernel)
  have p119 := p112.mul p118
  have p120 := p111.scale 0x1e8480
  have p121 := p120.lift 0
  have p122 := p121.lift 2
  have p123 := p119.lift 1
  have p124 := p122.add p123 (by decide +kernel)
  have p125 := p107.mul p124
  have p126 := p106.scale 0x2e90edd000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.add p125 (by decide +kernel)
  have p131 := p130.mul p59
  have p132 := p101.mul p101
  have p133 := p132.mul p15
  have p134 := p133.mul p46
  have p135 := p131.lift 3
  have p136 := p134.scale 0x186a0
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p135.add p138 (by decide +kernel)
  have p140 := p99.mul p139
  have p141 := p95.scale 0x5d21dba000
  have p142 := p140.lift 0
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p145 := p144.mul p3
  have p146 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p147 := p146.scale 0x1388
  have p148 := p147.lift 3
  have p149 := p148.add p34 (by decide +kernel)
  have p150 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p151 := p150.mul p46
  have p152 := p149.scale 0x1d1a94a2000
  have p153 := p152.lift 0
  have p154 := p153.lift 2
  have p155 := p154.lift 2
  have p156 := p155.add p151 (by decide +kernel)
  have p157 := p27.mul p156
  have p158 := p145.mul p157
  have p159 := p158.mul p34
  have p160 := p143.lift 3
  have p161 := p159.scale 0x77359400
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p160.sub p164 (by decide +kernel)
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p167 := p166.mul p3
  have p168 := p54.mul p167
  have p169 := p15.lift 0
  have p170 := p27.lift 2
  have p171 := p169.add p170 (by decide +kernel)
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p173 := p30.scale 100
  have p174 := p173.add p172 (by decide +kernel)
  have p175 := p174.scale 1000
  have p176 := p175.lift 3
  have p177 := p176.add p34 (by decide +kernel)
  have p178 := p27.mul p177
  have p179 := p171.scale 0x186a0
  have p180 := p179.lift 3
  have p181 := p178.lift 2
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p1.mul p182
  have p184 := p183.mul p59
  have p185 := p178.mul p177
  have p186 := p27.mul p174
  have p187 := p186.scale 0x5f5e100
  have p188 := p187.lift 3
  have p189 := p188.lift 3
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p190.scale 20
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p46.lift 3
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := p167.mul p195
  have p197 := p184.scale 20
  have p198 := p197.lift 3
  have p199 := p196.lift 1
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p168.mul p200
  have p202 := p201.scale 0x4a817c800
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p165.add p205 (by decide +kernel)
  have p207 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p208 := p207.mul p3
  have p209 := p54.mul p208
  have p210 := p52.mul p59
  have p211 := p210.lift 4
  have p212 := p11.scale 0x2540be400
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p1.mul p216
  have p218 := p27.mul p17
  have p219 := p52.scale 0x2540be400
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.add p218 (by decide +kernel)
  have p223 := p222.mul p208
  have p224 := p217.scale 0x186a0
  have p225 := p223.lift 4
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p209.mul p226
  have p228 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p229 := p228.mul p3
  have p230 := p62.mul p229
  have p231 := p17.mul p96
  have p232 := p52.scale 0x30d40
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p231.lift 0
  have p236 := p234.sub p235 (by decide +kernel)
  have p237 := p236.lift 4
  have p238 := p11.scale 0x30d40
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 2
  have p242 := p237.sub p241 (by decide +kernel)
  have p243 := p230.mul p242
  have p244 := p243.scale 0x12a05f200
  have p245 := p227.add p244 (by decide +kernel)
  have p246 := p1.mul p54
  have p247 := p246.mul p208
  have p248 := p247.add p230 (by decide +kernel)
  have p249 := p124.lift 4
  have p250 := p11.scale 0x2e90edd000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p249.sub p254 (by decide +kernel)
  have p256 := p105.mul p255
  have p257 := p102.scale 0x2e90edd000
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p260.lift 4
  have p262 := p261.add p256 (by decide +kernel)
  have p263 := p248.mul p262
  have p264 := p245.scale 20
  have p265 := p264.lift 2
  have p266 := p265.add p263 (by decide +kernel)
  have p267 := p17.mul p266
  have p268 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p269 := p268.mul p3
  have p270 := p269.mul p11
  have p271 := p111.sub p49 (by decide +kernel)
  have p272 := p1.mul p119
  have p273 := p271.scale 0x1e8480
  have p274 := p273.lift 0
  have p275 := p274.lift 2
  have p276 := p272.lift 1
  have p277 := p275.add p276 (by decide +kernel)
  have p278 := p277.lift 4
  have p279 := p278.sub p254 (by decide +kernel)
  have p280 := p270.mul p279
  have p281 := p267.lift 4
  have p282 := p280.scale 0x38d7ea4c68000
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p281.add p284 (by decide +kernel)
  have p286 := p1.mul p17
  have p287 := p286.mul p167
  have p288 := p287.mul p54
  have p289 := p288.mul p208
  have p290 := p289.mul p182
  have p291 := p285.lift 3
  have p292 := p290.scale 0x1e8480
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 4
  have p297 := p291.add p296 (by decide +kernel)
  have p298 := p206.lift 4
  have p299 := p298.lift 4
  have p300 := p297.scale 2
  have p301 := p300.lift 0
  have p302 := p301.lift 3
  have p303 := p299.add p302 (by decide +kernel)
  have p304 := p25.mul p303
  have p305 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p306 := p305.mul p3
  have p307 := p6.sub p306 (by decide +kernel)
  have p308 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p309 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p310 := p309.mul p3
  have p311 := p82.mul p310
  have p312 := p308.scale 0x186a0
  have p313 := p312.add p311 (by decide +kernel)
  have p314 := p307.mul p313
  have p315 := p314.mul p25
  have p316 := p306.mul p21
  have p317 := p316.scale 0x2540be400
  have p318 := p315.add p317 (by decide +kernel)
  have p319 := p17.mul p318
  have p320 := p319.scale 0x8e1bc9bf040000
  have p321 := p320.lift 0
  have p322 := p321.lift 0
  have p323 := p322.lift 1
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 3
  have p327 := p326.lift 3
  have p328 := p327.lift 4
  have p329 := p328.lift 4
  have p330 := p304.sub p329 (by decide +kernel)
  refine p330.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar1On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))
  let a49 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a82 := FastWord.const 0x61a7
  let a95 := ((((((((FastWord.const 31).times a27).times a15).times a46).times (FastWord.const 50)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a82.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60)
  let a96 := FastWord.const 1
  let a101 := (FastWord.const gW).times a3
  let a102 := a101.times a15
  let a105 := (FastWord.const gV).times a3
  let a111 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a119 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a124 := (((a111.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a119.bump b 15)
  let a145 := (FastWord.const gM).times a3
  let a157 := a27.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46))
  let a165 := (((a95.times (FastWord.const 0x5d21dba000)).minus ((((a54.times (FastWord.const 2)).plus (a62.times a96)).times ((((((((((a1.times a102).times a105).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a105.times a105).times a124)).times a59).bump b 60).plus ((((((a101.times a101).times a15).times a46).times (FastWord.const 0x186a0)).bump b 15).bump b 15))).bump b 1)).bump b 60).minus ((((((a145.times a157).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 15).bump b 3)
  let a167 := (FastWord.const gU).times a3
  let a174 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a177 := ((a174.times (FastWord.const 1000)).bump b 60).plus a34
  let a178 := a27.times a177
  let a182 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a178.bump b 3)
  let a208 := (FastWord.const rX).times a3
  let a229 := (FastWord.const rY).times a3
  let a230 := a62.times a229
  let a245 := ((a54.times a208).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a52.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a208).bump b 240))).plus ((a230.times ((((((a52.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a96).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a246 := a1.times a54
  let a254 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a285 := ((a17.times (((a245.times (FastWord.const 20)).bump b 3).plus (((a246.times a208).plus a230).times ((((((a102.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a105.times ((a124.bump b 240).minus a254)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a111.minus a49).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a119).bump b 15)).bump b 240).minus a254)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a286 := a1.times a17
  let a303 := (((a165.plus ((((((a54.times a167).times (((((a1.times a182).times a59).times (FastWord.const 20)).bump b 60).minus ((a167.times ((((((a178.times a177).minus ((((a27.times a174).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).times (FastWord.const 20)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 0x4a817c800)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a285.bump b 60).plus (((((((((a286.times a167).times a54).times a208).times a182).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a344 := ((((a10.plus a145).times a157).bump b 15).minus (((((a54.times a27).times (((((a1.times a59).bump b 60).plus (((a34.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus ((a286.times a208).bump b 60))).times (FastWord.const 200)).bump b 1).bump b 3)).minus ((((a62.times ((((((a59.bump b 1).minus (((a52.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a96).times (FastWord.const 0xc350)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus (((a17.times a229).bump b 1).bump b 60))).times (FastWord.const 0x1312d00)).bump b 1).bump b 3)
  let a362 := (FastWord.const rP).times a3
  let a389 := ((((((((a17.times ((((a6.minus a362).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a82.times ((FastWord.const rO).times a3)))).times a25).plus ((a362.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 200)).bump b 1).bump b 1).bump b 3).bump b 60).bump b 60).plus ((((((a362.times a10).times a17).times a157).times a34).bump b 15).bump b 240)).times (FastWord.const 0xb5e620f48000)
  FastWord.pass b 960 ((a25.times (a303.plus (((((((a344.minus (((((((a246.times a167).times a178).times (FastWord.const 0x1312d00)).bump b 1).bump b 15).bump b 3).bump b 3)).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 3).bump b 240).bump b 240))).minus ((((a389.bump b 15).bump b 3).bump b 240).bump b 240))

def soar1 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar1On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar1_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar1 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 5
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 0x2e90edd000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 0x186a0
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 0x186a0
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 0x2540be400
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 0x56bc75e2d63100000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 50
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p83 := p82.mul p17
  have p84 := p15.scale 0x2540be400
  have p85 := p84.lift 1
  have p86 := p85.sub p83 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.scale 0x2540be400
  have p89 := p88.lift 0
  have p90 := p89.lift 0
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 3
  have p95 := p80.sub p94 (by decide +kernel)
  have p96 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p97 := p62.mul p96
  have p98 := p54.scale 2
  have p99 := p98.add p97 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p101 := p100.mul p3
  have p102 := p101.mul p15
  have p103 := p1.mul p102
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p105 := p104.mul p3
  have p106 := p103.mul p105
  have p107 := p105.mul p105
  have p108 := p0.scale 0x2540be400
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.sub p17 (by decide +kernel)
  have p112 := p27.mul p15
  have p113 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p114 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p115 := p114.mul p15
  have p116 := p113.scale 0x13880
  have p117 := p116.lift 2
  have p118 := p117.add p115 (by decide +kernel)
  have p119 := p112.mul p118
  have p120 := p111.scale 0x1e8480
  have p121 := p120.lift 0
  have p122 := p121.lift 2
  have p123 := p119.lift 1
  have p124 := p122.add p123 (by decide +kernel)
  have p125 := p107.mul p124
  have p126 := p106.scale 0x2e90edd000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.add p125 (by decide +kernel)
  have p131 := p130.mul p59
  have p132 := p101.mul p101
  have p133 := p132.mul p15
  have p134 := p133.mul p46
  have p135 := p131.lift 3
  have p136 := p134.scale 0x186a0
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p135.add p138 (by decide +kernel)
  have p140 := p99.mul p139
  have p141 := p95.scale 0x5d21dba000
  have p142 := p140.lift 0
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p145 := p144.mul p3
  have p146 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p147 := p146.scale 0x1388
  have p148 := p147.lift 3
  have p149 := p148.add p34 (by decide +kernel)
  have p150 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p151 := p150.mul p46
  have p152 := p149.scale 0x1d1a94a2000
  have p153 := p152.lift 0
  have p154 := p153.lift 2
  have p155 := p154.lift 2
  have p156 := p155.add p151 (by decide +kernel)
  have p157 := p27.mul p156
  have p158 := p145.mul p157
  have p159 := p158.mul p34
  have p160 := p143.lift 3
  have p161 := p159.scale 0x77359400
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p160.sub p164 (by decide +kernel)
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p167 := p166.mul p3
  have p168 := p54.mul p167
  have p169 := p15.lift 0
  have p170 := p27.lift 2
  have p171 := p169.add p170 (by decide +kernel)
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p173 := p30.scale 100
  have p174 := p173.add p172 (by decide +kernel)
  have p175 := p174.scale 1000
  have p176 := p175.lift 3
  have p177 := p176.add p34 (by decide +kernel)
  have p178 := p27.mul p177
  have p179 := p171.scale 0x186a0
  have p180 := p179.lift 3
  have p181 := p178.lift 2
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p1.mul p182
  have p184 := p183.mul p59
  have p185 := p178.mul p177
  have p186 := p27.mul p174
  have p187 := p186.scale 0x5f5e100
  have p188 := p187.lift 3
  have p189 := p188.lift 3
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p190.scale 20
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p46.lift 3
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := p167.mul p195
  have p197 := p184.scale 20
  have p198 := p197.lift 3
  have p199 := p196.lift 1
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p168.mul p200
  have p202 := p201.scale 0x4a817c800
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p165.add p205 (by decide +kernel)
  have p207 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p208 := p207.mul p3
  have p209 := p54.mul p208
  have p210 := p52.mul p59
  have p211 := p210.lift 4
  have p212 := p11.scale 0x2540be400
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p1.mul p216
  have p218 := p27.mul p17
  have p219 := p52.scale 0x2540be400
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.add p218 (by decide +kernel)
  have p223 := p222.mul p208
  have p224 := p217.scale 0x186a0
  have p225 := p223.lift 4
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p209.mul p226
  have p228 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p229 := p228.mul p3
  have p230 := p62.mul p229
  have p231 := p17.mul p96
  have p232 := p52.scale 0x30d40
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p231.lift 0
  have p236 := p234.sub p235 (by decide +kernel)
  have p237 := p236.lift 4
  have p238 := p11.scale 0x30d40
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 2
  have p242 := p237.sub p241 (by decide +kernel)
  have p243 := p230.mul p242
  have p244 := p243.scale 0x12a05f200
  have p245 := p227.add p244 (by decide +kernel)
  have p246 := p1.mul p54
  have p247 := p246.mul p208
  have p248 := p247.add p230 (by decide +kernel)
  have p249 := p124.lift 4
  have p250 := p11.scale 0x2e90edd000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p249.sub p254 (by decide +kernel)
  have p256 := p105.mul p255
  have p257 := p102.scale 0x2e90edd000
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p260.lift 4
  have p262 := p261.add p256 (by decide +kernel)
  have p263 := p248.mul p262
  have p264 := p245.scale 20
  have p265 := p264.lift 2
  have p266 := p265.add p263 (by decide +kernel)
  have p267 := p17.mul p266
  have p268 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p269 := p268.mul p3
  have p270 := p269.mul p11
  have p271 := p111.sub p49 (by decide +kernel)
  have p272 := p1.mul p119
  have p273 := p271.scale 0x1e8480
  have p274 := p273.lift 0
  have p275 := p274.lift 2
  have p276 := p272.lift 1
  have p277 := p275.add p276 (by decide +kernel)
  have p278 := p277.lift 4
  have p279 := p278.sub p254 (by decide +kernel)
  have p280 := p270.mul p279
  have p281 := p267.lift 4
  have p282 := p280.scale 0x38d7ea4c68000
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p281.add p284 (by decide +kernel)
  have p286 := p1.mul p17
  have p287 := p286.mul p167
  have p288 := p287.mul p54
  have p289 := p288.mul p208
  have p290 := p289.mul p182
  have p291 := p285.lift 3
  have p292 := p290.scale 0x1e8480
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 4
  have p297 := p291.add p296 (by decide +kernel)
  have p298 := p206.lift 4
  have p299 := p298.lift 4
  have p300 := p297.scale 2
  have p301 := p300.lift 0
  have p302 := p301.lift 3
  have p303 := p299.add p302 (by decide +kernel)
  have p304 := p10.add p145 (by decide +kernel)
  have p305 := p304.mul p157
  have p306 := p54.mul p27
  have p307 := p1.mul p59
  have p308 := p307.lift 3
  have p309 := p34.scale 0x186a0
  have p310 := p309.lift 1
  have p311 := p310.lift 2
  have p312 := p308.add p311 (by decide +kernel)
  have p313 := p286.mul p208
  have p314 := p312.scale 0x186a0
  have p315 := p313.lift 3
  have p316 := p314.add p315 (by decide +kernel)
  have p317 := p306.mul p316
  have p318 := p305.lift 1
  have p319 := p317.scale 200
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.sub p321 (by decide +kernel)
  have p323 := p59.lift 0
  have p324 := p52.scale 0x186a0
  have p325 := p324.lift 1
  have p326 := p325.lift 2
  have p327 := p323.sub p326 (by decide +kernel)
  have p328 := p34.mul p96
  have p329 := p327.lift 3
  have p330 := p328.scale 0xc350
  have p331 := p330.lift 0
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p329.add p333 (by decide +kernel)
  have p335 := p17.mul p229
  have p336 := p334.scale 0x186a0
  have p337 := p335.lift 0
  have p338 := p337.lift 3
  have p339 := p336.add p338 (by decide +kernel)
  have p340 := p62.mul p339
  have p341 := p340.scale 0x1312d00
  have p342 := p341.lift 0
  have p343 := p342.lift 2
  have p344 := p322.sub p343 (by decide +kernel)
  have p345 := p246.mul p167
  have p346 := p345.mul p178
  have p347 := p346.scale 0x1312d00
  have p348 := p347.lift 0
  have p349 := p348.lift 1
  have p350 := p349.lift 2
  have p351 := p350.lift 2
  have p352 := p344.sub p351 (by decide +kernel)
  have p353 := p352.mul p34
  have p354 := p353.scale 0x77359400
  have p355 := p354.lift 1
  have p356 := p355.lift 2
  have p357 := p356.lift 4
  have p358 := p357.lift 4
  have p359 := p303.add p358 (by decide +kernel)
  have p360 := p25.mul p359
  have p361 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p362 := p361.mul p3
  have p363 := p6.sub p362 (by decide +kernel)
  have p364 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p365 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p366 := p365.mul p3
  have p367 := p82.mul p366
  have p368 := p364.scale 0x186a0
  have p369 := p368.add p367 (by decide +kernel)
  have p370 := p363.mul p369
  have p371 := p370.mul p25
  have p372 := p362.mul p21
  have p373 := p372.scale 0x2540be400
  have p374 := p371.add p373 (by decide +kernel)
  have p375 := p17.mul p374
  have p376 := p362.mul p10
  have p377 := p376.mul p17
  have p378 := p377.mul p157
  have p379 := p378.mul p34
  have p380 := p375.scale 200
  have p381 := p380.lift 0
  have p382 := p381.lift 0
  have p383 := p382.lift 2
  have p384 := p383.lift 3
  have p385 := p384.lift 3
  have p386 := p379.lift 1
  have p387 := p386.lift 4
  have p388 := p385.add p387 (by decide +kernel)
  have p389 := p388.scale 0xb5e620f48000
  have p390 := p389.lift 1
  have p391 := p390.lift 2
  have p392 := p391.lift 4
  have p393 := p392.lift 4
  have p394 := p360.sub p393 (by decide +kernel)
  refine p394.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar2On (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a31 := FastWord.aff b 60 A3.1 A3.2
  let a36 := FastWord.const capB
  let a58 := a29.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a31).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times (a15.times (((((a36.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a29.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a31).bump b 3)))))))
  let a61 := (FastWord.const gS).times a3
  let a63 := (FastWord.const rX).times a3
  let a85 := FastWord.const 1
  let a96 := (((((FastWord.const gM).times a3).plus a4).times a58).minus ((((((a61.times a63).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a31.bump b 3))).times (FastWord.const 0x1312d00)).bump b 1).bump b 3)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a31.times a85).bump b 1).bump b 3))).times (FastWord.const 0xe8d4a51000)).bump b 1).bump b 3)
  let a117 := (FastWord.const rP).times a3
  let a131 := ((a25.times (a96.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a61).times a63).times (a29.times (((((a36.times (FastWord.const 100)).plus (FastWord.const 9)).times (FastWord.const 1000)).bump b 60).plus a31))).times (FastWord.const 200)).bump b 1).bump b 3).bump b 3))).times (FastWord.const 0x30d40)).plus (((((a6.minus a117).times ((a85.times (FastWord.const 0x186a0)).plus (a85.times ((FastWord.const rO).times a3)))).times a25).plus ((a117.times a21).times (FastWord.const 0x30d40))).times a58)
  FastWord.pass b 960 a131

def soar2 (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  soar2On gY rJ rT gM capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar2_ok (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) : Proves 5 0x186a0 (soar2 gY rJ rT gM capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p38 := p37.mul p15
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p40 := p39.mul p31
  have p41 := p38.scale 5
  have p42 := p41.lift 3
  have p43 := p40.lift 2
  have p44 := p42.add p43 (by decide +kernel)
  have p45 := p29.mul p44
  have p46 := p36.scale 0x2e90edd000
  have p47 := p46.lift 0
  have p48 := p47.lift 2
  have p49 := p48.lift 3
  have p50 := p49.add p45 (by decide +kernel)
  have p51 := p15.mul p50
  have p52 := p35.mul p51
  have p53 := p34.scale 0x1d1a94a2000
  have p54 := p53.lift 0
  have p55 := p54.lift 2
  have p56 := p55.lift 2
  have p57 := p56.add p52 (by decide +kernel)
  have p58 := p29.mul p57
  have p59 := p28.mul p58
  have p60 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p61 := p60.mul p3
  have p62 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p63 := p62.mul p3
  have p64 := p61.mul p63
  have p65 := p64.mul p29
  have p66 := p6.lift 2
  have p67 := p66.add p15 (by decide +kernel)
  have p68 := p1.mul p67
  have p69 := p68.lift 3
  have p70 := p31.lift 2
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p65.mul p71
  have p73 := p72.scale 0x1312d00
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p59.sub p75 (by decide +kernel)
  have p77 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p78 := p77.mul p3
  have p79 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p80 := p79.mul p3
  have p81 := p78.mul p80
  have p82 := p15.lift 0
  have p83 := p29.lift 2
  have p84 := p82.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p86 := p31.mul p85
  have p87 := p84.scale 2
  have p88 := p87.lift 3
  have p89 := p86.lift 0
  have p90 := p89.lift 2
  have p91 := p88.add p90 (by decide +kernel)
  have p92 := p81.mul p91
  have p93 := p92.scale 0xe8d4a51000
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p76.sub p95 (by decide +kernel)
  have p97 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p98 := p97.mul p3
  have p99 := p1.mul p98
  have p100 := p99.mul p61
  have p101 := p100.mul p63
  have p102 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p103 := p36.scale 100
  have p104 := p103.add p102 (by decide +kernel)
  have p105 := p104.scale 1000
  have p106 := p105.lift 3
  have p107 := p106.add p31 (by decide +kernel)
  have p108 := p29.mul p107
  have p109 := p101.mul p108
  have p110 := p109.scale 200
  have p111 := p110.lift 0
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p96.sub p113 (by decide +kernel)
  have p115 := p25.mul p114
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p117 := p116.mul p3
  have p118 := p6.sub p117 (by decide +kernel)
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p120 := p119.mul p3
  have p121 := p85.mul p120
  have p122 := p85.scale 0x186a0
  have p123 := p122.add p121 (by decide +kernel)
  have p124 := p118.mul p123
  have p125 := p124.mul p25
  have p126 := p117.mul p21
  have p127 := p126.scale 0x30d40
  have p128 := p125.add p127 (by decide +kernel)
  have p129 := p128.mul p58
  have p130 := p115.scale 0x30d40
  have p131 := p130.add p129 (by decide +kernel)
  refine p131.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar3On (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := (FastWord.const gS).times a3
  let a31 := (FastWord.const gB).times a3
  let a32 := FastWord.const 1
  let a37 := (FastWord.const gW).times a3
  let a49 := (FastWord.const rX).times a3
  let a71 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 0x77359400)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 0x3d090)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a93 := (((((((((((FastWord.const gH).times a3).times (FastWord.const 0x71afd498d0000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (a31.times a32)).times a37).times a37).times a15)).plus (((((a1.times ((FastWord.const gU).times a3)).times a29).times a49).times (FastWord.const 0x30d40)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a71.times a4).times (FastWord.const 2))).minus (((((((((a1.times a29).times a49).plus (a31.times ((FastWord.const rY).times a3))).times ((FastWord.const gV).times a3)).times (FastWord.const 0xf4240)).bump b 1).bump b 3).bump b 3).bump b 60)
  let a109 := (FastWord.const rP).times a3
  let a125 := ((a25.times (((a17.times a93).bump b 240).minus ((((((((((FastWord.const rI).times a3).times a11).times (FastWord.const 0x3635c9adc5dea00000)).bump b 1).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60))).times (FastWord.const 0x186a0)).plus (((((((a6.minus a109).times ((a32.times (FastWord.const 0x186a0)).plus (a32.times ((FastWord.const rO).times a3)))).times a25).plus ((a109.times a21).times (FastWord.const 0x30d40))).times a71).times a17).bump b 240)
  FastWord.pass b 960 a125

def soar3 (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar3On gY rJ rT gH gS gB gW gU rX rY gV rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar3_ok (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (soar3 gY rJ rT gH gS gB gW gU rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p49 := p48.mul p3
  have p50 := p47.mul p49
  have p51 := p50.scale 0x30d40
  have p52 := p51.lift 2
  have p53 := p43.add p52 (by decide +kernel)
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p55 := hr 0
  have p56 := p54.mul p55
  have p57 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p58 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p59 := hr 3
  have p60 := p58.mul p59
  have p61 := p57.scale 0x3d090
  have p62 := p61.lift 3
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p63.mul p15
  have p65 := p64.mul p15
  have p66 := p56.scale 0x77359400
  have p67 := p66.lift 2
  have p68 := p67.lift 2
  have p69 := p68.lift 3
  have p70 := p65.lift 0
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p71.mul p4
  have p73 := p53.scale 5
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p75.lift 3
  have p77 := p72.scale 2
  have p78 := p76.add p77 (by decide +kernel)
  have p79 := p1.mul p29
  have p80 := p79.mul p49
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p82 := p81.mul p3
  have p83 := p31.mul p82
  have p84 := p80.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p86 := p85.mul p3
  have p87 := p84.mul p86
  have p88 := p87.scale 0xf4240
  have p89 := p88.lift 0
  have p90 := p89.lift 2
  have p91 := p90.lift 2
  have p92 := p91.lift 3
  have p93 := p78.sub p92 (by decide +kernel)
  have p94 := p17.mul p93
  have p95 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p96 := p95.mul p3
  have p97 := p96.mul p11
  have p98 := p94.lift 4
  have p99 := p97.scale 0x3635c9adc5dea00000
  have p100 := p99.lift 0
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.lift 2
  have p105 := p104.lift 3
  have p106 := p98.sub p105 (by decide +kernel)
  have p107 := p25.mul p106
  have p108 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p109 := p108.mul p3
  have p110 := p6.sub p109 (by decide +kernel)
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p112 := p111.mul p3
  have p113 := p32.mul p112
  have p114 := p32.scale 0x186a0
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := p110.mul p115
  have p117 := p116.mul p25
  have p118 := p109.mul p21
  have p119 := p118.scale 0x30d40
  have p120 := p117.add p119 (by decide +kernel)
  have p121 := p120.mul p71
  have p122 := p121.mul p17
  have p123 := p107.scale 0x186a0
  have p124 := p122.lift 4
  have p125 := p123.add p124 (by decide +kernel)
  refine p125.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar4On (gY rJ rT gH gS gB gW gU rI rP : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a10 := (a6.plus (a1.times ((FastWord.const gY).times a3))).plus ((FastWord.const rJ).times a3)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a29 := (FastWord.const gS).times a3
  let a37 := (FastWord.const gW).times a3
  let a68 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 0x77359400)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 0x3d090)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a75 := ((((((((((FastWord.const gH).times a3).times (FastWord.const 0x71afd498d0000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (((FastWord.const gB).times a3).times (FastWord.const 1))).times a37).times a37).times a15)).plus ((((a1.times ((FastWord.const gU).times a3)).times a29).times (FastWord.const 0x4a817c800)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a68.times a10).times (FastWord.const 2))
  let a92 := ((((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus ((((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11))).times (a75.minus (((((((FastWord.const rI).times a3).times (FastWord.const 0x2386f26fc10000)).bump b 1).bump b 3).bump b 3).bump b 60))).minus (((((((FastWord.const rP).times a3).times a10).times a17).times a68).times (FastWord.const 0x30d40)).bump b 240)
  FastWord.pass b 960 a92

def soar4 (gY rJ rT gH gS gB gW gU rI rP : ℕ) (B : Block 5) : Bool :=
  soar4On gY rJ rT gH gS gB gW gU rI rP (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar4_ok (gY rJ rT gH gS gB gW gU rI rP : ℕ) : Proves 5 0x186a0 (soar4 gY rJ rT gH gS gB gW gU rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := p47.scale 0x4a817c800
  have p49 := p48.lift 2
  have p50 := p43.add p49 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p52 := hr 0
  have p53 := p51.mul p52
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p55 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p56 := hr 3
  have p57 := p55.mul p56
  have p58 := p54.scale 0x3d090
  have p59 := p58.lift 3
  have p60 := p59.sub p57 (by decide +kernel)
  have p61 := p60.mul p15
  have p62 := p61.mul p15
  have p63 := p53.scale 0x77359400
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.lift 0
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p68.mul p10
  have p70 := p50.scale 5
  have p71 := p70.lift 0
  have p72 := p71.lift 2
  have p73 := p72.lift 3
  have p74 := p69.scale 2
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2386f26fc10000
  have p79 := p78.lift 0
  have p80 := p79.lift 2
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p75.sub p82 (by decide +kernel)
  have p84 := p25.mul p83
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p86 := p85.mul p3
  have p87 := p86.mul p10
  have p88 := p87.mul p17
  have p89 := p88.mul p68
  have p90 := p89.scale 0x30d40
  have p91 := p90.lift 4
  have p92 := p84.sub p91 (by decide +kernel)
  refine p92.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar5On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 0x186a0)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))
  let a64 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a98 := FastWord.const 0x61a7
  let a111 := (((((((((FastWord.const 31).times a27).times a15).times a61).times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a98.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 60).bump b 60)
  let a112 := FastWord.const 1
  let a117 := (FastWord.const gW).times a3
  let a118 := a117.times a15
  let a121 := (FastWord.const gV).times a3
  let a127 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a135 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a140 := (((a127.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a135.bump b 15)
  let a163 := ((a111.times (FastWord.const 0x5d21dba000)).bump b 3).minus ((((a69.times (FastWord.const 2)).plus (a77.times a112)).times (((((((((((a1.times a118).times a121).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a121.times a121).times a140)).times a74).bump b 60).bump b 60).plus ((((((((a117.times a117).times a15).times a61).times (FastWord.const 0x1e8480)).bump b 15).bump b 15).bump b 3).bump b 3))).bump b 1)
  let a213 := ((((((FastWord.const gH).times a3).times ((((a61.times (FastWord.const 20)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))).bump b 60))).times (FastWord.const 0xad78ebc5ac6200000)).bump b 1).bump b 15).bump b 15
  let a218 := (FastWord.const gU).times a3
  let a225 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a226 := a27.times a225
  let a230 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a226.bump b 3)
  let a252 := (((a163.bump b 60).minus ((((((((((FastWord.const gM).times a3).times (a27.times ((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61)))).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).minus ((a213.bump b 3).bump b 60)).plus (((((((a69.times a218).times ((((a1.times a230).times a74).bump b 60).minus ((((a218.times (((a226.times a225).minus ((((a27.times a52).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 0x5d21dba000)).bump b 1).bump b 15).bump b 3).bump b 60)
  let a254 := (FastWord.const rX).times a3
  let a276 := a77.times ((FastWord.const rY).times a3)
  let a291 := ((a69.times a254).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a67.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a254).bump b 240))).plus ((a276.times ((((((a67.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a112).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a300 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a331 := ((a17.times (((a291.times (FastWord.const 20)).bump b 3).plus ((((a1.times a69).times a254).plus a276).times ((((((a118.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a121.times ((a140.bump b 240).minus a300)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a127.minus a64).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a135).bump b 15)).bump b 240).minus a300)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a353 := (FastWord.const rP).times a3
  let a378 := (a25.times (((a252.bump b 240).bump b 240).plus ((((((a331.bump b 60).plus ((((((((((a1.times a17).times a218).times a69).times a254).times a230).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60).bump b 60))).minus ((((((((((((a17.times ((((a6.minus a353).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a98.times ((FastWord.const rO).times a3)))).times a25).plus ((a353.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 0x8e1bc9bf040000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 60).bump b 240).bump b 240)
  FastWord.pass b 960 a378

def soar5 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar5On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p190 := p189.mul p15
  have p191 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p192 := p191.mul p34
  have p193 := p190.scale 5
  have p194 := p193.lift 3
  have p195 := p192.lift 2
  have p196 := p194.add p195 (by decide +kernel)
  have p197 := p27.mul p196
  have p198 := p42.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 2
  have p201 := p200.lift 3
  have p202 := p201.add p197 (by decide +kernel)
  have p203 := p15.mul p202
  have p204 := p61.scale 20
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p203.lift 3
  have p208 := p206.sub p207 (by decide +kernel)
  have p209 := p188.mul p208
  have p210 := p209.scale 0xad78ebc5ac6200000
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 3
  have p216 := p186.sub p215 (by decide +kernel)
  have p217 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p218 := p217.mul p3
  have p219 := p69.mul p218
  have p220 := p15.lift 0
  have p221 := p27.lift 2
  have p222 := p220.add p221 (by decide +kernel)
  have p223 := p52.scale 1000
  have p224 := p223.lift 3
  have p225 := p224.add p34 (by decide +kernel)
  have p226 := p27.mul p225
  have p227 := p222.scale 0x186a0
  have p228 := p227.lift 3
  have p229 := p226.lift 2
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p1.mul p230
  have p232 := p231.mul p74
  have p233 := p226.mul p225
  have p234 := p27.mul p52
  have p235 := p234.scale 0x5f5e100
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p233.sub p237 (by decide +kernel)
  have p239 := p238.sub p61 (by decide +kernel)
  have p240 := p218.mul p239
  have p241 := p232.lift 3
  have p242 := p240.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p241.sub p244 (by decide +kernel)
  have p246 := p219.mul p245
  have p247 := p246.scale 0x5d21dba000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p216.add p251 (by decide +kernel)
  have p253 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p254 := p253.mul p3
  have p255 := p69.mul p254
  have p256 := p67.mul p74
  have p257 := p256.lift 4
  have p258 := p11.scale 0x2540be400
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p257.sub p261 (by decide +kernel)
  have p263 := p1.mul p262
  have p264 := p27.mul p17
  have p265 := p67.scale 0x2540be400
  have p266 := p265.lift 1
  have p267 := p266.lift 2
  have p268 := p267.add p264 (by decide +kernel)
  have p269 := p268.mul p254
  have p270 := p263.scale 0x186a0
  have p271 := p269.lift 4
  have p272 := p270.sub p271 (by decide +kernel)
  have p273 := p255.mul p272
  have p274 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p275 := p274.mul p3
  have p276 := p77.mul p275
  have p277 := p17.mul p112
  have p278 := p67.scale 0x30d40
  have p279 := p278.lift 1
  have p280 := p279.lift 2
  have p281 := p277.lift 0
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p11.scale 0x30d40
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p283.sub p287 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 0x12a05f200
  have p291 := p273.add p290 (by decide +kernel)
  have p292 := p1.mul p69
  have p293 := p292.mul p254
  have p294 := p293.add p276 (by decide +kernel)
  have p295 := p140.lift 4
  have p296 := p11.scale 0x2e90edd000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p295.sub p300 (by decide +kernel)
  have p302 := p121.mul p301
  have p303 := p118.scale 0x2e90edd000
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 2
  have p307 := p306.lift 4
  have p308 := p307.add p302 (by decide +kernel)
  have p309 := p294.mul p308
  have p310 := p291.scale 20
  have p311 := p310.lift 2
  have p312 := p311.add p309 (by decide +kernel)
  have p313 := p17.mul p312
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p315 := p314.mul p3
  have p316 := p315.mul p11
  have p317 := p127.sub p64 (by decide +kernel)
  have p318 := p1.mul p135
  have p319 := p317.scale 0x1e8480
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.lift 1
  have p323 := p321.add p322 (by decide +kernel)
  have p324 := p323.lift 4
  have p325 := p324.sub p300 (by decide +kernel)
  have p326 := p316.mul p325
  have p327 := p313.lift 4
  have p328 := p326.scale 0x38d7ea4c68000
  have p329 := p328.lift 1
  have p330 := p329.lift 2
  have p331 := p327.add p330 (by decide +kernel)
  have p332 := p1.mul p17
  have p333 := p332.mul p218
  have p334 := p333.mul p69
  have p335 := p334.mul p254
  have p336 := p335.mul p230
  have p337 := p331.lift 3
  have p338 := p336.scale 0x1e8480
  have p339 := p338.lift 1
  have p340 := p339.lift 2
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p337.add p342 (by decide +kernel)
  have p344 := p252.lift 4
  have p345 := p344.lift 4
  have p346 := p343.scale 2
  have p347 := p346.lift 0
  have p348 := p347.lift 3
  have p349 := p348.lift 3
  have p350 := p345.add p349 (by decide +kernel)
  have p351 := p25.mul p350
  have p352 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p353 := p352.mul p3
  have p354 := p6.sub p353 (by decide +kernel)
  have p355 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p356 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p357 := p356.mul p3
  have p358 := p98.mul p357
  have p359 := p355.scale 0x186a0
  have p360 := p359.add p358 (by decide +kernel)
  have p361 := p354.mul p360
  have p362 := p361.mul p25
  have p363 := p353.mul p21
  have p364 := p363.scale 0x2540be400
  have p365 := p362.add p364 (by decide +kernel)
  have p366 := p17.mul p365
  have p367 := p366.scale 0x8e1bc9bf040000
  have p368 := p367.lift 0
  have p369 := p368.lift 0
  have p370 := p369.lift 1
  have p371 := p370.lift 2
  have p372 := p371.lift 2
  have p373 := p372.lift 3
  have p374 := p373.lift 3
  have p375 := p374.lift 3
  have p376 := p375.lift 4
  have p377 := p376.lift 4
  have p378 := p351.sub p377 (by decide +kernel)
  refine p378.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar6On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 0x186a0)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))
  let a64 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a98 := FastWord.const 0x61a7
  let a111 := (((((((((FastWord.const 31).times a27).times a15).times a61).times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a98.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 60).bump b 60)
  let a112 := FastWord.const 1
  let a117 := (FastWord.const gW).times a3
  let a118 := a117.times a15
  let a121 := (FastWord.const gV).times a3
  let a127 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a135 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a140 := (((a127.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a135.bump b 15)
  let a163 := ((a111.times (FastWord.const 0x5d21dba000)).bump b 3).minus ((((a69.times (FastWord.const 2)).plus (a77.times a112)).times (((((((((((a1.times a118).times a121).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a121.times a121).times a140)).times a74).bump b 60).bump b 60).plus ((((((((a117.times a117).times a15).times a61).times (FastWord.const 0x1e8480)).bump b 15).bump b 15).bump b 3).bump b 3))).bump b 1)
  let a165 := (FastWord.const gM).times a3
  let a176 := a27.times ((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61))
  let a213 := ((((((FastWord.const gH).times a3).times ((((a61.times (FastWord.const 20)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))).bump b 60))).times (FastWord.const 0xad78ebc5ac6200000)).bump b 1).bump b 15).bump b 15
  let a218 := (FastWord.const gU).times a3
  let a225 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a226 := a27.times a225
  let a230 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a226.bump b 3)
  let a252 := (((a163.bump b 60).minus ((((((((a165.times a176).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).minus ((a213.bump b 3).bump b 60)).plus (((((((a69.times a218).times ((((a1.times a230).times a74).bump b 60).minus ((((a218.times (((a226.times a225).minus ((((a27.times a52).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 0x5d21dba000)).bump b 1).bump b 15).bump b 3).bump b 60)
  let a254 := (FastWord.const rX).times a3
  let a275 := (FastWord.const rY).times a3
  let a276 := a77.times a275
  let a291 := ((a69.times a254).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a67.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a254).bump b 240))).plus ((a276.times ((((((a67.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a112).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a292 := a1.times a69
  let a300 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a331 := ((a17.times (((a291.times (FastWord.const 20)).bump b 3).plus (((a292.times a254).plus a276).times ((((((a118.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a121.times ((a140.bump b 240).minus a300)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a127.minus a64).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a135).bump b 15)).bump b 240).minus a300)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a332 := a1.times a17
  let a392 := (((((a10.plus a165).times a176).bump b 15).bump b 3).minus (((((a69.times a27).times (((((a1.times a74).bump b 60).plus (((a34.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus ((a332.times a254).bump b 60))).times (FastWord.const 10)).bump b 1).bump b 60)).minus ((((a77.times ((((((a74.bump b 1).minus (((a67.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a112).times (FastWord.const 0xc350)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus (((a17.times a275).bump b 1).bump b 60))).times (FastWord.const 0xf4240)).bump b 1).bump b 60)
  let a408 := (((a252.bump b 240).bump b 240).plus ((((((a331.bump b 60).plus (((((((((a332.times a218).times a69).times a254).times a230).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60).bump b 60)).plus ((((((((a392.minus (((((((a292.times a218).times a226).times (FastWord.const 0xf4240)).bump b 1).bump b 15).bump b 3).bump b 60)).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 3).bump b 3).bump b 240).bump b 240)
  let a411 := (FastWord.const rP).times a3
  let a439 := ((((((((a17.times ((((a6.minus a411).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a98.times ((FastWord.const rO).times a3)))).times a25).plus ((a411.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 10)).bump b 1).bump b 1).bump b 60).bump b 60).bump b 60).plus (((((((a411.times a10).times a17).times a176).times a34).bump b 15).bump b 3).bump b 240)).times (FastWord.const 0xe35fa931a0000)
  FastWord.pass b 960 ((a25.times a408).minus (((((a439.bump b 15).bump b 3).bump b 3).bump b 240).bump b 240))

def soar6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar6On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p190 := p189.mul p15
  have p191 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p192 := p191.mul p34
  have p193 := p190.scale 5
  have p194 := p193.lift 3
  have p195 := p192.lift 2
  have p196 := p194.add p195 (by decide +kernel)
  have p197 := p27.mul p196
  have p198 := p42.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 2
  have p201 := p200.lift 3
  have p202 := p201.add p197 (by decide +kernel)
  have p203 := p15.mul p202
  have p204 := p61.scale 20
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p203.lift 3
  have p208 := p206.sub p207 (by decide +kernel)
  have p209 := p188.mul p208
  have p210 := p209.scale 0xad78ebc5ac6200000
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 3
  have p216 := p186.sub p215 (by decide +kernel)
  have p217 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p218 := p217.mul p3
  have p219 := p69.mul p218
  have p220 := p15.lift 0
  have p221 := p27.lift 2
  have p222 := p220.add p221 (by decide +kernel)
  have p223 := p52.scale 1000
  have p224 := p223.lift 3
  have p225 := p224.add p34 (by decide +kernel)
  have p226 := p27.mul p225
  have p227 := p222.scale 0x186a0
  have p228 := p227.lift 3
  have p229 := p226.lift 2
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p1.mul p230
  have p232 := p231.mul p74
  have p233 := p226.mul p225
  have p234 := p27.mul p52
  have p235 := p234.scale 0x5f5e100
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p233.sub p237 (by decide +kernel)
  have p239 := p238.sub p61 (by decide +kernel)
  have p240 := p218.mul p239
  have p241 := p232.lift 3
  have p242 := p240.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p241.sub p244 (by decide +kernel)
  have p246 := p219.mul p245
  have p247 := p246.scale 0x5d21dba000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p216.add p251 (by decide +kernel)
  have p253 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p254 := p253.mul p3
  have p255 := p69.mul p254
  have p256 := p67.mul p74
  have p257 := p256.lift 4
  have p258 := p11.scale 0x2540be400
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p257.sub p261 (by decide +kernel)
  have p263 := p1.mul p262
  have p264 := p27.mul p17
  have p265 := p67.scale 0x2540be400
  have p266 := p265.lift 1
  have p267 := p266.lift 2
  have p268 := p267.add p264 (by decide +kernel)
  have p269 := p268.mul p254
  have p270 := p263.scale 0x186a0
  have p271 := p269.lift 4
  have p272 := p270.sub p271 (by decide +kernel)
  have p273 := p255.mul p272
  have p274 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p275 := p274.mul p3
  have p276 := p77.mul p275
  have p277 := p17.mul p112
  have p278 := p67.scale 0x30d40
  have p279 := p278.lift 1
  have p280 := p279.lift 2
  have p281 := p277.lift 0
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p11.scale 0x30d40
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p283.sub p287 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 0x12a05f200
  have p291 := p273.add p290 (by decide +kernel)
  have p292 := p1.mul p69
  have p293 := p292.mul p254
  have p294 := p293.add p276 (by decide +kernel)
  have p295 := p140.lift 4
  have p296 := p11.scale 0x2e90edd000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p295.sub p300 (by decide +kernel)
  have p302 := p121.mul p301
  have p303 := p118.scale 0x2e90edd000
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 2
  have p307 := p306.lift 4
  have p308 := p307.add p302 (by decide +kernel)
  have p309 := p294.mul p308
  have p310 := p291.scale 20
  have p311 := p310.lift 2
  have p312 := p311.add p309 (by decide +kernel)
  have p313 := p17.mul p312
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p315 := p314.mul p3
  have p316 := p315.mul p11
  have p317 := p127.sub p64 (by decide +kernel)
  have p318 := p1.mul p135
  have p319 := p317.scale 0x1e8480
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.lift 1
  have p323 := p321.add p322 (by decide +kernel)
  have p324 := p323.lift 4
  have p325 := p324.sub p300 (by decide +kernel)
  have p326 := p316.mul p325
  have p327 := p313.lift 4
  have p328 := p326.scale 0x38d7ea4c68000
  have p329 := p328.lift 1
  have p330 := p329.lift 2
  have p331 := p327.add p330 (by decide +kernel)
  have p332 := p1.mul p17
  have p333 := p332.mul p218
  have p334 := p333.mul p69
  have p335 := p334.mul p254
  have p336 := p335.mul p230
  have p337 := p331.lift 3
  have p338 := p336.scale 0x1e8480
  have p339 := p338.lift 1
  have p340 := p339.lift 2
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p337.add p342 (by decide +kernel)
  have p344 := p252.lift 4
  have p345 := p344.lift 4
  have p346 := p343.scale 2
  have p347 := p346.lift 0
  have p348 := p347.lift 3
  have p349 := p348.lift 3
  have p350 := p345.add p349 (by decide +kernel)
  have p351 := p10.add p165 (by decide +kernel)
  have p352 := p351.mul p176
  have p353 := p69.mul p27
  have p354 := p1.mul p74
  have p355 := p354.lift 3
  have p356 := p34.scale 0x186a0
  have p357 := p356.lift 1
  have p358 := p357.lift 2
  have p359 := p355.add p358 (by decide +kernel)
  have p360 := p332.mul p254
  have p361 := p359.scale 0x186a0
  have p362 := p360.lift 3
  have p363 := p361.add p362 (by decide +kernel)
  have p364 := p353.mul p363
  have p365 := p352.lift 1
  have p366 := p365.lift 2
  have p367 := p364.scale 10
  have p368 := p367.lift 0
  have p369 := p368.lift 3
  have p370 := p366.sub p369 (by decide +kernel)
  have p371 := p74.lift 0
  have p372 := p67.scale 0x186a0
  have p373 := p372.lift 1
  have p374 := p373.lift 2
  have p375 := p371.sub p374 (by decide +kernel)
  have p376 := p34.mul p112
  have p377 := p375.lift 3
  have p378 := p376.scale 0xc350
  have p379 := p378.lift 0
  have p380 := p379.lift 1
  have p381 := p380.lift 2
  have p382 := p377.add p381 (by decide +kernel)
  have p383 := p17.mul p275
  have p384 := p382.scale 0x186a0
  have p385 := p383.lift 0
  have p386 := p385.lift 3
  have p387 := p384.add p386 (by decide +kernel)
  have p388 := p77.mul p387
  have p389 := p388.scale 0xf4240
  have p390 := p389.lift 0
  have p391 := p390.lift 3
  have p392 := p370.sub p391 (by decide +kernel)
  have p393 := p292.mul p218
  have p394 := p393.mul p226
  have p395 := p394.scale 0xf4240
  have p396 := p395.lift 0
  have p397 := p396.lift 1
  have p398 := p397.lift 2
  have p399 := p398.lift 3
  have p400 := p392.sub p399 (by decide +kernel)
  have p401 := p400.mul p34
  have p402 := p401.scale 0x9502f9000
  have p403 := p402.lift 1
  have p404 := p403.lift 2
  have p405 := p404.lift 2
  have p406 := p405.lift 4
  have p407 := p406.lift 4
  have p408 := p350.add p407 (by decide +kernel)
  have p409 := p25.mul p408
  have p410 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p411 := p410.mul p3
  have p412 := p6.sub p411 (by decide +kernel)
  have p413 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p414 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p415 := p414.mul p3
  have p416 := p98.mul p415
  have p417 := p413.scale 0x186a0
  have p418 := p417.add p416 (by decide +kernel)
  have p419 := p412.mul p418
  have p420 := p419.mul p25
  have p421 := p411.mul p21
  have p422 := p421.scale 0x2540be400
  have p423 := p420.add p422 (by decide +kernel)
  have p424 := p17.mul p423
  have p425 := p411.mul p10
  have p426 := p425.mul p17
  have p427 := p426.mul p176
  have p428 := p427.mul p34
  have p429 := p424.scale 10
  have p430 := p429.lift 0
  have p431 := p430.lift 0
  have p432 := p431.lift 3
  have p433 := p432.lift 3
  have p434 := p433.lift 3
  have p435 := p428.lift 1
  have p436 := p435.lift 2
  have p437 := p436.lift 4
  have p438 := p434.add p437 (by decide +kernel)
  have p439 := p438.scale 0xe35fa931a0000
  have p440 := p439.lift 1
  have p441 := p440.lift 2
  have p442 := p441.lift 2
  have p443 := p442.lift 4
  have p444 := p443.lift 4
  have p445 := p409.sub p444 (by decide +kernel)
  refine p445.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar7On (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := a0.times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a31 := FastWord.aff b 60 A3.1 A3.2
  let a36 := FastWord.const edgeB
  let a47 := FastWord.const capB
  let a51 := FastWord.const 9
  let a54 := (((a47.times (FastWord.const 0x186a0)).bump b 60).plus a31).plus ((a51.times (FastWord.const 1000)).bump b 60)
  let a57 := (a47.times (FastWord.const 100)).plus a51
  let a71 := (((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a31).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times (((((a36.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a31))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a36).times a29).times ((a54.times a54).minus (((a57.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))))
  let a72 := a29.times a71
  let a75 := (FastWord.const gS).times a3
  let a77 := (FastWord.const rX).times a3
  let a100 := FastWord.const 1
  let a111 := ((((((FastWord.const gM).times a3).plus a4).times a72).bump b 3).minus ((((((a75.times a77).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a31.bump b 3))).times (FastWord.const 0xf4240)).bump b 1).bump b 60)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a31.times a100).bump b 1).bump b 3))).times (FastWord.const 0xba43b7400)).bump b 1).bump b 60)
  let a129 := (FastWord.const rP).times a3
  let a144 := ((a25.times (a111.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a75).times a77).times (a29.times (((a57.times (FastWord.const 1000)).bump b 60).plus a31))).times (FastWord.const 10)).bump b 1).bump b 3).bump b 60))).times (FastWord.const 0x30d40)).plus ((((((a6.minus a129).times ((a100.times (FastWord.const 0x186a0)).plus (a100.times ((FastWord.const rO).times a3)))).times a25).plus ((a129.times a21).times (FastWord.const 0x30d40))).times a72).bump b 3)
  FastWord.pass b 960 a144

def soar7 (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  soar7On gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

end Gale.Soar
end
end Packet617
end Bounty
