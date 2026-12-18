import Mathlib
import Conjectures.Erdos.P617.Part051
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Swell.Heron
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def empty2 (capB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 52
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.const roofB
  let a4 := FastWord.const 1
  let a5 := a3.times a4
  let a6 := FastWord.const 153
  let a7 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a8 := a6.times a7
  let a9 := a5.times (FastWord.const 100)
  let a10 := a9.bump b 1
  let a11 := a10.minus a8
  let a12 := a2.times (FastWord.const 100)
  let a13 := a12.bump b 1
  let a14 := a11.bump b 2
  let a15 := a13.minus a14
  let a16 := FastWord.const 1
  let a17 := a15.times (FastWord.const 10)
  let a18 := a16.bump b 2
  let a19 := a18.bump b 1
  let a20 := a17.minus a19
  FastWord.pass b 4 a20

lemma empty2_ok (capB roofB : ℕ) : Proves 4 100000 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 52
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p7 := hr 3
  have p8 := p6.mul p7
  have p9 := p5.scale 100
  have p10 := p9.lift 3
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := p2.scale 100
  have p13 := p12.lift 3
  have p14 := p11.lift 2
  have p15 := p13.sub p14 (by decide +kernel)
  have p16 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000000 0.00000001 (by norm_num)
  have p17 := p15.scale 10
  have p18 := p16.lift 2
  have p19 := p18.lift 3
  have p20 := p17.sub p19 (by decide +kernel)
  refine p20.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5



def Ready (c : Rule) (δ a z T : ℝ) :=
  low c z ≤ high c δ T → low c z ≤ top c T →
    ∃ r : ℕ, r ≤ 1 ∧ ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      Joint t₀ (price c δ T) (ceiling c δ T) δ a z T
        (bottom c δ z T) (rail c r δ T) (rail c r δ T-bottom c δ z T)

def Page.run (p : Page) (c : Rule) (B : Block 4) :=
  decide (p.fare.edgeB ≤ 1) && p.tree.slice (p.fare.acceptOn c p.pick (B 0) (B 1) (B 2) (B 3)) 0 100000

lemma Page.good (p : Page) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  intro _ _
  let r := p.fare
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨r.edgeB,t.1,cv r.gU,cv_n _,cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  obtain ⟨I,i,hI,good⟩ := p.tree.point ((100000:ℝ)*f)
    (by norm_num; linarith only [nf]) (by norm_num; linarith only [uf]) t.2
  have d : Inside 100000 ![B 0,B 1,B 2,B 3,I] ![y 0,y 1,y 2,y 3,f] := by
    intro j
    fin_cases j
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    exact hI
  exact r.sound c p.pick _ _ i d good

inductive Entry
| page (a : Page)
| void

def Entry.run (p : Entry) (c : Rule) (B : Block 4) : Bool :=
  match p with
  | .page a => a.run c B
  | .void => empty1 c.capB B || empty2 c.capB c.roofB B

lemma Entry.good (p : Entry) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  cases p with
  | page a => exact a.good c y B h t
  | void =>
    simp only [run,Bool.or_eq_true] at t
    intro l u
    rcases t with w|w
    · have a := empty1_ok c.capB y B h w
      change 0 ≤ low c (y 2)-high c (y 0) (y 3)-0.00000001 at a
      linarith only [l,a]
    · have a := empty2_ok c.capB c.roofB y B h w
      change 0 ≤ low c (y 2)-top c (y 3)-0.00000001 at a
      linarith only [u,a]

def run (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run c B) B

def Covers (c : Rule) (B : Block 4) :=
  ∀ y, Inside 100000 B y → Ready c (y 0) (y 1) (y 2) (y 3)

lemma cover (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
    (z : run c ps t B = true) : Covers c B :=
  fun _ h => Tree.good (P:=fun x => Ready c (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good c x b h) t h z

lemma Covers.join {c : Rule} {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers c (Tree.lower B i m)) (r : Covers c (Tree.upper B i m)) : Covers c B := by
  intro y hy
  rcases le_total ((100000 : ℕ) * y i) m with e|e
  · refine l y (fun j => ?_)
    by_cases k : j = i
    · subst j
      simpa [Tree.lower] using And.intro (hy i).1 e
    simpa [Tree.lower,k] using hy j
  refine r y (fun j => ?_)
  by_cases k : j = i
  · subst j
    simpa [Tree.upper] using And.intro e (hy i).2
  simpa [Tree.upper,k] using hy j






def Sufficient (d a z T Q H m : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ u Λ Δ, 0 ≤ u ∧ d*(m+T) ≤ Λ ∧ d*((m+T)^2-m) ≤ Δ ∧
    ∃ s b n M Y w v, Table u Λ (Δ-Q) d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
      (5*z+H₀) H₀ (loss d z Q) s b n M Y w v

lemma sufficient {c : Rule} {d a z T Q H m : ℝ} (rd : Ready c d a z T)
    (lo : H+bottom c d z T ≤ Q) (lt : low c z ≤ Q) (nh : 0 ≤ H)
    (hi : Q ≤ high c d T) (roof : Q ≤ top c T)
    (nd : 0 ≤ d) (nt : 0 ≤ T) (nm : 1 ≤ m) (um : m ≤ c.capB+0.09) :
    Sufficient d a z T Q H m := by
  obtain ⟨r,ur,u,nu,v⟩ := rd (lt.trans hi) (lt.trans roof)
  have l : bottom c d z T ≤ Q := by linarith only [lo,nh]
  have j : Q ≤ rail c r d T := by
    interval_cases r
    · simpa only [rail,high,Nat.cast_zero,zero_mul,zero_add,sub_zero,one_mul,pow_two] using hi
    simpa only [rail,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero] using roof
  obtain ⟨t,n,w,e⟩ := interpolate l j
  refine ⟨_,?_,u,price c d T,ceiling c d T,nu,?_,?_,v.table n w e⟩
  · unfold lerp at e
    linarith only [e,lo]
  · exact mul_le_mul_of_nonneg_left (add_le_add um le_rfl) nd
  unfold ceiling price
  have h := mul_nonneg (sub_nonneg.mpr um) (show 0 ≤ (c.capB:ℝ)+0.09+m+2*T-1 by
    linarith only [nm,nt,um])
  linarith only [mul_nonneg nd h]


end Swell.Heron

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Glacier
open Coast
open Bay.Slate (Span)
open March (den askN)
open Fold (ask)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}

structure Basin (δ z T Q : ℝ) : Prop where
  span : Span δ
  nz : 0 < z
  uz : z ≤ 0.19
  nt : 0 ≤ T
  ut : T ≤ 0.67
  small : Q+1.53*T ≤ 1.012
  big : floor δ z T ≤ δ*Q
  mass : 3*z ≤ Q

namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.69 ≤ quad δ := by unfold quad; linarith only [s.ld]
lemma uw : quad δ ≤ 0.77 := by unfold quad; linarith only [s.ud]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.59 ≤ tilt δ := by unfold tilt; linarith only [s.ud]
lemma ut : tilt δ ≤ 1.61 := by unfold tilt; linarith only [s.ld]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice

namespace Basin
variable (r : Basin δ z T Q)
include r
lemma pd : 0 < δ := r.span.pd
lemma nd : 0 ≤ δ := r.pd.le
lemma q0 : 0 ≤ Q := by linarith only [r.mass,r.nz]
lemma q1 : Q ≤ 1.012 := by linarith only [r.small,r.nt,r.span.ud]
lemma sp : 0 ≤ spare δ z T := by
  unfold spare
  linarith only [r.big,mul_le_mul_of_nonneg_left r.small r.nd]
lemma box : Inside 100000 ![(2941,4167),(0,19000),(0,67000)] ![δ,z,T] := by
  intro i
  fin_cases i <;> norm_num <;> constructor <;>
    linarith only [r.span.ld,r.span.ud,r.uz,r.nz,r.ut,r.nt]
lemma value (np : 0 ≤ p) (up : p ≤ 1) : base δ z T p ≤ δ*Q := by
  unfold base
  linarith only [mul_le_mul_of_nonneg_left r.big (sub_nonneg.mpr up),
    mul_le_mul_of_nonneg_left r.mass (mul_nonneg np r.nd)]
end Basin

def left (Q z ρ C q : ℝ) := Q-((z+ρ*z*z)+q-C*q*q)

def Out (δ z T Q ρ C q E : ℝ) :=
  z-q ≤ δ*(phi δ Q T-phi δ (left Q z ρ C q) (T+q-E))

lemma scale {D F G : ℝ} (e : z*(D-F)-δ*G*E = q*D) :
    angle δ z T D F G E ρ C u =
    ((δ*(1.06+quad δ*(0-((z+ρ*z*z)+q-C*q*q))+tilt δ*(T+q-E))*
      ((z+ρ*z*z)+q-C*q*q)+δ*(E-q)*(pitch δ+(T+(T+q-E)))+(q-z))+
      (2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q))*u)*D^4 := by
  unfold angle
  rw [e]
  dsimp only
  ring


open SpanPrice

lemma growing (s : Span δ) (zq : q ≤ z) (nz : 0 ≤ z) (uz : z ≤ 0.19) (lq : -0.101 ≤ q)
    (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) (ge : -q ≤ E) :
    0 ≤ 2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q) := by
  have k := mul_le_mul_of_nonneg_right uc (sq_nonneg q)
  have n := mul_nonneg nr (sq_nonneg z)
  have i := mul_nonneg (pt s).le ne
  rcases le_total q 0 with h|h
  · have a : 1.36*q ≤ (z+ρ*z*z)+q-C*q*q := by
      linarith only [nz,k,n,h,mul_nonneg (sub_nonneg.mpr lq) (neg_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left ge (pt s).le,mul_le_mul_of_nonneg_left a (pw s).le,
      mul_le_mul_of_nonpos_right (uw s) h,mul_le_mul_of_nonpos_right (lt s) h,h]
  have a : 1.33*q ≤ (z+ρ*z*z)+q-C*q*q := by
    linarith only [k,n,mul_le_mul_of_nonneg_right (zq.trans uz) h,h,zq]
  linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
    mul_le_mul_of_nonneg_right (lw s) h,mul_le_mul_of_nonneg_right (ut s) h,h]

lemma Basin.convert {D F G : ℝ} (r : Basin δ z T Q)
    (v : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ angle δ z T D F G E ρ C (base δ z T p))
    (pd : 0 < D) (e : z*(D-F)-δ*G*E = q*D)
    (zq : q ≤ z) (lq : -0.101 ≤ q) (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) (ge : -q ≤ E) :
    Out δ z T Q ρ C q E := by
  obtain ⟨p,np,up,b⟩ := v
  rw [scale e] at b
  have l := nonneg_of_mul_nonneg_left b (pow_pos pd 4)
  have j := mul_le_mul_of_nonneg_left (r.value np up)
    (growing r.span zq r.nz.le r.uz lq nr uc ne ge)
  unfold Out phi left
  linarith only [l,j]


structure Band (δ z T : ℝ) : Prop where
  s : Span δ
  pz : 0 < z
  uz : z ≤ 0.19
  nt : 0 ≤ T
  ut : T ≤ 0.67
  room : ask δ z T*T+1.72*z*z < 2.09*δ

namespace Band
variable (r : Band δ z T)
include r

lemma dn : 0 < den δ z :=
  mul_pos (sub_pos.mpr r.s.sd) (by linarith only [r.uz])
lemma ask_eq : den δ z*ask δ z T = δ*askN z T := by
  change den δ z*(δ*(2+T)*(1+z)/den δ z) = _
  rw [mul_div_cancel₀ _ r.dn.ne']
  unfold askN
  ring
lemma spent : spentN δ z T = den δ z*spend δ z T := by
  unfold spentN spend
  rw [show (0.41-0.475*T-0.32*z)*δ*askN z T = (0.41-0.475*T-0.32*z)*(den δ z*ask δ z T) by rw [r.ask_eq]; ring]
  ring
lemma askpos : 0 ≤ ask δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  exact div_nonneg (by positivity) r.dn.le
lemma asklo : 0.88 ≤ den δ z := by
  unfold den
  have a : 0.958 ≤ 1-δ := by linarith only [r.s.ud]
  have b : 0.924 ≤ 1-0.4*z := by linarith only [r.uz]
  linarith only [mul_le_mul a b (by norm_num) (by linarith only [a] : 0 ≤ 1-δ)]
lemma asks : ask δ z T ≤ 0.17 := by
  apply le_of_mul_le_mul_left _ r.dn
  rw [r.ask_eq]
  have n : askN z T ≤ 2.67*1.19 :=
    mul_le_mul (by linarith only [r.ut]) (by linarith only [r.uz]) (by linarith only [r.pz]) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left n r.s.pd.le,r.s.ud,r.asklo]
lemma sf0 : 0 ≤ spend δ z T := by
  have a : 0 ≤ 1.15-1.1*14*δ := by linarith only [r.s.ud]
  have g : 0 ≤ 0.41-0.475*T-0.32*z := by linarith only [r.uz,r.ut]
  unfold spend
  have d := r.s.pd
  have p := r.pz
  have h := r.nt
  linarith only [mul_nonneg (mul_nonneg d.le p.le) a, mul_nonneg (mul_nonneg g r.askpos) h,
    mul_nonneg d.le (sq_nonneg T),sq_nonneg (δ*z),sq_nonneg z]

lemma sf1 : spend δ z T ≤ 1.3*δ := by
  unfold spend
  have a : 0 ≤ 14*z-49*z*z := by linarith only [r.pz,mul_le_mul_of_nonneg_right r.uz r.pz.le]
  linarith only [r.room,mul_le_mul_of_nonneg_right r.uz r.s.pd.le,sq_nonneg z,r.s.pd,
    mul_nonneg (sq_nonneg δ) a,mul_le_mul_of_nonneg_left (mul_self_le_mul_self r.nt r.ut) r.s.pd.le,
    mul_nonneg (show 0 ≤ 0.475*T+0.32*z by linarith only [r.nt,r.pz]) (mul_nonneg r.askpos r.nt)]

lemma enough : z*spend δ z T+ask δ z T*T ≤ 2.4*δ := by
  linarith only [r.room,sq_nonneg z,mul_le_mul r.uz r.sf1 r.sf0 (by norm_num),r.s.pd]
lemma cheap (ne : 0 ≤ E) (et : E ≤ T) :
    -0.101 ≤ z*(1-spend δ z T)-ask δ z T*E ∧ z*(1-spend δ z T)-ask δ z T*E ≤ z ∧
    -(z*(1-spend δ z T)-ask δ z T*E) ≤ E := by
  have e := mul_le_mul_of_nonneg_left et r.askpos
  have a : spend δ z T ≤ 1 := by linarith only [r.sf1,r.s.ud]
  constructor
  · linarith only [e,r.room,r.s.ud,sq_nonneg z,mul_nonneg r.pz.le (sub_nonneg.mpr a)]
  exact ⟨by linarith only [mul_nonneg r.pz.le r.sf0,mul_nonneg r.askpos ne],by
    linarith only [mul_nonneg r.pz.le (sub_nonneg.mpr a),mul_le_mul_of_nonneg_right r.asks ne,ne]⟩
lemma charge (E : ℝ) :
    z*(den δ z-spentN δ z T)-δ*askN z T*E =
      (z*(1-spend δ z T)-ask δ z T*E)*den δ z := by
  rw [r.spent,← r.ask_eq]
  ring
end Band

def timing (δ z T γ ρ C L : ℝ) :=
  0 ≤ γ ∧ γ ≤ 0.17 ∧ 0 ≤ L ∧ z*L+γ*T ≤ 2.4*δ ∧
    0.84 ≤ ρ ∧ ρ ≤ 1 ∧ 2.9 ≤ C ∧ C ≤ 3.5

def Ends (δ z T Q γ ρ C L : ℝ) :=
  timing δ z T γ ρ C L ∧
  Out δ z T Q ρ C (z*(1-L)-γ*0) 0 ∧ Out δ z T Q ρ C (z*(1-L)-γ*T) T

lemma Basin.low (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (ask δ z T) 0.84 2.9 (spend δ z T) := by
  have i := b.cheap le_rfl b.nt
  have j := b.cheap b.nt le_rfl
  exact ⟨⟨b.askpos,b.asks,b.sf0,b.enough,le_rfl,by norm_num,le_rfl,by norm_num⟩,
    r.convert (result0 r.box r.sp) b.dn (b.charge 0) i.2.1 i.1 (by norm_num) (by norm_num) le_rfl i.2.2,
    r.convert (result1 r.box r.sp) b.dn (b.charge T) j.2.1 j.1 (by norm_num) (by norm_num) b.nt j.2.2⟩


def HalfOut (δ z T q E : ℝ) :=
  z-q ≤ δ*(phi δ (2*z) T-psi δ (T+q-E))

lemma Band.expand (b : Band δ z T) (c : 0 ≤ finalTerm δ z T E) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*E) E := by
  unfold finalTerm at c
  dsimp only at c
  rw [b.charge E] at c
  generalize z*(1-spend δ z T)-ask δ z T*E = w at c ⊢
  unfold HalfOut
  apply le_of_mul_le_mul_right _ (mul_pos b.dn b.dn)
  unfold psi
  linarith only [c]

lemma Band.two (b : Band δ z T) (h : z ≤ 2.66*δ) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*0) 0 ∧
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*T) T := by
  have l := div_nonneg b.pz.le b.s.pd.le
  have r := (div_le_iff₀ b.s.pd).mpr h
  have g : Inside 100000 ![(2941,4167),(0,266000),(0,67000)] ![δ,z/δ,T] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [b.s.ld,b.s.ud,l,r,b.nt,b.ut]
  have c := result6 g
  have d := result7 g
  rw [mul_div_cancel₀ _ b.s.pd.ne'] at c d
  exact ⟨b.expand c,b.expand d⟩


lemma top_out (g : 0 ≤ mount δ z T Q E) :
    Out δ z T Q 1 3.5 (z*(1-0.31*δ*Q)-Bay.Haven.fee δ T Q*E) E := by
  unfold Out left Bay.Haven.fee
  rw [show z*(1-0.31*δ*Q)-δ*(2.05+T+1.9*Q)*E =
    z-δ*(2.05+T+1.9*Q)*E-0.31*δ*z*Q by ring,one_mul]
  exact sub_nonneg.mp g

def price (δ z T Q : ℝ) :=
  if z ≤ 0.04 then ask δ z T else Bay.Haven.fee δ T Q
def fee (δ z Q : ℝ) := if z ≤ 0.04 then 0 else 0.31*δ*Q

lemma Basin.high (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (price δ z T Q) 1 3.5 (fee δ z Q) := by
  unfold price fee
  by_cases small : z ≤ 0.04
  · rw [ite_eq_left small,ite_eq_left small]
    have a : Out δ z T Q 1 3.5 z 0 := r.convert (result2 r.box r.sp) b.dn
      (by ring) le_rfl (by linarith only [r.nz]) zero_le_one le_rfl le_rfl (by linarith only [r.nz])
    refine ⟨⟨b.askpos,b.asks,le_rfl,by linarith only [b.enough,mul_nonneg b.pz.le b.sf0],
      by norm_num,le_rfl,by norm_num,le_rfl⟩,by simpa using a,?_⟩
    have bx : Inside 100000 ![(2941,4167),(0,4000),(0,67000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.ld,r.span.ud,r.nz,small,r.nt,r.ut]
    refine r.convert (result3 bx r.sp) b.dn ?_ ?_ ?_ zero_le_one le_rfl r.nt ?_
    · rw [← b.ask_eq]
      ring
    · linarith only [mul_nonneg b.askpos r.nt]
    · linarith only [r.nz,b.room,r.span.ud,sq_nonneg z]
    linarith only [r.nz,mul_le_mul_of_nonneg_right b.asks r.nt,r.nt]
  rw [ite_eq_right small,ite_eq_right small]
  have u : T ≤ 0.59 := by linarith only [small,r.mass,r.small]
  have v : Q ≤ 1.012 := by linarith only [r.nt,r.small]
  have ix : Inside 100000 ![(2941,4167),(4000,19000),(0,59000),(12000,101200)] ![δ,z,T,Q] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [r.span.ld,r.span.ud,r.nz,small,r.uz,r.nt,u,r.mass,v]
  refine ⟨?_,top_out (result4 ix r.mass r.big r.small),top_out (result5 ix r.mass r.big r.small)⟩
  have n : 0 ≤ 2.05+T+1.9*Q := by linarith only [r.nt,r.q0]
  have x : 2.05+T+1.9*Q ≤ 3.98 := by linarith only [r.nt,r.small]
  have c : 0.31*z*Q+(2.05+T+1.9*Q)*T ≤ 2.4 := by
    linarith only [mul_le_mul r.uz v r.q0 (by norm_num : (0:ℝ) ≤ 0.19),
      mul_le_mul_of_nonneg_right r.small r.nt,sq_nonneg (T-0.8),u]
  exact ⟨mul_nonneg r.nd n,
    (mul_le_mul r.span.ud x n (by norm_num)).trans (by norm_num),
    mul_nonneg (mul_nonneg (by norm_num) r.nd) r.q0,by
      unfold Bay.Haven.fee
      linarith only [mul_le_mul_of_nonneg_left c r.nd],
    by norm_num,le_rfl,by norm_num,le_rfl⟩


open SpanPrice
variable {X Y U V i q₀ q₁ : ℝ}

def mix (i a b : ℝ) := (1-i)*a+i*b

lemma bridged (nt : 0 ≤ T) (ne : 0 ≤ E) (et : E ≤ T) :
    ∃ i, 0 ≤ i ∧ i ≤ 1 ∧ i*T=E := by
  rcases nt.eq_or_lt with e|p
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨E/T,div_nonneg ne p.le,(div_le_one p).mpr et,div_mul_cancel₀ _ p.ne'⟩

lemma mix_left (ni : 0 ≤ i) (ui : i ≤ 1) (nc : 0 ≤ C) :
    left Q z ρ C (mix i x y) ≤ mix i (left Q z ρ C x) (left Q z ρ C y) := by
  unfold left mix
  linarith only [mul_nonneg (mul_nonneg nc (mul_nonneg ni (sub_nonneg.mpr ui))) (sq_nonneg (x-y))]

lemma mix_phi (s : Span δ) (ni : 0 ≤ i) (ui : i ≤ 1)
    (u : V ≤ U) (h : tilt δ*(Y-X) ≤ U-V) :
    phi δ (mix i X Y) (mix i U V) ≤ mix i (phi δ X U) (phi δ Y V) := by
  have b : 0 ≤ quad δ*(X-Y)^2+(U-V)*(U-V-tilt δ*(Y-X)) :=
    (add_nonneg) (mul_nonneg (pw s).le (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h))
  unfold phi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) b]

lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.06+quad δ*(X+Y)+tilt δ*V)+(V-U)*(pitch δ+tilt δ*X+U+V) := by
  unfold phi
  ring

lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.101 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.06+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]

lemma safe_left (r : Basin δ z T Q) (n : -0.101 ≤ q) (u : q ≤ z)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1) (nc : 0 ≤ C) (uc : C ≤ 3.5) :
    0 ≤ left Q z ρ C q ∧ left Q z ρ C q ≤ 1.25 := by
  have q2 : q*q ≤ 0.037 := by
    linarith only [mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr (u.trans r.uz)),u,r.uz]
  unfold left
  constructor
  · linarith only [mul_nonneg nc (sq_nonneg q),mul_le_mul_of_nonneg_right ur (sq_nonneg z),
      mul_le_mul_of_nonneg_right r.uz r.nz.le,r.mass,r.nz,u]
  linarith only [r.q1,r.nz,n,mul_nonneg nr (sq_nonneg z),
    mul_le_mul_of_nonneg_right uc (sq_nonneg q),q2]


lemma combine (ni : 0 ≤ i) (ui : i ≤ 1) (nd : 0 ≤ δ)
    (h0 : z-q₀ ≤ δ*(p-X)) (h1 : z-q₁ ≤ δ*(p-Y))
    (h : u ≤ mix i X Y) :
    z-mix i q₀ q₁ ≤ δ*(p-u) := by
  unfold mix at *
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ui),
    mul_le_mul_of_nonneg_left h1 ni,mul_le_mul_of_nonneg_left h nd]

lemma chord (r : Basin δ z T Q) (nh : 0 ≤ C) (uh : C ≤ 3.5)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1)
    (n1 : -0.101 ≤ q₁) (z0 : q₀ ≤ z) (ord : q₁ ≤ q₀) (step : q₀-q₁ ≤ 0.17*T)
    (p0 : Out δ z T Q ρ C q₀ 0) (p1 : Out δ z T Q ρ C q₁ T)
    (ni : 0 ≤ i) (ui : i ≤ 1) (et : i*T=E) :
    Out δ z T Q ρ C (mix i q₀ q₁) E := by
  let q := mix i q₀ q₁
  let U := T+q₀-0
  let V := T+q₁-T
  let X := left Q z ρ C q₀
  let Y := left Q z ρ C q₁
  have yx : Y-X ≤ 1.71*(q₀-q₁) := by
    have b : -0.71 ≤ C*(q₁+q₀) := by
      linarith only [uh,mul_le_mul_of_nonneg_left (by linarith only [n1,ord] : -0.202 ≤ q₁+q₀) nh]
    unfold Y X left
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr ord)]
  have h : tilt δ*(Y-X) ≤ U-V := by
    unfold U V
    linarith only [mul_le_mul_of_nonneg_left yx (pt r.span).le,
      mul_le_mul_of_nonneg_right (ut r.span) (sub_nonneg.mpr ord),step,ord]
  have a := mix_phi r.span ni ui
    (show V ≤ U by unfold V U; linarith only [ord,r.nt]) h
  have fq : q₁ ≤ q := by
    unfold q mix
    linarith only [mul_nonneg (sub_nonneg.mpr ui) (sub_nonneg.mpr ord)]
  have gq : q ≤ q₀ := by
    unfold q mix
    linarith only [mul_nonneg ni (sub_nonneg.mpr ord)]
  have ru : -0.101 ≤ mix i U V := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (show V ≤ U by
      unfold V U; linarith only [ord,r.nt]) (sub_nonneg.mpr ui),
      show -0.101 ≤ V by unfold V; linarith only [n1]]
  have b := phi_rise r.span (safe_left r (n1.trans fq) (gq.trans z0) nr ur nh uh).1
    (mix_left ni ui nh) ru
  have e : T+q-E=mix i U V := by unfold U V q mix; linarith only [et]
  unfold Out at *
  apply combine ni ui r.nd p0 p1
  rw [e]
  exact b.trans a

lemma interval (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T) :
    Out δ z T Q ρ C (z*(1-L)-γ*E) E := by
  obtain ⟨⟨ng,ug,nl,cap,nr,ur,nc,uc⟩,p0,p1⟩ := u
  obtain ⟨i,ni,ui,f⟩ := bridged r.nt ne et
  have c := chord r (by linarith only [nc] : 0 ≤ C) uc (by linarith only [nr] : 0 ≤ ρ) ur
    (by linarith only [cap,r.span.ud,r.nz] : -0.101 ≤ z*(1-L)-γ*T)
    (by linarith only [mul_nonneg r.nz.le nl] : z*(1-L)-γ*0 ≤ z)
    (by linarith only [mul_nonneg ng r.nt]) (by linarith only [mul_le_mul_of_nonneg_right ug r.nt])
    p0 p1 ni ui f
  rw [show mix i (z*(1-L)-γ*0) (z*(1-L)-γ*T) = z*(1-L)-γ*E by
    unfold mix; rw [← f]; ring] at c
  exact c


lemma later (r : Basin δ z T Q) (h : timing δ z T γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (l : -0.101 ≤ q) (u : q ≤ j) (m : j ≤ z) (cash : Out δ z T Q ρ C q E) :
    Out δ z T Q ρ C j E := by
  obtain ⟨ng,ug,nl,cap,nr,ur,nc,uc⟩ := h
  let X := left Q z ρ C q
  let Y := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  have n : 0 ≤ C := by linarith
  have v : 0 ≤ ρ := by linarith
  have a : Y-X ≤ j-q := by
    have t : C*(j+q) ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_left
        (by linarith only [m,u,r.uz] : j+q ≤ 0.38) n,uc]
    unfold X Y left
    linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr u)]
  have x1 : 0 ≤ X ∧ X ≤ 1.25 := safe_left r l (u.trans m) v ur n uc
  have y1 : 0 ≤ Y ∧ Y ≤ 1.25 := safe_left r (l.trans u) m v ur n uc
  have u1 : U ≤ 0.86 := by unfold U; linarith only [u,m,r.uz,r.ut,ne]
  have v1 : -0.101 ≤ V ∧ V ≤ 0.86 := by unfold V; constructor <;>
    linarith only [l,u,m,r.uz,r.ut,ne,et]
  have k0 : 0 ≤ 1.06+quad δ*(X+Y)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le (add_nonneg x1.1 y1.1),
      mul_le_mul_of_nonneg_left v1.1 (pt r.span).le,ut r.span]
  have k1 : 1.06+quad δ*(X+Y)+tilt δ*V ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add x1.2 y1.2) (pw r.span).le,
      mul_le_mul_of_nonneg_left v1.2 (pt r.span).le,ut r.span,uw r.span]
  have k2 : pitch δ+tilt δ*X+U+V ≤ 6 := by
    unfold pitch
    linarith only [r.span.ud,mul_le_mul_of_nonneg_left x1.2 (pt r.span).le,ut r.span,u1,v1.2]
  have k3 : phi δ Y V-phi δ X U ≤ 11*(j-q) := by
    rw [phi_diff,show V-U=j-q by unfold U V; ring]
    linarith only [mul_le_mul_of_nonneg_right a k0,
      mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left k2 (sub_nonneg.mpr u)]
  have k4 := mul_le_mul_of_nonneg_left k3 r.nd
  change z-q ≤ δ*(phi δ Q T-phi δ X U) at cash
  change z-j ≤ δ*(phi δ Q T-phi δ Y V)
  linarith only [k4,cash,mul_le_mul_of_nonneg_right r.span.ud (sub_nonneg.mpr u),
    mul_nonneg r.nd (sub_nonneg.mpr u)]

lemma pay (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (m : j ≤ z) (cash : z ≤ j+γ*E+z*L) :
    Out δ z T Q ρ C j E := by
  have l : -0.101 ≤ z*(1-L)-γ*E := by
    linarith only [u.1.2.2.2.1,r.span.ud,r.nz,mul_le_mul_of_nonneg_left et u.1.1]
  exact later r u.1 ne et l (by linarith only [cash]) m (interval r u ne et)


lemma mix_psi (ni : 0 ≤ i) (ui : i ≤ 1) :
    psi δ (mix i U V) ≤ mix i (psi δ U) (psi δ V) := by
  unfold psi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (sq_nonneg (U-V))]

lemma half_pay (b : Band δ z T) (h : z ≤ 2.66*δ) (ne : 0 ≤ E) (et : E ≤ T)
    (uq : q ≤ z) (cash : z ≤ q+ask δ z T*E+z*spend δ z T) :
    HalfOut δ z T q E := by
  let j := z*(1-spend δ z T)-ask δ z T*E
  have u : j ≤ q := by unfold j; linarith only [cash]
  have w : HalfOut δ z T j E := by
    obtain ⟨a,d⟩ := b.two h
    obtain ⟨i,ni,ui,f⟩ := bridged b.nt ne et
    unfold HalfOut at a d ⊢
    rw [show j=mix i (z*(1-spend δ z T)-ask δ z T*0) (z*(1-spend δ z T)-ask δ z T*T) by
      unfold j mix; rw [← f]; ring]
    apply combine ni ui b.s.pd.le a d
    refine le_trans ?_ (mix_psi ni ui)
    apply le_of_eq
    congr 1
    unfold mix
    linarith only [f]
  have l : psi δ (T+q-E)-psi δ (T+j-E) ≤ 4*(q-j) := by
    unfold psi
    linarith only [mul_le_mul_of_nonneg_right
      (show pitch δ+(T+q-E)+(T+j-E) ≤ 4 by unfold pitch; linarith only [b.s.ud,b.ut,b.uz,u,uq,ne]) (sub_nonneg.mpr u)]
  unfold HalfOut at *
  linarith only [w,mul_le_mul_of_nonneg_left l b.s.pd.le,
    mul_le_mul_of_nonneg_right b.s.ud (sub_nonneg.mpr u),mul_nonneg b.s.pd.le (sub_nonneg.mpr u)]

lemma half_move (b : Band δ z T) (h : z ≤ 2.66*δ) (f : 2*z ≤ Q)
    (ne : 0 ≤ E) (et : E ≤ T) (uq : q ≤ z)
    (_d1 : d=0 ∨ d=1)
    (cash : z ≤ q+ask δ z T*E+z*spend δ z T) :
    z-q ≤ δ*(phi δ Q T-psi δ (T+q-E)) := by
  have v := phi_rise b.s (by linarith only [b.pz] : 0 ≤ 2*z) f (by linarith only [b.nt] : -0.101 ≤ T)
  have c := cash
  exact (half_pay b h ne et uq c).trans (mul_le_mul_of_nonneg_left (sub_le_sub v le_rfl) b.s.pd.le)



lemma Band.fee_top (b : Band δ z T) : factor δ z T ≤ 0.178 := by
  unfold factor
  linarith only [b.s.ud,mul_self_le_mul_self b.pz.le b.uz,mul_nonneg b.nt (sq_nonneg z)]

lemma Band.fee_pos (b : Band δ z T) : 0 ≤ factor δ z T := by
  unfold factor
  linarith only [b.s.pd,mul_nonneg (show 0 ≤ 2.5-1.8*T by linarith only [b.ut]) (sq_nonneg z)]

lemma Basin.residual (r : Basin δ z T Q) (b : Band δ z T)
    (x1 : 4*z-2*z*z-2*j ≤ X) (x2 : 2*floor δ z T-δ*(2*z+2*z*z+2*j) ≤ δ*X)
    (ju : j ≤ U) (nj : 0 ≤ j) :
    factor δ z T ≤ δ*(2-factor δ z T)*(1.06+quad δ*X+tilt δ*U) +
      δ*factor δ z T*(2-1.9*z) := by
  obtain ⟨p,np,up,hp⟩ := result8 r.box r.sp
  have a : 2*base δ z T p-δ*(2*z+2*z*z) ≤ δ*(X+2*j) := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_left x2 (sub_nonneg.mpr up),
      mul_le_mul_of_nonneg_left x1 (mul_nonneg np r.nd)]
  have c : quad δ*(2*base δ z T p-δ*(2*z+2*z*z)) ≤ δ*(quad δ*X+tilt δ*U) := by
    linarith only [mul_le_mul_of_nonneg_left a (pw r.span).le,
      mul_le_mul_of_nonneg_left (uw r.span) (mul_nonneg r.nd nj),
      mul_le_mul_of_nonneg_left (lt r.span) (mul_nonneg r.nd nj),
      mul_le_mul_of_nonneg_left ju (mul_nonneg r.nd (pt r.span).le),
      mul_nonneg r.nd nj]
  unfold rebate at hp
  linarith only [hp,mul_le_mul_of_nonneg_left c (show 0 ≤ 2-factor δ z T by linarith only [b.fee_top])]

lemma phi_below (s : Span δ) (nx : -0.19 ≤ X) (xy : X ≤ Y) (u : 0 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have h : 0 ≤ 1.06+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add nx (nx.trans xy)) (pw s).le,
      uw s,mul_nonneg (pt s).le u]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) h]


lemma guard (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (jq : q ≤ j) (uj : j ≤ z) (sc : j-q ≤ factor δ z T*h)
    (et : E ≤ T) (u : timing δ z T γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q) :
    j-q ≤ δ*(phi δ (left Q z ρ C j) (T+j-E)-phi δ X (T+q-E)) := by
  let Y := left Q z ρ C q-2*h
  let Z := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  let n := factor δ z T
  have nj := nq.trans jq
  have k : 0 ≤ C := by linarith only [u.2.2.2.2.2.2.1]
  have v : 0 ≤ ρ := by linarith only [u.2.2.2.2.1]
  have m : ρ ≤ 1 := u.2.2.2.2.2.1
  have yx : X ≤ Y := by unfold Y; linarith only [ux]
  have ly : -z ≤ Y := by linarith only [lx,yx,nq]
  have lt : Y+((2-n)*h) ≤ Z := by
    unfold Y Z n left
    linarith only [sc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nq jq 2) k]
  have a : 4*z-2*z*z-2*j ≤ Y+Z := by
    unfold Y Z left
    linarith only [ph,jq,mul_nonneg k (sq_nonneg q),mul_nonneg k (sq_nonneg j),
      mul_le_mul_of_nonneg_right m (sq_nonneg z),mul_le_mul_of_nonneg_right r.uz r.nz.le,r.nz]
  have c : 2*floor δ z T-δ*(2*z+2*z*z+2*j) ≤ δ*(Y+Z) := by
    unfold Y Z left
    have f := mul_le_mul_of_nonneg_left
      (show 2*(Q-h)-(2*z+2*z*z+2*j) ≤
        Q-((z+ρ*z*z)+q-C*q*q)-2*h+(Q-((z+ρ*z*z)+j-C*j*j)) by
        linarith only [jq,mul_nonneg k (sq_nonneg q),mul_nonneg k (sq_nonneg j),
          mul_le_mul_of_nonneg_right m (sq_nonneg z)]) r.nd
    linarith only [f,sh]
  have ny : 0 ≤ Y+Z := by linarith only [a,uj,r.nz,mul_le_mul_of_nonneg_right r.uz r.nz.le]
  have ju : j ≤ V := by unfold V; linarith only [et]
  have nu : 0 ≤ U := by unfold U; linarith only [et,nq]
  have nv := nj.trans ju
  have sub : V-U=j-q := by unfold V U; ring
  have l := r.residual b a c ju nj
  have ab : 0 ≤ 1.06+quad δ*(Y+Z)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le ny,mul_nonneg (pt r.span).le nv]
  have ac : 2-1.9*z ≤ pitch δ+tilt δ*Y+U+V := by
    unfold pitch
    linarith only [nu,nv,r.nd,r.nz,mul_le_mul_of_nonneg_left ly (pt r.span).le,
      mul_le_mul_of_nonneg_right (SpanPrice.ut r.span) r.nz.le]
  have p : (2-n)*h*(1.06+quad δ*(Y+Z)+tilt δ*V)+(j-q)*(2-1.9*z)
      ≤ phi δ Z V-phi δ X U := by
    linarith only [phi_diff δ Y Z U V,phi_below r.span (by linarith only [lx,r.uz,nq]) yx nu,
      mul_le_mul_of_nonneg_right (show (2-n)*h ≤ Z-Y by linarith only [lt]) ab,
      mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr jq),
      congrArg (fun x => x*(pitch δ+tilt δ*Y+U+V)) sub]
  have low : 0 ≤ 1-δ*(2-1.9*z) := by
    linarith only [r.span.ud,mul_nonneg r.nd r.nz.le]
  change j-q ≤ δ*(phi δ Z V-phi δ X U)
  unfold n at p
  linarith only [mul_le_mul_of_nonneg_right l nh,mul_le_mul_of_nonneg_right sc low,
    mul_le_mul_of_nonneg_left p r.nd]


lemma refund (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (u : Ends δ z T Q γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q)
    (price : z ≤ q+γ*E+factor δ z T*h+z*L) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  let j := min z (q+factor δ z T*h)
  have jq : q ≤ j := le_min uq (le_add_of_nonneg_right (mul_nonneg b.fee_pos nh))
  have uj : j ≤ z := min_le_left ..
  have sc : j-q ≤ factor δ z T*h := sub_le_iff_le_add'.mpr (min_le_right ..)
  have p : z ≤ j+γ*E+z*L := by
    unfold j
    rcases le_total z (q+factor δ z T*h) with i|i
    · rw [min_eq_left i]
      linarith only [mul_nonneg u.1.1 ne,mul_nonneg r.nz.le u.1.2.2.1]
    rw [min_eq_right i]
    linarith only [price]
  have a := guard r b nh ph sh nq jq uj sc et u.1 lx ux
  have c := pay r u ne et uj p
  unfold Out at c
  linarith only [a,c]


open Bay.Slate (limit ceiling ceilingCost levy)

theorem move {a : ℕ} (r : Basin δ z T Q) (b : Band δ z T) (na : a ≠ 2)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (d1 : d=0 ∨ d=1)
    (lx : -z+q ≤ X) (ux : X+speed d z q+2*h ≤ Q+q-z)
    (cash : z ≤ q+limit a δ z T Q d*E+Bay.Slate.factor a δ z T*h+
      (if d = 1 then z*spend δ z T else ceilingCost a δ z T Q)) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  have le : ceilingCost a δ z T Q = z*fee δ z Q := by
    unfold ceilingCost levy fee Bay.Slate.loss
    simp only [na,false_or,ite_false]
    split <;> ring
  have ce : ceiling a δ z T Q = price δ z T Q := by simp [ceiling,price,na]
  rw [le,
    show Bay.Slate.factor a δ z T = factor δ z T from ite_eq_right na] at cash
  unfold speed at ux
  rcases d1 with rfl|rfl
  · refine refund r b nh ph sh nq uq ne et (r.high b) lx ?_ (by simpa [limit,ce] using cash)
    unfold left
    linarith only [ux]
  refine refund r b nh ph sh nq uq ne et (r.low b) lx ?_ (by simpa [limit] using cash)
  unfold left
  linarith only [ux]
end Glacier

end
end Packet617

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
lemma lift {d a z T Q H m : ℝ}
    (h : ∃ H₀, H ≤ H₀ ∧ ∃ s b n M Y w v, Bay.Table d z (z*a) (reach d z) T
      (fee d T Q) (rate d z T) Q H₀ (loss d z Q) s b n M Y w v) :
    Sufficient d a z T Q H m := by
  obtain ⟨H₀,l,s,b,n,M,Y,w,v,x⟩ := h
  refine ⟨_,l,0,_,_,le_rfl,le_rfl,le_rfl,s,b,n,M,Y,w,v,x.ns,x.nb,x.nm,x.nM,x.nY,x.nw,x.nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,u⟩ := x.get f nf uf
  refine ⟨j,p,o,t,x,y,i,u.nj,u.np,u.pt,u.nt,u.ut,u.no,u.uo,u.nx,u.ux,u.ny,u.uy,u.ni,
    ?_,?_,?_,?_,?_⟩
  · simpa only [primary,quote,test,mark,Bay.primary,Bay.quote,Bay.test,Bay.mark,
      zero_mul,mul_zero,add_zero,sub_zero] using u.first
  · simpa only [primary,quote,test,mark,Bay.primary,Bay.quote,Bay.test,Bay.mark,
      zero_mul,mul_zero,add_zero,sub_zero] using u.last
  · simpa only [secondary,slope,Bay.secondary,Bay.slope,zero_mul,mul_zero,sub_zero] using u.two
  · simpa only [third,Bay.third,zero_mul,mul_zero,add_zero] using u.three
  · simpa only [fourth,Bay.fourth,zero_mul,mul_zero,add_zero] using u.four
end Gale.Soar

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Bay.Slate
open Strong Sample Infer Boost Coast Soft Track Arcs
open Fold (ask)

variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}


def Route2 (b : ℕ) (δ z T Q H m : ℝ) :=
  ∀ a, 1.38 ≤ a → a ≤ 4.001 → 0.04 < z → Gale.Soar.Sufficient δ a z T Q H m ∨ b = 5 ∧ Swell.Heron.Sufficient δ a z T Q H m

lemma ask_new (s : Board δ H m T z Q b) (h : b ≠ 2 → Route2 b δ z T Q H m)
    (last : b = 2 → Last δ z T) (base : Iris.Bound G X w l δ)
    (sys : WeightSys G X w l δ b) (total : (∑ i ∈ X,w i) = m)
    (len : lengthCost X w l = T) (eh : (∑ i ∈ X,w i * surplus G X w z i) = H)
    (r : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T E P J H D)
    (var : variance Y w t ≤ δ) (eq : γ = fare b δ z T Q (k/z)) (fn : ν = factor b δ z T) :
    (k ≤ 1.35*z ∧ z ≤ D.total+ask δ z T*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+z*spend δ z T) ∨
    z ≤ D.total+ceiling b δ z T Q*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+ceilingCost b δ z T Q := by
  obtain ⟨eg,_,at0,at1⟩ := s.prices (k/z)
  rw [← eq] at eg at0 at1
  have pk := r.powerful (s.strong.trans
    (mul_le_mul_of_nonneg_left eg (sub_nonneg.mpr s.sd.le))) s.sd
  have nk := mul_nonneg r.nν r.nJ
  have ek := div_mul_cancel₀ k s.pz.ne'
  have deal : 1-δ+variance Y w t ≤ 1 := by linarith only [var]
  have bud : ask δ z T*E+0.24999*k < z := by
    linarith only [r.budget,r.nP,nk,mul_le_mul_of_nonneg_right eg r.nE]
  rcases le_total (k/z) 1.1 with lo|hi
  · rw [at0 (.inl (by linarith))] at r
    have w₀ := r.survey.pos.mono r.survey.sub
    have u := base.lower r.survey.sub r.survey.cl (part_sub ..)
      (main_pos w₀ t).nn (fun j hj => main_le r.survey.cut w₀.nn (part_sub _ _ hj))
    rw [r.survey.mass,r.len] at u
    have extra : δ+(1-k/z)*z ≤ E := by linarith only [r.edge,u,ek]
    have f : Rose.Frame δ z (ask δ z T) c k (k/z) T E (P+ν*J) (variance Y w t) :=
      ⟨s.ld,s.ud,s.pz,s.bound,r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,add_nonneg r.nP nk,s.room,lo,s.cone,by linarith only [s.cap,s.base],
        s.trend,extra,by
          by_cases two : b = 2
          · exact .inr (s.last_slope two)
          · exact .inl (by linarith only [s.many two,s.cap]),
        s.price_cap,deal,bud⟩
    obtain ⟨_,_,x⟩ := f.low (step b δ z) J
    have j := Shell.apply_claim r pk x
    rw [paid_eq] at j
    exact Or.inl ⟨by linarith only [(div_le_iff₀ s.pz).mp lo,s.pz],
      le_trans (by simpa only [add_assoc,zero_mul,zero_add] using j) (add_le_add_right s.major _)⟩
  rcases le_or_gt z 0.04 with small|big
  · rw [at0 (.inr (.inr small))] at r
    have f : Fold.Poppy.Frame δ z (ask δ z T) c k (k/z) T E P (variance Y w t) :=
      ⟨s.ld,s.ud,s.pz,by linarith only [small],r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,r.nP,s.sprout small,deal,bud⟩
    obtain ⟨_,x⟩ := f.near (H:=H) (e:=step b δ z) hi small r.nν (le_refl 0) r.nJ
    exfalso
    linarith only [r.bad,r.apply_claim pk x]
  have uc : c ≤ 1 := by linarith only [r.edge,(le_div_iff₀ s.pz).mp hi,s.pz]
  have ua : k/z ≤ 4.001 := (div_le_iff₀ s.pz).mpr (by
    linarith only [r.budget,r.nP,nk,mul_nonneg r.nγ r.nE,s.pz])
  have uk : k ≤ 1 := by linarith only [(div_le_iff₀ s.pz).mp ua,s.bound]
  have zz : z*(k/z)=k := mul_div_cancel₀ _ s.pz.ne'
  have cheap (R H₀ L : ℝ) (bnd : H+m*z ≤ R) (low : H ≤ H₀)
      (tr : ∃ s b₀ m₀ M Y w v, Table δ z (z*(k/z)) (step b δ z) T
        (Bog.fee δ z T) ν R H₀ L s b₀ m₀ M Y w v) :
      z ≤ D.total+γ*D.defect Y w l+ν*D.margin Y w (surplus G X w z)+L := by
    obtain ⟨_,_,_,_,_,_,_,tab⟩ := tr
    rw [zz] at tab
    have le := s.below.trans eg
    have st : Stage δ z k (step b δ z) T (Bog.fee δ z T) ν R H₀
        c E J (P+(γ-Bog.fee δ z T)*E) (variance Y w t) H m :=
      ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,by
        have d := s.pd
        have n := s.nt
        have a := s.pz
        unfold Bog.fee
        positivity,
        r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,add_nonneg r.nP (mul_nonneg (sub_nonneg.mpr le) r.nE),
        by linarith only [r.budget],deal,bnd,low⟩
    have y := raise_cost le r.nE pk.le (st.deliver tab)
    have u := Boost.apply_charge r sys.cap s.bm pk y
    rw [paid_eq] at u
    simpa only [add_assoc,zero_mul,zero_add] using u
  by_cases t₂ : b = 2
  · have l := s.last t₂
    right
    rw [ceilingCost,ite_eq_left t₂,ceiling,ite_eq_left (Or.inl t₂),← at0 (.inr (.inl t₂))]
    apply le_trans _ (add_le_add_right s.low_spend _)
    apply cheap (δ*((2.09+T)*(2.09+T)-2.09)) (δ*((2.09+T)*(2.09+T)-2.09)-2*z)
    · linarith only [s.eq,l]
    · linarith only [s.eq,l,mul_le_mul_of_nonneg_right s.hm s.pz.le]
    rw [fn,factor,step,ite_eq_left t₂,ite_eq_left t₂]
    exact last t₂ _ hi ua big
  rcases le_total (k/z) 1.29 with mid|m₁
  · left
    refine ⟨by linarith only [(div_le_iff₀ s.pz).mp mid,s.pz],?_⟩
    rw [← at0 (.inl mid)]
    apply le_trans _ (add_le_add_right s.low_spend _)
    apply cheap (Meadow.height T) (Meadow.short z T)
    · unfold Meadow.height
      exact s.eq.le.trans s.cap
    · exact s.mid t₂
    rw [fn,factor,step,ite_eq_right t₂,ite_eq_right t₂]
    exact Meadow.reach s.ld s.ud hi mid (by linarith only [big]) s.bound s.nt s.ut
  rcases le_total (k/z) 1.38 with mid|high
  · exfalso
    have j : z ≤ D.total+γ*D.defect Y w l+ν*D.margin Y w (surplus G X w z)+0 := by
      apply cheap (Wheel.height T) (Wheel.short δ z T)
      · unfold Wheel.height
        exact s.eq.le.trans s.cap
      · exact s.turn t₂ big.le
      rw [fn,factor,step,ite_eq_right t₂,ite_eq_right t₂]
      exact Wheel.reach s.ld s.ud m₁ mid big.le s.bound s.nt (s.half_top t₂ big.le)
    have bad := r.bad
    rw [paid_eq] at bad
    linarith only [bad,j]
  have f : γ = Haven.fee δ T Q := at1 high t₂ big
  have no : ¬ (b = 2 ∨ z ≤ 0.04) := by simp [t₂,not_le.mpr big]
  have u : step b δ z = Haven.reach δ z := ite_eq_right t₂
  have p : ν = Haven.rate δ z T := fn.trans (ite_eq_right t₂)
  have sqeq : sq G X w = Q + m := by
    have id : (∑ i ∈ X,w i * surplus G X w z i) = sq G X w-(1+z)*∑ i ∈ X,w i := by
      rw [sq,rect_load,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold surplus; ring
    rw [total] at id
    linarith only [s.eq,id,eh]
  right
  rw [ceilingCost,ite_eq_right t₂,ceiling,levy,ite_eq_right no,ite_eq_right no,← f]
  rcases h t₂ _ high ua big with std|⟨five,sp⟩
  · obtain ⟨H₀,low,ρ,Λ,Δ,nρ,uΛ,hΔ,_,_,_,_,_,_,_,tab⟩ := std
    rw [zz,← u,← f,← p] at tab
    have st : Stage δ z k (step b δ z) T γ ν Q H₀ c E J P (variance Y w t) H m :=
      ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,s.pos.trans_le eg,r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,r.nP,
        r.budget.le,deal,s.eq.le,low⟩
    have sh := Gale.shift (z:=z) (K:=Δ-Q) sys nρ uΛ total len
      (by linarith only [hΔ,sqeq])
    have x := Gale.apply_charge r sh sys.cap s.bm pk (Gale.deliver st tab)
    rw [paid_eq] at x
    simpa [add_assoc] using x
  obtain ⟨H₀,low,ρ,Λ,Δ,nρ,uΛ,hΔ,_,_,_,_,_,_,_,tab⟩ := sp
  rw [zz,← u,← f,← p] at tab
  have st : Stage δ z k (step b δ z) T γ ν (5*z+H₀) H₀ c E J P (variance Y w t) H 5 :=
    ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,s.pos.trans_le eg,r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,r.nP,
      r.budget.le,deal,by linarith only [low],low⟩
  have sh := Gale.shift (z:=z) (K:=Δ-Q) sys nρ uΛ total len
    (by linarith only [hΔ,sqeq])
  suffices xx : z ≤ D.total+D.margin Y w (price G X Y w l z γ ν 0 t)+loss δ z Q by
    rw [paid_eq] at xx
    simpa [add_assoc] using xx
  by_contra! ch
  have x := Swell.cost r ch
  have a : 0 ≤ ∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν 0 t i :=
    sum_nonneg fun i hi => mul_nonneg (r.wk.nn _ hi) (r.nL _ (tail_sub _ _ hi))
  have tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-loss δ z Q := by linarith only [x,a]
  exact (not_le.mpr ch) (Swell.apply_charge r sh sys.cap (by norm_num [five]) pk ch
    (Swell.deliver st tight tab))


lemma offer_new [Fintype V] {b : ℕ} (h : WeightSys G X w l δ b) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+step b δ z))
    (s : Board δ (∑ i ∈ X,w i*surplus G X w z i) m T z Q b)
    (ht : b ≠ 2 → Route2 b δ z T Q (∑ i ∈ X,w i*surplus G X w z i) m)
    (total : (∑ i ∈ X,w i)=m)
    (last : b = 2 → Last δ z T) (base : Iris.Bound G X w l δ)
    (r : Chart G Y w (schedule G X Y w l b δ z T Q t) t g δ 0.49998 P D)
    (j : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Deal D' G X Y w l b δ z T Q d := by
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  let γ := fare b δ z T Q (k/z)
  let ν := factor b δ z T
  have ng : 0 ≤ γ := (s.pos).le.trans (s.prices _).1
  have ug : γ ≤ ceiling b δ z T Q := (s.prices _).2.1
  have nv : 0 ≤ ν := s.nv
  have pw := h.pos.mono sub
  have nn : Nonneg Y (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  unfold schedule at r
  rw [active_eq r.cut] at r
  rcases le_total z D.total with u|u
  · obtain ⟨E,p,q,_⟩ := r.pat.thin s.sd.le s.pz u
    exact ⟨E,0,free s.over_nn p q.le (by
      linarith only [q,mul_nonneg (ng.trans ug) (p.defect_nn fun i hi => h.len _ (sub hi)),
        mul_nonneg nv (p.margin_nn nn)])⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ ν 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,free s.over_nn r.pat u (by
      linarith only [ok,mul_le_mul_of_nonneg_right ug (r.pat.defect_nn fun i hi => h.len _ (sub hi))])⟩
  have y : Survey G X Y w l t δ c k (1+step b δ z) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,s.pd.le,s.sd.le⟩
  have pr : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,j,s.pz.le,ng,nv,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  rcases ask_new s ht last base h total len rfl pr var rfl rfl with ⟨sm,paid⟩|paid
  case inr =>
    refine ⟨D,0,r.pat.toValid,Or.inl rfl,u,?_,by simpa [limit] using paid⟩
    have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.pat.residual)
    unfold speed
    linarith only [a,Savings.half r.pat]
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,u,?_,by simpa [limit] using paid⟩
  have e := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat j (by linarith only [s.ud] : δ ≤ 0.06) u
    (by linarith only [s.bound] : z ≤ 0.224) (by linarith only [e,s.pz])
  have en := tight sav (by linarith only [e])
  unfold speed
  linarith only [en,sq_nonneg D.total]


section
open Multiply

variable [Fintype V] {n : ℕ} [NeZero n]

lemma obtain_new (hs : WeightSys (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ b)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+step b δ z))
    (s : Board δ (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z Q b)
    (ht : b ≠ 2 → Route2 b δ z T Q (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m) (big : 200 ≤ n)
    (total : (∑ i ∈ Multiply.copies X n,divide w n i)=m)
    (last : b = 2 → Last δ z T)
    (base : Iris.Bound (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Deal D (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) b δ z T Q d := by
  have sd : δ < 1 := by linarith only [s.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let L := schedule (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) b δ z T Q
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    have c := sub_nonneg.mpr (hs.len _ (sub' hi))
    have u := sub_nonneg.mpr (mi _ (sub' hi))
    unfold L schedule Track.price
    rw [zero_mul,add_zero]
    exact add_nonneg (mul_nonneg ((s.pos).le.trans (s.prices _).1) c)
      (mul_nonneg (s.nv) u)
  obtain ⟨t,g,P,D,r,j,c⟩ := Multiply.acquire G pw n L (schedule_cont ..) pl
    (fun t => uniform_price w l z _ _ 0 t) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact offer_new hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide s ht total last base r j
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,s.ld,s.bound,mul_le_mul_of_nonneg_left u s.pd.le]))

end



lemma last_route (s : Board δ H m T z Q b) (e : b=2) : Last δ z T := by
  intro a h u z4
  rcases le_total a 1.29 with l|l
  · exact Dusk.reach s.ld s.ud h l z4.le (by linarith only [s.tiny e]) s.nt s.ut
  exact Sun.reach s.ld s.ud l u z4.le (s.tiny e) s.nt (by linarith only [s.cap,s.base,z4])

def Corridor (δ z T Q H m : ℝ) (b : ℕ) :=
  ∀ a, 1.85 ≤ a → a ≤ 4.001 → 0.098 ≤ z → 4 ≤ b → b ≤ 5 →
    Gale.Soar.Sufficient δ a z T Q H m ∨ b = 5 ∧ Swell.Heron.Sufficient δ a z T Q H m

lemma route (s : Board δ H m T z Q b) (c : Corridor δ z T Q H m b)
    (ne : b ≠ 2) : Route2 b δ z T Q H m := by
  intro a la ua lz
  have ut := s.half_top ne lz.le
  obtain ⟨ht,hl,t,n,u,e,h⟩ := Ridge.geometry s.ld s.ud s.pz s.nt ut
    (s.triple ne) s.eq s.nh s.pal s.cap
  have r (w : Ridge.Ready δ a z T) : Gale.Soar.Sufficient δ a z T Q H m :=
    Gale.Soar.lift ⟨_,h,Jet.charge_table (w hl ht) n u e⟩
  rcases le_total a 1.85 with a1|a1
  · left
    apply r
    apply Ridge.wave0 ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [s.ld,s.ud,la,ua,lz,s.bound,s.nt,ut,a1]
  rcases le_total z 0.098 with z1|z1
  · left
    apply r
    apply Ridge.wave1 ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [s.ld,s.ud,la,ua,lz,s.bound,s.nt,ut,a1,z1]
  by_cases b3 : b=3
  · left
    exact Gale.Soar.lift (Jet.small Jet.wave3 s b3 a1 ua z1)
  by_cases b6 : 6 ≤ b
  · left
    exact Gale.Soar.lift (Jet.big Jet.wave6 s b6 a1 ua z1)
  have := s.two
  exact c a a1 ua z1 (by omega) (by omega)

end Bay.Slate
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Arcs Coast SpanPrice
open Bay.Slate (Span Board)

def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.53*lengthCost X w l ≤ 1.012 ∧
    energy G X w a+((∑ i ∈ X,w i)-(a:ℝ))+1.53*lengthCost X w l ≤ 1.012

variable {z d T : ℝ}

def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2.08*δ ∧ M ≤ δ*phi δ (A+M) T

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))

section
variable {A M A' T' M' Q q : ℝ}

lemma cap (p : Span δ) (n : 0 ≤ Q) (nt : 0 ≤ T) (u : Q+1.53*T ≤ 1.012) :
    phi δ Q T ≤ 2.07 := by
  have x : Q+1.53*T ≤ 1.012 := by linarith only [u,p.ud]
  have b : phi δ Q T ≤ 1.06*Q+pitch δ*T+
      (0.77*Q+0.66*T)*(Q+1.53*T) := by
    unfold phi
    linarith only [mul_le_mul_of_nonneg_right (uw p) (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) (mul_nonneg n nt),
      mul_nonneg n nt,sq_nonneg T]
  unfold pitch at b
  linarith only [b,x,n,nt,mul_le_mul_of_nonneg_right p.ud nt,mul_le_mul_of_nonneg_left x
    (show 0 ≤ 0.77*Q+0.66*T by positivity)]

lemma negative (p : Span δ) (na : 0 ≤ A) (nt : 0 ≤ T) (s : A+1.53*T ≤ 1.012)
    (m : M ≤ 0) : Limit δ A T M := by
  have k : δ*(1.06+tilt δ*T) ≤ 1 := by
    have t : tilt δ*T ≤ 1.2 := by
      linarith only [na,s,mul_le_mul_of_nonneg_right (SpanPrice.ut p) nt]
    linarith only [p.ud,mul_le_mul_of_nonneg_left t p.pd.le]
  refine ⟨by linarith only [p.pd,m],?_⟩
  have h : M*(1.06+tilt δ*T) ≤ phi δ (A+M) T := by
    unfold phi pitch
    linarith only [na,nt,mul_nonneg p.pd.le nt,sq_nonneg T,mul_nonneg (pw p).le (sq_nonneg (A+M)),
      mul_nonneg (pt p).le (mul_nonneg na nt)]
  linarith only [mul_le_mul_of_nonneg_left h p.pd.le,mul_le_mul_of_nonpos_right k m]

lemma rises (p : Span δ) (na : 0 ≤ A') (ua : A' ≤ A)
    (nt : 0 ≤ T') (lt : T' ≤ T) (s : A+1.53*T ≤ 1.012)
    (nm : 0 ≤ M) (lm : M ≤ M') (b : Limit δ A' T' M') : Limit δ A T M := by
  have n := na.trans ua
  have nn := nt.trans lt
  have ax := phi_rise p (add_nonneg na (nm.trans lm)) (add_le_add_left ua M')
    (by linarith only [nt] : -0.101 ≤ T')
  have ay : phi δ (A+M') T' ≤ phi δ (A+M') T := by
    linarith only [phi_diff δ (A+M') (A+M') T' T,mul_nonneg (sub_nonneg.mpr lt)
      (show 0 ≤ pitch δ+tilt δ*(A+M')+T'+T by
        unfold pitch
        linarith only [p.pd,nt,nn,mul_nonneg (pt p).le (add_nonneg n (nm.trans lm))])]
  have t : 1.06+quad δ*(A+M+(A+M'))+tilt δ*T ≤ 5 := by
    linarith only [s,n,nn,lm,b.1,p.ud,mul_le_mul_of_nonneg_right (uw p)
      (add_nonneg (add_nonneg n nm) (add_nonneg n (nm.trans lm))),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) nn]
  have a : phi δ (A'+M') T' ≤ phi δ (A+M) T+5*(M'-M) := by
    linarith only [ax,ay,phi_diff δ (A+M) (A+M') T T,
      mul_le_mul_of_nonneg_left t (sub_nonneg.mpr lm)]
  refine ⟨lm.trans b.1, ?_⟩
  linarith only [b.2,mul_le_mul_of_nonneg_left a p.pd.le,
    mul_nonneg (sub_nonneg.mpr lm) (show 0 ≤ 1-5*δ by linarith only [p.ud])]

end

lemma cut_weights {m : ℝ} (h : WeightSys G X w l δ a) (pa : 0 < a) (box : Box G X w l δ) (ud : δ ≤ 1)
    (lb : (a:ℝ) ≤ m) (ub : m ≤ ∑ i ∈ X, w i) :
    ∃ v, WeightSys G X v l δ a ∧ Box G X v l δ ∧ (∑ i ∈ X, v i) = m ∧
      energy G X v a ≤ energy G X w a ∧ lengthCost X v l ≤ lengthCost X w l ∧
      (∀ i ∈ X,v i ≤ w i) := by
  have pm : 0 < m := lt_of_lt_of_le (by exact_mod_cast pa) lb
  let q := m / ∑ i ∈ X, w i
  have pt := pm.trans_le ub
  have pq : 0 < q := div_pos pm pt
  have uq : q ≤ 1 := (div_le_one pt).mpr ub
  let v := fun i => q*w i
  have hh := h.scale ud pq uq
  have e : ∑ i ∈ X, v i = m := by unfold v; rw [← mul_sum]; exact div_mul_cancel₀ _ pt.ne'
  refine ⟨v,hh,box.mono (fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq),e,?_,?_,fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq⟩
  · have u : sq G X v = q^2*sq G X w := by
      simp only [sq,rect,mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      unfold v; ring
    have g := hh.energy_mass pa
    change 2*(∑ i ∈ X, v i) ≤ sq G X v + a at g
    rw [e,u] at g
    have j : (∑ i ∈ X, w i) ≤ sq G X w := by linarith only [h.energy_mass pa,lb,ub]
    have eq : q*(∑ i ∈ X, w i) = m := div_mul_cancel₀ _ pt.ne'
    have b : (∑ i ∈ X, w i) ≤ q*sq G X w := by
      apply le_of_mul_le_mul_left _ pq
      linarith only [g,lb,eq]
    rw [energy,energy,u,e]
    linarith only [eq,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr uq),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uq)]
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h.pos.nn i hi) uq)
      (sub_nonneg.mpr (h.len _ hi))

lemma reduce (h : WeightSys G X w l δ a) (pa : 0 < a) (p : Span δ)
    (box : Box G X w l δ) (ir : Iris.Bound G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, WeightSys G X v l δ a → Box G X v l δ → Iris.Bound G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2.08*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.pd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact negative p (h.energy_nn pa) nn ok.1 (sub_nonpos.mpr sm)
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2.08*δ) with sm|lg
  · exact bound _ h box ir ok big sm
  obtain ⟨v,d,b,e,y,t,sm⟩ := cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    constructor <;> linarith only [ok.1,ok.2,y,t,lg,e]
  have z := bound _ d b (ir.shrink (Subset.refl _) sm) s (by rw [e]; linarith) e.le
  have nv := d.energy_nn pa
  have c := cap p (add_nonneg nv (show 0 ≤ (∑ i ∈ X,v i)-(a:ℝ) by linarith only [e,pd]))
    (len_nonneg d.pos.nn d.len) (by unfold Safe at s; linarith only [s.2,e])
  linarith only [e,z.2,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : WeightSys G X w l δ 1) (gap : Sharp.Gap X l) (p : Span δ)
    (s : Safe G X w l 1) : Target G X w l δ 1 := by
  have pd := p.pd
  have ud := p.ud
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  rcases le_total (∑ i ∈ X, w i) ((1:ℕ):ℝ) with c|c
  · exact negative p n nt s.1 (sub_nonpos.mpr c)
  have a := phi_rise p (show (0:ℝ) ≤ 0 from le_rfl) (add_nonneg n (sub_nonneg.mpr c))
    (show -0.101 ≤ lengthCost X w l by linarith only [nt])
  unfold Target Limit
  unfold Safe at s
  simp only [Nat.cast_one,phi,zero_mul,zero_add,mul_zero,add_zero] at a
  have k : (2+1.04*δ+lengthCost X w l)*lengthCost X w l ≤ 2 := by
    have m : lengthCost X w l ≤ 0.67 := by linarith only [n,s.1]
    linarith only [mul_le_mul_of_nonneg_right ud nt,mul_le_mul_of_nonneg_right m nt,m]
  rw [Nat.cast_one]
  exact ⟨by linarith only [j,pd,mul_le_mul_of_nonneg_left k pd.le],
    by
      apply le_trans (by linarith only [j] :
        _ ≤ δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l))
      apply mul_le_mul_of_nonneg_left _ pd.le
      apply le_trans _ a
      unfold pitch
      linarith only [nt,mul_le_mul_of_nonneg_right ud nt]⟩

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    WeightSys G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Iris.Bound G' X' w' l' δ ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))


def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, WeightSys N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b → Safe N Y v t b → Target N Y v t δ b

lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,ir,u,back⟩ := s
  exact back (j t b g ir pa u)


def value (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ))

abbrev State (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ z : ℝ) :=
  Board δ (∑ i ∈ X,w i*surplus G X w z i) (∑ i ∈ X,w i)
    (lengthCost X w l) z (value G X w a) a

abbrev Offer (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ) (a : ℕ) (δ z d : ℝ) :=
  Bay.Slate.Deal D G X Y w l a δ z (lengthCost X w l) (value G X w a) d

lemma state (p : Span δ) (h : WeightSys G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ba : 2 ≤ a) (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2.08*δ)
    (range : Safe G X w l a) (pz : 0 < z) : State G X w l a δ z := by
  refine ⟨p,pz,len_nonneg h.pos.nn h.len,?_,ba,ge,?_,Mast.excess G X w a z,?_,?_,?_⟩
  · linarith only [h.energy_nn (by omega : 0 < a),range.1]
  · linarith only [up,p.ud]
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · unfold value energy
    linarith only [h.test]
  · unfold value
    linarith only [range.2]

lemma band {H m Q : ℝ} (v : Board δ H m T z Q a) : Band δ z T :=
  ⟨v.toSpan,v.pz,v.bound,v.nt,v.ut,v.room⟩

lemma bottom {H m Q h : ℝ} (v : Board δ H m T z Q a) (g : 3 ≤ m) (e : h ≤ H) :
    floor δ z T ≤ δ*(Q-h) := by
  have l : z ≤ δ*(m-1+2.23*T) := by
    apply le_of_mul_le_mul_left _ (by linarith only [g] : 0 < m)
    linarith only [v.mz,v.pal,mul_nonneg (mul_nonneg v.pd.le v.nt)
      (show 0 ≤ 0.23*m-T by linarith only [g,v.ut])]
  unfold floor
  linarith only [mul_le_mul_of_nonneg_right l v.pz.le,
    mul_le_mul_of_nonneg_left (show m*z ≤ Q-h by linarith only [v.eq,e]) v.pd.le]

lemma basin {H m Q : ℝ} (v : Board δ H m T z Q a) (g : 3 ≤ m) : Basin δ z T Q := by
  have c := v.cap
  refine ⟨v.toSpan,v.pz,v.bound,v.nt,v.ut,by linarith only [c],?_,?_⟩
  · simpa using bottom v g v.nh
  linarith only [v.mz,mul_le_mul_of_nonneg_right g v.pz.le]

lemma sharp {H m Q : ℝ} (s : Board δ H m T z Q a) : z ≤ 0.188 := by
  by_contra! h
  have u : 1.012-1.53*T-z*(1-2.34*T) ≤ 0.824 := by
    linarith only [h,mul_nonneg s.nt (show 0 ≤ 1.53-2.34*z by linarith only [s.bound])]
  linarith only [s.trend,mul_le_mul_of_nonneg_left u s.pd.le,s.ud,
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.188) h.le]

lemma rate {q : ℝ} (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) (uz : z ≤ 0.188) :
    1.53*q ≤ speed d z q := by
  have w := pow_le_pow_left₀ nq uq 2
  unfold speed
  rcases b with rfl|rfl <;> linarith only [nq,w,mul_le_mul_of_nonneg_right (uq.trans uz) nq]
lemma go [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (u : State G X w l (a+1) δ z)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2.08*δ)
    (big : 3 ≤ ∑ i ∈ X,w i)
    (na : a+1 ≠ 2) (v : Offer D G X (row G X x) w l (a+1) δ z d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := Bay.Slate.arrange h sub n v
  have t := v.valid.ordered_step h hx er
  have r := rate v.kind v.valid.total_nn v.small (sharp u)
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have nf : Nonneg X (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi i hi)
  have nn := v.valid.margin_nn (fun i hi => nf i (sub hi))
  have eu := Mast.excess G X w (a+1) z
  have b := basin u big
  have k := Mast.bill v.valid sub h.pos nf
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,
    ir.step v.valid.toReady sub h.len R,?_,?_⟩
  · unfold Safe
    rw [new_total D sub,n,e]
    have cap := u.cap
    unfold value at cap
    push_cast at cap ge ⊢
    constructor <;> linarith only [cap,ge,v.small,nd,s,r,nn]
  intro tail
  unfold Target Limit at *
  rw [new_total D sub,n,e] at tail
  refine ⟨by linarith only [up],?_⟩
  have m := move b (band u) na nn
    (by unfold value; linarith only [eu,k,mul_le_mul_of_nonneg_right big u.pz.le])
    (bottom u big k) v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) v.kind
    (X:=energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      ((∑ i ∈ X,w i)-(1+z)+D.total-(a:ℝ)))
    (by push_cast at ge; linarith only [ge,t.energy_nn pa])
    (by unfold value; push_cast; linarith only [s]) v.cost
  unfold value at m
  push_cast at m ⊢
  linarith only [m,tail.2]


lemma endgame [Fintype V] [Fintype W] (h : WeightSys G X w l δ (1+1))
    (gap : Sharp.Gap X l) (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (p : Span δ) (u : State G X w l (1+1) δ z)
    (up : (∑ i ∈ X,w i) ≤ ((1+1:ℕ):ℝ)+2.08*δ)
    (v : Offer D G X (row G X x) w l (1+1) δ z d) : Target G X w l δ (1+1) := by
  have sub := row_sub G X x
  obtain ⟨R,er,_⟩ := v.valid.save_order
  have t := v.valid.ordered_step h hx er
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have eu := Mast.excess G X w (1+1) z
  have bq : 2*z ≤ energy G X w (1+1) + ((∑ i ∈ X,w i)-((1+1:ℕ):ℝ)) := u.base
  have ub : z ≤ 2.66*δ := by
    have y := u.mb
    norm_num at y
    linarith only [u.slope,mul_le_mul_of_nonneg_left
      (show (∑ i ∈ X,w i)-1+2.34*lengthCost X w l ≤ 2.66 by linarith only [y,u.ut]) p.pd.le]
  have m := half_move (band u) ub bq nd
    (Climb.def_le h sub v.valid) v.small v.kind (by
      have d₁ := v.kind
      have v1 := v.cost
      rcases d₁ with rfl|rfl <;> simpa [Bay.Slate.limit,Bay.Slate.factor,Bay.Slate.ceiling,
        Bay.Slate.ceilingCost,show Bay.Slate.spend δ z (lengthCost X w l) = spend δ z (lengthCost X w l) by rfl] using v1)
  have n' := len_nonneg t.pos.nn t.len
  have f := Sharp.last t (gap.update v.valid.toReady sub) p.pd.le
    (by linarith only [p.ud] : δ ≤ 0.06) e
  rw [e] at n'
  rw [new_total D sub,n] at f
  refine ⟨by linarith only [up],?_⟩
  unfold psi pitch at m
  push_cast at m ⊢
  linarith only [m,f]


lemma restore [Fintype W] {N : Web W} {Y : Finset W} {v u : W → ℝ}
    (p : Span δ) (safe : Safe G X w l a) (ge : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (j : Holds δ b) (pb : 0 < b)
    (h : WeightSys N Y v u δ b) (box : Box N Y v u δ) (gap : Sharp.Gap Y u) (ir : Iris.Bound N Y v u δ)
    (ae : energy N Y v b ≤ energy G X w a)
    (te : lengthCost Y v u ≤ lengthCost X w l)
    (me : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ Y,v i)-(b:ℝ)) : Target G X w l δ a := by
  obtain ⟨t,d,bx,e,y,f,sm⟩ := cut_weights (m:=(b:ℝ)+((∑ i ∈ X,w i)-(a:ℝ))) h pb box p.sd.le
    (le_add_of_nonneg_right (sub_nonneg.mpr ge)) (by linarith only [me])
  have s : Safe N Y t u b := by
    unfold Safe at *
    constructor <;> linarith only [safe.1,safe.2,ae,te,y,f,e]
  exact rises p (d.energy_nn pb) (y.trans ae) (len_nonneg d.pos.nn d.len) (f.trans te)
    safe.1 (sub_nonneg.mpr ge) (by linarith only [e]) (j d bx gap (ir.shrink (Subset.refl _) sm) pb s)

lemma skip [Fintype V] (j : Holds δ a) (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Target G X w l δ (a+1) := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))

  refine restore p safe ge j pa t (v.box box sub R) (gap.update v.toReady sub)
    (ir.step v.toReady sub h.len R) (by linarith only [s,sq_nonneg z]) (by linarith only [e,nd]) ?_
  rw [new_total (Arcs.empty V) sub,n,empty_total]
  push_cast
  linarith only [nz]


section
variable {A M A' T' M' Q c P : ℝ}

lemma wide_bound (p : Span δ) (nt : 0 ≤ T) (na : 0 ≤ A) (nm : 0 ≤ M)
    (uc : c ≤ 1.06+quad δ*(A+M))
    (h : δ*phi δ (A+M) T < M) :
    δ*c*(A+M) < M := by
  have k : 0 ≤ pitch δ+tilt δ*(A+M)+T := by
    unfold pitch
    linarith only [p.pd,nt,mul_nonneg (pt p).le (add_nonneg na nm)]
  unfold phi at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right uc (add_nonneg na nm)) p.pd.le,
    mul_nonneg p.pd.le (mul_nonneg nt k)]

lemma wide_smaller (p : Span δ) (lt : T' ≤ T) (nt : 0 ≤ T') (na : 0 ≤ A')
    (ua : A' ≤ A) (nm : 0 ≤ M') (lm : M' ≤ M)
    (uc : c ≤ 1.06+quad δ*(A+M))
    (h : δ*phi δ (A+M) T < M) (h' : M' ≤ δ*phi δ (A'+M') T') :
    δ*c*((A+M)-(A'+M')) < M-M' := by
  have a : 0 ≤ A'+M' := add_nonneg na nm
  have k : 0 ≤ pitch δ+tilt δ*(A'+M')+T'+T := by
    unfold pitch
    linarith only [p.pd,nt,lt,mul_nonneg (pt p).le a]
  have l : c ≤ 1.06+quad δ*((A'+M')+(A+M))+tilt δ*T := by
    linarith only [uc,mul_nonneg (pw p).le a,mul_nonneg (pt p).le (nt.trans lt)]
  have y : c*((A+M)-(A'+M')) ≤ phi δ (A+M) T-phi δ (A'+M') T' := by
    linarith only [phi_diff δ (A'+M') (A+M) T' T,
      mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (add_le_add ua lm)),
      mul_nonneg (sub_nonneg.mpr lt) k]
  linarith only [h,h',mul_le_mul_of_nonneg_left y p.pd.le]

lemma wide_cash (d : 0 < 1-δ*c) (h : δ*c*(A+M) < M) :
    δ*(c/(1-δ*c)*A) ≤ M := by
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ d]
  linarith only [h]
end

lemma wide [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : WeightSys G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (v : State G X w l a δ z)
    (up : (∑ i ∈ X,w i) ≤ (a:ℝ)+2.08*δ)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+Bay.Slate.step a δ z) := by
  let c := if a = 2 then (0:ℝ) else 1.04+1.85*z
  have nc : 0 ≤ c := by unfold c; split <;> linarith only [v.pz]
  have sc : Bay.Slate.step a δ z = δ*c*z := by
    unfold c Bay.Slate.step Bay.Haven.reach
    split <;> ring
  have den : 0 < 1-δ*c := by
    have m : c ≤ 1.4 := by unfold c; split <;> linarith only [v.bound]
    linarith only [mul_le_mul p.ud m nc (by norm_num : (0:ℝ) ≤ 0.04167)]
  have uc : c ≤ 1.06+quad δ*value G X w a := by
    have s : 0 ≤ value G X w a := by linarith only [v.base,v.pz]
    unfold c
    split
    · linarith only [mul_nonneg (pw p).le s]
    next ne =>
      linarith only [mul_le_mul_of_nonneg_right (lw p) s,v.mz,v.pz,
        mul_le_mul_of_nonneg_right (v.triple ne) v.pz.le]
  have fail : δ*phi δ (value G X w a) (lengthCost X w l) < (∑ i ∈ X,w i)-(a:ℝ) :=
    lt_of_not_ge fun k => bad ⟨by linarith only [up],k⟩
  have m := wide_cash den (wide_bound p v.nt (h.energy_nn (by have := v.two; omega))
    (sub_nonneg.mpr v.bm) uc fail)
  refine Strong.make_wide h box mi v.pz.le (by linarith only [v.bound]) p.pd
    (div_nonneg nc den.le) v.ne ?_ (by linarith only [m]) ?_
  · rw [sc]
    exact le_of_eq (by field_simp)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  by_cases inc : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ U,w i)-(b:ℝ)
  · exact (bad (restore p safe v.bm (ih b ba) pb t d (gap.mono sub) (ir.mono sub) e len inc)).elim
  have dec := le_of_not_ge inc
  have s : Safe G U w l b := by
    unfold Safe at *
    constructor <;> linarith only [safe.1,safe.2,e,len,dec]
  have q := ih b ba t d (gap.mono sub) (ir.mono sub) pb s
  rcases le_total (∑ i ∈ U,w i) (b:ℝ) with l|l
  · linarith only [l,m,mul_nonneg (mul_nonneg p.pd.le (div_nonneg nc den.le)) (t.energy_nn pb)]
  have y := wide_smaller p len (len_nonneg t.pos.nn t.len) (t.energy_nn pb)
    e (sub_nonneg.mpr l) dec uc fail q.2
  have u := wide_cash den (A:=energy G X w a-energy G U w b)
    (M:=((∑ i ∈ X,w i)-(a:ℝ))-((∑ i ∈ U,w i)-(b:ℝ))) (by linarith only [y])
  linarith only [u]
open Multiply

def Certified (δ : ℝ) :=
  ∀ {H m T z Q : ℝ} {b : ℕ}, Board δ H m T z Q b →
    δ*phi δ Q T < m-(b:ℝ) → Bay.Slate.Corridor δ z T Q H m b

lemma positive [Fintype V] (cert : Certified δ) (p : Span δ)
    (ih : ∀ b, b < a+1 → Holds δ b) (pa : 0 < a)
    (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (safe : Safe G X w l (a+1))
    (gt : ((a+1:ℕ):ℝ) < ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2.08*δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (pz : 0 < z) :
    Target G X w l δ (a+1) := by
  let N := 200
  have : NeZero N := ⟨by decide⟩
  suffices Target (extend G N) (copies X N) (divide w N) (same l N) δ (a+1) by
    simpa only [Target,Multiply.total,energy_eq,length_eq] using this
  have g := system h p.sd.le N
  have b := Multiply.box box N
  have t := Multiply.gap gap N
  have s : Safe (extend G N) (copies X N) (divide w N) (same l N) (a+1) := by
    simpa only [Safe,energy_eq,length_eq,Multiply.total] using safe
  have l₁ : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ copies X N,divide w N i := by
    simpa only [Multiply.total] using gt.le
  have l₂ : (∑ i ∈ copies X N,divide w N i) ≤ ((a+1:ℕ):ℝ)+2.08*δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ i ∈ copies X N, 1+z ≤ load (extend G N) (copies X N) (divide w N) i := by
    intro i hi
    rw [fold_load, fold_divide]
    exact mi _ (member.mp hi)
  have v := state p g mi' (by omega) l₁ l₂ s pz
  by_contra bad
  have ir' := ir.splitCopies (n:=N) h.pos.nn
  have full := wide p ih g b t ir' s mi' v l₂ bad
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  have key : copies (row G X x) N = row (extend G N) (copies X N) y := (row_eq G X y).symm
  obtain ⟨D,d,r⟩ := Bay.Slate.obtain_new g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v (Bay.Slate.route v
      (cert v (lt_of_not_ge fun d => bad ⟨by linarith only [l₂],d⟩))) le_rfl rfl
    (Bay.Slate.last_route v) ir'
  rw [key] at r
  by_cases ea : a = 1
  · subst a
    exact bad (endgame g t sub mass p v l₂ r)
  have big : 3 ≤ ∑ i ∈ copies X N,divide w N i :=
    le_trans (by exact_mod_cast (show 3 ≤ a+1 by omega)) l₁
  exact bad (solved (ih a (by omega)) pa (go g b t ir' pa sub mass mi' v l₁ l₂ big (by omega) r))


theorem holds (p : Span δ) (cert : Certified δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro V _ G X w l h box gap ir pa ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact first h gap p ok
      have u : 0 < a := by omega
      apply reduce h pa p box ir ok
      intro v t b iw safe gt up
      have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact skip (ih a (by omega)) t b gap iw safe u p gt.le hx n mi small
      exact positive cert p ih u t b gap iw safe gt up hx n mi pz


end Glacier
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Tundra
open Arcs Glacier Wall
open Bay.Slate (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

def scale := 0x186a0

def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+0x5fa*T ≤ 0x3f4*L ∧
    scale*(X*(0x424*r*L+(545*r+0x14aa)*X)+T*((0x7d0*r+0x410)*L+0x646*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)+scale*380*T*X)

lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(0x424*r*L+(545*r+0x14aa)*X)+T*((0x7d0*r+0x410)*L+0x646*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)+scale*380*T*X) :
    Glacier.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.101 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Glacier.phi Glacier.quad tilt pitch
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]

lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.53*t ≤ 1.012 ∧ Glacier.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  have pr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith only [e] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  have pl : 0 < (L:ℝ) := by unfold L b scale; push_cast; positivity
  let m := (1+unit A)*δ
  have nm : 0 ≤ u+m := by unfold m unit; positivity
  have xt : (T:ℝ) = (L:ℝ)*t := by
    unfold T L b n scale
    rw [t0,z0,pe]
    unfold unit
    push_cast
    field_simp
  have em : (((scale+A)*scale*b:ℕ):ℝ)=(L:ℝ)*m := by
    unfold L b m scale unit
    rw [pe]
    push_cast
    field_simp
  have xu : (L:ℝ)*(u+m) ≤ X := by
    have g : scale*(b^2+scale^2)+c*n^2 ≤ X+(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2) :=
      by unfold X; omega
    have a : (L:ℝ)*(u+m) ≤ (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) :=
      mul_le_mul_of_nonneg_left (by linarith only [paid]) pl.le
    apply a.trans
    unfold scale at g
    rify at g
    have h : (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) +
        (0x186a0*((b:ℝ)*(0x186a0*Z+n)+(0x186a0*Z:ℝ)^2)+k*(0x186a0:ℝ)^2) =
        0x186a0*((b:ℝ)^2+0x186a0^2)+c*(n:ℝ)^2 := by
      unfold L b n scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 1000*X+0x5fa*T ≤ 0x3f4*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.53*t ≤ 1.012
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2

theorem launch (cert : Certified δ) [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      D.returned G (row G X x)+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := v.save_order
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [v.ordered_drop sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have b := holds p cert a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])



open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}

def gate (r Z : ℕ) : Gate := fun A E => price r Z A 0x61a80 E

lemma first (cert : Certified δ) [Fintype V] (M : Core N r X (a+1)) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (gate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.ud
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine launch cert h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) (Iris.root M pd rate) pa p rate en L size hx count rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 0x61a80=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus



open Gale.Soar (Covers Ready sufficient)

def Four : Prop := Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4074),(0,0xa028)]
def Five : Prop :=
  Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4a38),(0,0x86c4)] ∧
  Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4a38),(0,0x86c4)] ∧
  Swell.Heron.Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4a38),(0,0x86c4)]

lemma certify (r₄ : Four) (r₅ : Five) : Certified δ := by
  intro H m T z Q b v fail a la ua lz lb ub
  have bm : 4 ≤ m := (show (4:ℝ) ≤ b by exact_mod_cast lb).trans v.bm
  have q : 4*z ≤ Q := (mul_le_mul_of_nonneg_right bm v.pz.le).trans v.mz
  have q1 : 0.392 ≤ Q := by linarith only [q,lz]
  have q0 : 0 ≤ Q := by linarith only [q1]
  have p : 5.25*z+2.65*T ≤ Glacier.phi δ Q T := by
    have r : 1.3125 ≤ 1.06+quad δ*Q := by
      linarith only [q1,mul_le_mul_of_nonneg_right (SpanPrice.lw v.toSpan) q0]
    have t : 2.65 ≤ pitch δ+tilt δ*Q+T := by
      unfold pitch
      linarith only [q1,mul_le_mul_of_nonneg_right (SpanPrice.lt v.toSpan) q0,v.nt,v.ld]
    unfold Glacier.phi
    linarith only [q,mul_le_mul_of_nonneg_left r q0,mul_le_mul_of_nonneg_left t v.nt]
  have lower : (b:ℝ)+δ*(5.25*z+2.65*T) ≤ m := by
    linarith only [fail,mul_le_mul_of_nonneg_left p v.pd.le]
  have roof : Q ≤ δ*((b+T+0.09)*(b+T+0.09)-(b+0.09)) := by
    have h := mul_nonneg (sub_nonneg.mpr v.mb)
      (show 0 ≤ (b:ℝ)+0.09+m+2*T-1 by linarith only [bm,v.nt,v.mb])
    linarith only [v.pal,mul_nonneg v.pd.le h]
  by_cases spec : b = 5 ∧ 2.42 ≤ a ∧ a ≤ 3
  · obtain ⟨rfl,la5,ua5⟩ := spec
    refine Or.inr ⟨rfl,?_⟩
    have j := v.bm
    norm_num at j
    have q : 5*z ≤ Q := (mul_le_mul_of_nonneg_right j v.pz.le).trans v.mz
    have q1 : 0.49 ≤ Q := by linarith only [q,lz]
    have ut : T ≤ 0.345 := by linarith only [v.cap,lz,q]
    have rp : 7*z+2.79*T ≤ Glacier.phi δ Q T := by
      have t₀ : 0.70 ≤ quad δ := by unfold quad; linarith only [v.ld]
      have r : 1.4 ≤ 1.06+quad δ*Q := by
        linarith only [q1,mul_le_mul_of_nonneg_right t₀ q0]
      have t : 2.79 ≤ pitch δ+tilt δ*Q+T := by
        unfold pitch
        linarith only [q1,mul_le_mul_of_nonneg_right (SpanPrice.lt v.toSpan) q0,v.nt,v.ld]
      unfold Glacier.phi
      linarith only [q,mul_le_mul_of_nonneg_left r q0,mul_le_mul_of_nonneg_left t v.nt]
    have rd : Swell.Heron.Ready ⟨5,0x18b50⟩ δ a z T := by
      apply r₅.2.2 ![δ,a,z,T]
      intro i
      fin_cases i <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,v.bound,la5,ua5]
    have h5 : ((5:ℕ):ℝ)+δ*(7*z+2.79*T) ≤ m := by
      rw [add_comm]
      exact le_sub_iff_add_le.mp ((mul_le_mul_of_nonneg_left rp v.pd.le).trans fail.le)
    refine Swell.Heron.sufficient rd ?_ ?_ v.nh roof ?_ v.pd.le v.nt (by linarith only [bm]) v.mb
    · change H+z*(((5:ℕ):ℝ)+δ*(7*z+2.79*T)) ≤ Q
      linarith only [v.eq,mul_le_mul_of_nonneg_right h5 v.pz.le]
    · exact (mul_le_mul_of_nonneg_right v.bm v.pz.le).trans v.mz
    norm_num [Swell.Heron.top]
    linarith only [v.cap]
  left
  suffices g : Ready ⟨b,0x18b50⟩ δ a z T by
    refine sufficient g ?_ ?_ v.nh roof ?_ v.pd.le v.nt (by linarith only [bm]) v.mb
    · change H+z*(b+δ*(5.25*z+2.65*T)) ≤ Q
      linarith only [v.eq,mul_le_mul_of_nonneg_right lower v.pz.le]
    · exact (mul_le_mul_of_nonneg_right v.bm v.pz.le).trans v.mz
    norm_num [Gale.Soar.top]
    linarith only [v.cap]
  interval_cases b
  · have ut : T ≤ 0.41 := by linarith only [v.cap,lz,q]
    have uz : z ≤ 0.165 := by
      by_contra! h
      have uh : T ≤ 0.231 := by linarith only [v.cap,h,q]
      have w := v.mb
      norm_num at w
      linarith only [h,v.ud,v.slope,mul_le_mul_of_nonneg_left
        (show m-1+2.34*T ≤ 3.64 by linarith only [w,uh]) v.pd.le]
    apply r₄ ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,uz,la,ua]
  have j := v.bm
  norm_num at j
  have ut : T ≤ 0.345 := by linarith only [v.cap,lz,v.mz,mul_le_mul_of_nonneg_right j v.pz.le]
  rcases le_total a 2.42 with al|al
  · apply r₅.1 ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,v.bound,la,al]
  have au : 3 ≤ a := le_of_not_ge fun hi => spec ⟨rfl,al,hi⟩
  apply r₅.2.1 ![δ,a,z,T]
  intro j
  fin_cases j <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,v.bound,au,ua]

end Tundra
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Willow
open Quartz Local617 Gem
variable {i j : V} {N : SimpleGraph V} {Z H I m n h : ℕ} {pay : Gate}

def tax (N : SimpleGraph V) (X : Finset V) (r Z : ℕ) (i : V) :=
  deg N X i+1-(r+Z)

lemma cost (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    (∑ i ∈ X,tax N X r Z i) ≤ Bloom.limit r Z a := by
  have he : (∑ i ∈ X,tax N X r Z i) + X.card*(r+Z) = mass N X+X.card := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    trans ∑ i ∈ X,(deg N X i+1)
    · exact sum_congr rfl fun i hi => Nat.sub_add_cancel (mi i hi)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [M.n] at he
  apply le_min
  · have g := M.pay
    rw [M.n] at g
    apply Nat.le_sub_of_add_le
    linarith only [g,he]
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at g
  have h : r-1+1=r := by have := M.hr; omega
  have c : a-1+1=a := by have := M.lo; omega
  have k : 3*a-1+1=3*a := by have := M.lo; omega
  apply Nat.le_sub_of_add_le
  linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
    congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,congrArg (fun m => (r-1)*m) k,congrArg (· * (4*a)) h,
    congrArg (· * (3*a)) h,h]

lemma reflect (hi : i ∈ X) (hj : j ∈ X) : j ∈ block N X i ↔ i ∈ block N X j := by
  simp only [block,mem_insert,mem_filter,hi,hj,true_and]
  rw [eq_comm,SimpleGraph.adj_comm]

lemma double (w : V → ℕ) : (∑ i ∈ X,∑ j ∈ block N X i,w j) =
    ∑ i ∈ X,(deg N X i+1)*w i := by
  have a (i : V) (hi : i ∈ X) (f : V → ℕ) : (∑ j ∈ block N X i,f j) =
      ∑ j ∈ X,if j ∈ block N X i then f j else 0 := by
    rw [← sum_filter,show X.filter (· ∈ block N X i) = block N X i by
      ext j
      exact mem_filter.trans (and_iff_right_of_imp (fun h => block_subset N hi h))]
  rw [sum_congr rfl (fun i hi => a i hi w),sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← block_card,← smul_eq_mul,← sum_const,a i hi]
  exact sum_congr rfl fun j hj => by simp only [reflect (N:=N) hi hj]

lemma amount (I R t : ℕ) : (if t=0 then 0 else I)+(R+t)*min I t ≤ (R+I+1)*t := by
  split
  · subst t; simp
  rcases le_total t I with l|l
  · rw [min_eq_right l]
    have p : 1 ≤ t := by omega
    nlinarith [Nat.mul_le_mul_right (t-1) l,Nat.sub_add_cancel p,
      congrArg (· * t) (Nat.sub_add_cancel p),congrArg (· * I) (Nat.sub_add_cancel p)]
  rw [min_eq_left l]; nlinarith


def Room (r Z a I : ℕ) :=
  (r+Z+I+1)*Bloom.limit r Z a < (a*r+1)*I

def Local (N : SimpleGraph V) (X Y : Finset V) (r Z I : ℕ) :=
  I = 0 ∨ ∑ i ∈ Y,excess N X r Z i < I

lemma select (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (room : Room r Z a I) :
    ∃ x ∈ X,(block N X x).card=r+Z ∧ Local N X (block N X x) r Z I := by
  let e := tax N X r Z
  let w i := min I (e i)
  let u i := if e i = 0 then 0 else I
  have g : (∑ i ∈ X,(u i+∑ j ∈ block N X i,w j)) < ∑ _ ∈ X,I := by
    rw [sum_add_distrib,double,← sum_add_distrib,sum_const,smul_eq_mul,M.n]
    refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_left _ (cost M mi)).trans_lt room)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show deg N X i+1=r+Z+e i from (Nat.add_sub_of_le (mi i hi)).symm]
    exact amount _ _ _
  obtain ⟨i,hi,b⟩ := exists_lt_of_sum_lt g
  have v : e i = 0 := by
    by_contra n
    rw [show u i=I by simp [u,n]] at b
    omega
  refine ⟨i,hi,?_,Or.inr ?_⟩
  · rw [block_card]
    have := mi i hi
    dsimp [e,tax] at v
    omega
  have y : (∑ j ∈ block N X i,w j) < I := by omega
  have t : (∑ j ∈ block N X i,excess N X r Z j) = ↑(∑ j ∈ block N X i,w j) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have p := (single_le_sum (f:=w) (by intros; omega) hj).trans_lt y
    have f : e j < I := (min_lt_iff.mp p).resolve_left (lt_irrefl I)
    dsimp only [w]
    rw [min_eq_right f.le]
    unfold excess e tax
    rw [Nat.cast_sub (mi j (block_subset N hi hj))]
    push_cast
    rfl
  rw [t]
  exact_mod_cast y

def choice (r Z I : ℕ) := decide (I=0) || (List.range r).all fun a =>
  decide (a < Z+3 ∨ r ≤ Z*a ∨ (r+Z+I+1)*Bloom.limit r Z a < (a*r+1)*I)


open Jewel Arcs
lemma pair_budget (s : Y ⊆ X) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hi : i ∈ Y) (hj : j ∈ Y) (n : i ≠ j) :
    excess N X r Z i + excess N X r Z j ≤ ∑ p ∈ Y,excess N X r Z p := by
  have u := sum_le_sum_of_subset_of_nonneg (f:=excess N X r Z)
    (show ({i,j}:Finset V) ⊆ Y from insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    (fun t ht _ => excess_nn mi t (s ht))
  simpa [n] using u

def near (r Z k h I : ℕ) := if I=0 then 0 else r+1-(Z+k+h+I)
lemma guard (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (wc : Local N X Y r Z I)
    (i : V) (hi : i ∈ Y) (g : 1/2 ≤ D.pay i) :
    near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card := by
  have u : D.pay i ≠ 0 := by linarith
  obtain ⟨e,he,l⟩ := m.incident u
  obtain ⟨j,jy,p,v⟩ : ∃ j ∈ Y,D.pay j ≤ 1/2 ∧ ¬(fromGraph N).link i j := by
    rcases l with l|l
    · exact ⟨_,m.right _ he,m.down he,l ▸ m.gap _ he⟩
    exact ⟨_,m.left _ he,by linarith only [m.exact _ he,show 1/2 ≤ D.pay (D.snd e) by rwa [l]],
      fun v => m.gap _ he ((fromGraph N).sym (l.symm ▸ v))⟩
  have d := Quartz.pair (Z:=Z) M ((show low D Y ⊆ Y from filter_subset ..).trans s)
    (s hi) (s jy) (fun a => g.not_gt (mem_filter.mp a).2) v
    (fun t ht => (fromGraph N).sym (m.linked ht jy p))
  unfold near
  split
  · omega
  next w =>
    have c := wc.resolve_left w
    have t := partition_card D Y
    rw [ny,em,eh] at t
    rw [Nat.sub_le_iff_le_add]
    rify at t ⊢
    have b := pair_budget s mi hi jy (show i ≠ j from fun e => v (.inl e))
    linarith only [b,t,d,c]

lemma cap (m : Balanced D G Y) (i : V) : (core D).pay i ≤ 1/2 := by
  by_cases h : D.pay i = 1/2
  · exact (core_pay m h).le
  have n (e) (he : e ∈ (core D).E) := core_within m e he
  rw [Arcs.pay,both,Pi.add_apply,Pool.avoid (f:=(core D).fst) (i:=i) (core D).wt (fun e he g =>
    h (g ▸ (mem_filter.mp (n e he).1).2)), Pool.avoid (f:=(core D).snd) (i:=i) (core D).wt (fun e he g =>
    h (g ▸ (mem_filter.mp (n e he).2).2))]
  norm_num

lemma limit (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (ny : Y.card=r+Z)
    (em : (mid D Y).card=k) (eh : (high D Y).card=h) (wc : Local N X Y r Z I) :
    ¬(0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h))) := by
  rintro ⟨ip,w⟩
  have c := wc.resolve_left ip.ne'
  have t := Pine.middle m M s ny mi k h em eh
  have y := sum_le_sum (s:=Y) fun i hi =>
    mul_le_mul_of_nonneg_right (cap m i) (excess_nn mi i (s hi))
  rw [em] at t
  rw [← mul_sum] at y
  have x : (2:ℝ)*I ≤ (k:ℝ)*((r+1-(Z+k+h):ℕ):ℝ) := by exact_mod_cast w
  linarith only [x,t,c,y]


open Sprig Pool
section
variable {p c B L M U : ℝ}

lemma exactWin [Fintype W] (b : Batch G Y F C δ B)
    (all : F∪C=Y) (q : Scatter D F C c)
    (v : (D.scale δ).Valid G Y (fun _ => δ) δ)
    (nw : Nonneg Y w) (eq : D.total=p)
    (lo : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ)) :
    Prize G Y w δ p (p^2+2*((F.card:ℝ)-p)*(L-p)) := by
  have n := ready b.pd v
  have ub (i) (hi : i ∈ Y) := Sprig.cap b.pd v hi
  have a := q.rebate n b.cl b.sc b.dis
  have z := scaled_total n nw ub b.pd (le_refl (1:ℝ))
  dsimp only at z
  rw [scaled_one,one_pow] at z
  refine ⟨_,inferInstance,_,v,?_,le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) z⟩
  · rw [scale_total,eq]
  let u i := 1-D.pay i
  have nu : Nonneg Y u := fun i hi => sub_nonneg.mpr (ub _ hi)
  have t : gone G Y u =
      missing G F F u+missing G F C u+(missing G C F u+missing G C C u) := by
    rw [gone_rows,← all]
    simp only [missing,sum_union b.dis,sum_add_distrib]
  rw [flip G C F] at t
  have k (i) (hi : i ∈ F) : u i*(L-p) ≤ ∑ j ∈ C,u i*u j*(1-G.hit i j) := by
    simp only [mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nu i (b.sf hi))
    rw [← eq]
    exact sub_le_iff_le_add.mpr ((lo i hi).trans (owed G n (q.back_sum b.dis) i))
  have l : ((F.card:ℝ)-p)*(L-p) ≤ missing G F C u := by
    have y := sum_le_sum k
    rw [← sum_mul,show (∑ i ∈ F,u i)=(F.card:ℝ)-p by
      simp only [u,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,q.front_sum b.dis,eq]] at y
    exact y
  have m : 0 ≤ ∑ i ∈ Y,u i*w i := sum_nonneg fun i hi => mul_nonneg (nu _ hi) (nw _ hi)
  rw [eq] at a
  unfold windfall
  change _ ≤ 1*D.returned G Y+gone G Y u+2*(∑ i ∈ Y,u i*w i)
  linarith only [a,t,l,missing_nn (G:=G) (nu.mono b.sf) (nu.mono b.sf),
    missing_nn (G:=G) (nu.mono b.sc) (nu.mono b.sc),m]

lemma win [Fintype V] (b : Batch G Y F C δ B)
    (ud : δ ≤ 1) (all : F∪C=Y) (nw : Nonneg Y w)
    (nl : 0 ≤ L) (lu : L ≤ U)
    (lo : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ))
    (hi : ∀ i ∈ F,((Pool.holes G C i).card:ℝ) ≤ U)
    (sum : M ≤ ∑ i ∈ F,((Pool.holes G C i).card:ℝ))
    (pp : 0 < p) (goal : p ≤ chord B F.card L U M) :
    Prize G Y w δ p (p^2+2*((F.card:ℝ)-p)*(L-p)) := by
  let E := outer G F C 1 B
  have h : E.scale δ = outer G F C δ B := by simp only [E,outer,scale,mul_one_div]
  have ok : (E.scale δ).Valid G Y (fun _ => δ) δ := h.symm ▸ b.valid
  have q : Scatter E F C 1 := ⟨fun _ he => (edges_mem he).1,fun _ he => (edges_mem he).2.1,
    fun _ hj => Sprig.cap b.pd ok (b.sc hj)⟩
  have f := fee b nl lu lo hi sum
  rw [← h,scale_total] at f
  have l := goal.trans (le_of_mul_le_mul_left f b.pd)
  let s := p/E.total
  have t := pp.trans_le l
  have u : s ≤ 1 := (div_le_one t).mpr l
  apply exactWin b all (q.cut (ready b.pd ok) s u) _ nw _ lo
  · rw [exchange]
    exact ok.scale_of ud (div_pos pp t) u
  rw [scale_total]
  exact div_mul_cancel₀ _ t.ne'

end

open Wall
variable {B L A U : ℕ} {o : Gem.State}

def base (Z h l : ℕ) :=
  let p := 0x186a0*Z+0x13e5c
  (p*p+2*(0x186a0*h-p)*(0x186a0*l-p))/0x186a0

def rescue (r Z k h I n : ℕ) (pay : Gate) :=
  let M := need r Z k h
  let L := max (near r Z k h I) (M-(h-1)*n)
  decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n M (0x186a0*Z+0x13e5c) && pay 0x13e5c (base Z h L)

lemma compute (h₀ : Z+1 ≤ h) (l₀ : Z+1 ≤ L) :
    unit (base Z h L) ≤ unit (0x186a0*Z+0x13e5c)^2+
      2*((h:ℝ)-unit (0x186a0*Z+0x13e5c))*((L:ℝ)-unit (0x186a0*Z+0x13e5c)) := by
  let p := 0x186a0*Z+0x13e5c
  have b : base Z h L*0x186a0 ≤ p*p+2*(0x186a0*h-p)*(0x186a0*L-p) := Nat.div_mul_le_self _ _
  rify [show p ≤ 0x186a0*h by dsimp [p]; omega,show p ≤ 0x186a0*L by dsimp [p]; omega] at b
  unfold p at b
  unfold unit
  push_cast at b ⊢
  linarith only [b]

lemma floor {F : Finset V} {f : V → ℕ} {M : ℕ}
    (s : F.card=h) (c : M ≤ ∑ i ∈ F,f i)
    (u : ∀ i ∈ F,f i ≤ n) (hi : i ∈ F) :
    M-(h-1)*n ≤ f i := by
  have v : (∑ j ∈ F.erase i,f j) ≤ (h-1)*n := by
    rw [← s,← card_erase_of_mem hi,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hj => u _ (mem_erase.mp hj).2
  have e := sum_erase_add _ f hi
  omega

lemma rescue_ok [Fintype V] (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ loadAt D (fromGraph N) Y i)
    (nw : Nonneg Y w) (stop : Stop (fromGraph N) Y w δ Z pay)
    (nz : 0 < Z) (fu : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ n)
    (ok : rescue r Z k h I n pay) : False := by
  let L := max (near r Z k h I) (need r Z k h-(h-1)*n)
  change (decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n (need r Z k h) (0x186a0*Z+0x13e5c) && pay 0x13e5c (base Z h L)) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨rfl,h₀,l₀⟩,c⟩,go⟩ := ok
  obtain ⟨hp,hb,LN,_,good⟩ := cover_ok c
  have lr := field.t
  have size := field.size
  have v : 1 ≤ r := by omega
  have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
  have sub : (low D Y).card ≤ r-1 := by omega
  have all : high D Y ∪ low D Y=Y := by
    simpa only [card_eq_zero.mp field.mid,empty_union,union_empty,union_comm] using (partition D Y).symm
  have b : Batch (fromGraph N) Y (high D Y) (low D Y) δ (r-1:ℕ) := by
    refine ⟨field.m.full,filter_subset ..,filter_subset ..,
      disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,
      pd,dr,?_,?_,Nat.cast_le.mpr sub⟩
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    rw [field.high]; exact Nat.cast_le.mpr hb
  have fl (i) (hi : i ∈ high D Y) : L ≤ loadAt D (fromGraph N) Y i :=
    max_le (lower i hi) (floor field.high field.cost fu hi)
  apply stop 0x13e5c _ go
  apply Prize.weaken _ (compute h₀ l₀)
  rw [← field.high]
  refine win b ud all nw (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl _ hi))
    (fun i hi => Nat.cast_le.mpr (fu _ hi)) (M:=(need r Z 0 h:ℝ)) ?_ (by unfold unit; positivity) ?_
  · have t := Nat.cast_le (α:=ℝ) |>.mpr field.cost
    rw [Nat.cast_sum] at t
    exact t
  rw [field.high]
  simpa using good

def done (r Z H k h A B I : ℕ) (pay : Gate) (o : State) : Bool :=
  let M := need r Z k h
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (0x186a0*Z+A) o ||
    (decide (B ≠ 0) && Gem.cover (r-1) k h o.L (if o.j=0 then o.c else n) M (0x186a0*Z+B)) ||
    rescue r Z k h I (if o.j=0 then o.c else n) pay

def walk (r Z H k h A B I : ℕ) (pay : Gate) : ℕ → State → Bool
  | 0,o => done r Z H k h A B I pay o
  | d+1,o => done r Z H k h A B I pay o ||
    children o (0x186a0*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B I pay d)

lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (Pine.raised r Z k h B))
    (lt : 0x186a0*D.total < (↑(0x186a0*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B I pay d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (0x186a0*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (need r Z k h) (0x186a0*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (0x186a0*Z+B) := by unfold unit; positivity
    have cc := field.cost
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (0x186a0*Z+B)*(unit (0x186a0*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (Pine.raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply Pine.wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
      (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl i hi))
      (fun i hi => Nat.cast_le.mpr (fu i hi)) (M:=↑(need r Z k h)) _ _
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    · rw [field.high]; exact Nat.cast_le.mpr hb
    · have b := Nat.cast_le (α:=ℝ) |>.mpr cc
      rw [Nat.cast_sum] at b
      exact b
    · rw [field.mid,field.high]
      exact good
  have complete (o : State) (s : Ledger D (fromGraph N) Y o)
      (endp : done r Z H k h A B I pay o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with (((small|⟨v,f⟩)|reg)|⟨ne,c⟩)|aid
    · exact small.not_ge (s.budget field.m field.isolated field.size field.cost).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size field.cost reg)
    · exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
    exact rescue_ok pd ud rate field lower nw stop nz (s.upper field.m field.isolated field.size) aid
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  have top : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ r+Z-(k+h+1) := by
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  rcases run with (run|⟨ne,ok⟩)|aid
  case inr => exact rescue_ok pd ud rate field lower nw stop nz top aid
  case inl.inr => exact finalCase ne ok lower top
  induction d generalizing o with
  | zero => exact complete o s run
  | succ d ih =>
    rw [walk,Bool.or_eq_true] at run
    rcases run with r|r
    · exact complete o s r
    obtain ⟨a,sa,ta⟩ := children_ok s field.m field.isolated field.size lt r
    exact ih sa ta

def plan (r Z H U d k h I : ℕ) (pay : Gate) (p : ℕ × ℕ × ℕ × ℕ) :=
  let B := p.2.2.2
  let A := p.2.2.1
  let u := p.1
  let v := p.2.1
  pay u (strictBonus r Z k h U u) && pay v (strictBonus r Z k h u v) &&
    pay A (strictBonus r Z k h v A) && (decide (B=0) || pay B (Pine.raised r Z k h B)) &&
    (walk r Z H k h A B I pay d (origin h k) ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (0x186a0*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay)

def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 0x30d40) && pay A (Pine.gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h)))) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))

def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data

lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Local N X Y r Z I)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (0x186a0*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (Pine.reservoir m M s ny mi pd ud nz uu.1 l)
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+8 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 0x30d40 := by exact_mod_cast uu.2
    have y : (k:ℝ)+2*h < (4:ℝ)*Z+8 := by
      dsimp only [k,h]
      linarith only [lim,v,n]
    exact_mod_cast y
  have a := all k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := a.resolve_left m.mid_size
  rw [List.all_eq_true] at b
  have c := b h (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at c
  have a₀ : ¬(h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) :=
    fun x => x.2.not_ge (Pine.isolated_cost m M s ny nz za x.1)
  have q₀ := limit m M s mi ny rfl rfl wc
  have g := c.resolve_left (not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩)
  have bound (L t : ℕ) (q : pay t (strictBonus r Z k h L t))
      (b : D.total ≤ unit (0x186a0*Z+L)) :
      D.total < unit (0x186a0*Z+t) := by
    by_contra! l
    exact stop t _ q (m.prize M s ny mi pd ud (by unfold unit; positivity) l _
      (Or.inr ⟨_,b,strict (by omega)⟩))
  let p := (data.getD k []).getD h (0,0,0,0)
  let A := p.2.2.1
  let B := p.2.2.2
  change plan r Z H U d k h I pay p = true at g
  simp only [plan,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨gu,gv⟩,ga⟩,gb⟩,gw⟩ := g
  have l := bound _ A ga (bound _ _ gv (bound _ _ gu lim.le).le).le
  have l' : 0x186a0*D.total < (↑(0x186a0*Z+A:ℕ):ℝ) := by unfold unit at l; linarith only [l]
  have field : Arena D N Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gb
  exact complete pd ud rate field (Pine.middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl mi wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
theorem cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z := by
  intro wc
  let Y := block N X x
  have sub : Y ⊆ X := block_subset N hx
  obtain ⟨D,m⟩ := obtain_balanced (fromGraph N) Y
  have v : x ∈ Y := mem_insert_self ..
  have e : D.pay x=0 := m.center v (fun j hj =>
    (mem_filter.mp (show j ∈ Packet617.row (fromGraph N) X x by
      rw [fromGraph_row _ hx]; exact hj)).2)
  have l := P.core.cl (low D Y) ((filter_subset _ _).trans sub)
    (fun i hi j hj ne => (m.full i hi j hj).resolve_left ne)
  have u := partition_card D Y
  change Y.card=r+Z at ny
  rw [ny] at u
  have nr := P.core.hr
  by_cases large : Z+2 ≤ (mid D Y).card+(high D Y).card
  · exact (trial m P.core sub ny P.mi P.pd P.ud P.rate ⟨x,v,e⟩
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  exact ⟨low D Y,(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩


lemma clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact cluster P za ok hi j l

end Willow

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Reed
lemma test34z1 : Willow.Trial 34 1 3 0 (Tundra.gate 34 1) := by
  refine ⟨0x278d0,0x12688,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x119b4,0xec52,0xe65c,0),(0xebc0,0xb9e8,0xb38a,0),(0xc274,0x8cf1,0x8649,0)],
    [],
    [(0,0,0,0),(0x1111a,0x110d8,0x110d8,0),(0x111f6,0xeac2,0xe5bf,0),(0xeab8,0xba47,0xb440,0),(0xc251,0x8e66,0x881b,0)],
    [(0x103a2,0x10340,0x1033f,0),(0x104e9,0x1007a,0xffe8,0),(0x10032,0xd26f,0xccbe,0),(0xd5fc,0xa47e,0x9e80,0),(0xb031,0x7ba3,0x756e,0)],
    [(0xf7fe,0xf779,0xf779,0),(0xf9ad,0xe807,0xe5d4,0xfbf0),(0xea87,0xbb8e,0xb5de,0),(0xc2fe,0x90bb,0x8acb,0)],
    [(0xed4a,0xeca4,0xeca3,0),(0xef61,0xd19c,0xce01,0xf220),(0xd6a5,0xa6c1,0xa11b,0xf43d),(0xb1af,0x7ee3,0x7909,0)],
    [(0xe382,0xe2ba,0xe2ba,0),(0xe600,0xbd22,0xb850,0xe935),(0xc47b,0x93ed,0x8e57,0xebba)],
    [(0xdaa0,0xd13e,0xd022,0),(0xd821,0xa9e5,0xa495,0),(0xb3f9,0x82fb,0x7d7b,0)],
    [(0xd2a2,0xbdd6,0xbb72,0),(0xc6c7,0x97fb,0x92bd,0)],
    [(0xcb81,0xac3e,0xa8bd,0),(0xb710,0x87eb,0x82c3,0)],
    [(0xc53b,0x9c63,0x97ee,0)],
    [(0xbaf5,0x8db2,0x88e0,0)]],?_⟩
  decide +kernel

lemma test34z2 : Willow.Trial 34 2 4 0 (Tundra.gate 34 2) := by
  refine ⟨0x278d0,0x11f80,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11575,0xebef,0xe6fa,0),(0xec60,0xbf41,0xba00,0),(0xc7bb,0x97a6,0x922d,0),(0xa741,0x74bd,0x6f1e,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10c31,0x10be5,0x10be5,0),(0x10d0e,0xe923,0xe4fa,0),(0xea1f,0xbe45,0xb950,0),(0xc669,0x97c5,0x929e,0),(0xa6d0,0x75e3,0x7098,0)],
    [(0,0,0,0),(0xff58,0xfee4,0xfee4,0x1024d),(0x1009f,0xfc09,0xfb81,0),(0xfc8d,0xd2ec,0xce3c,0),(0xd729,0xaa8d,0xa5a4,0),(0xb5fb,0x86ec,0x81da,0),(0x98c3,0x67b6,0x6287,0)],
    [(0,0,0,0),(0xf451,0xf3b5,0xf3b5,0xf82c),(0xf602,0xe59b,0xe3c3,0xf9e1),(0xe8b7,0xbe35,0xb98b,0),(0xc5ea,0x98c8,0x93f0,0),(0xa72b,0x77e4,0x72eb,0)],
    [(0,0,0,0),(0xea3b,0xe976,0xe976,0xeef4),(0xec54,0xd125,0xce2c,0xf113),(0xd6a2,0xab7c,0xa6e0,0xf333),(0xb652,0x88df,0x841d,0),(0x99ed,0x6a99,0x65bd,0)],
    [(0,0,0,0),(0xe110,0xe023,0xe022,0xe6a1),(0xe390,0xbe91,0xbaa1,0xe929),(0xc63c,0x9aab,0x9621,0xebb2),(0xa853,0x7abd,0x7614,0)],
    [(0,0,0,0),(0xd8cc,0xcff1,0xcf01,0xdf2e),(0xd6ee,0xad4d,0xa8fd,0xe21f),(0xb777,0x8bac,0x8738,0),(0x9be1,0x6e50,0x69c4,0)],
    [(0,0,0,0),(0xd169,0xbe6d,0xbc77,0xd899),(0xc75f,0x9d6b,0x992d,0xdbf2),(0xaa47,0x7e6c,0x7a12,0)],
    [(0,0,0,0),(0xcae5,0xaead,0xabd6,0xd2e0),(0xb96b,0x8f52,0x8b2a,0xd6a0),(0x9e9e,0x72db,0x6e9d,0)],
    [(0,0,0,0),(0xc53b,0xa0a0,0x9d09,0xce00),(0xad06,0x82f1,0x7ee3,0)],
    [(0,0,0,0),(0xbc2d,0x93cf,0x8ff2,0),(0xa227,0x7838,0x7445,0)],
    [(0xb795,0xa38a,0xa1a1,0),(0xb093,0x884a,0x8486,0)],
    [(0xb408,0x980f,0x9575,0),(0xa67a,0x7e67,0x7abe,0)],
    [(0xb14b,0x8e23,0x8af3,0)],
    [(0xab9a,0x8568,0x8206,0)]],?_⟩
  decide +kernel

lemma test34z3 : Willow.Trial 34 3 7 0 (Tundra.gate 34 3) := by
  refine ⟨0x278d0,0x11d8c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x114c9,0xef91,0xeb92,0),(0xf08c,0xc87c,0xc445,0),(0xd08e,0xa624,0xa1c5,0),(0xb48f,0x883a,0x83bd,0),(0x9c5a,0x6e76,0x69e4,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10ace,0x10a7b,0x10a7b,0),(0x10bac,0xeb81,0xe82b,0),(0xed05,0xc61d,0xc229,0),(0xcdfd,0xa4e6,0xa0cd,0),(0xb2e7,0x8808,0x83d4,0),(0x9b90,0x6f3e,0x6af7,0)],
    [(0,0,0,0),(0,0,0,0),(0xfe8a,0xfe0c,0xfe0c,0),(0xffd3,0xfb92,0xfb22,0),(0xfc66,0xd753,0xd395,0),(0xdbcc,0xb465,0xb07f,0),(0xbf39,0x95eb,0x91e7,0),(0xa678,0x7b9d,0x7783,0),(0x9158,0x653d,0x6115,0)],
    [(0,0,0,0),(0xf266,0xf1bb,0xf1bb,0xf7ee),(0xf419,0xf36f,0xf36f,0xf9a5),(0xf5cd,0xe718,0xe59f,0xfb5e),(0xea5b,0xc4b0,0xc0fd,0),(0xcc43,0xa490,0xa0bc,0),(0xb211,0x88b5,0x84c9,0),(0x9b92,0x70de,0x6ce0,0)],
    [(0,0,0,0),(0xe87d,0xe7a6,0xe7a5,0xef4a),(0xea99,0xe9c3,0xe9c2,0xf16d),(0xecb6,0xd489,0xd22d,0xf390),(0xda08,0xb3fb,0xb057,0),(0xbe5c,0x9689,0x92ca,0),(0xa676,0x7d32,0x7960,0),(0x9228,0x67bc,0x63dc,0)],
    [(0,0,0,0),(0xdf80,0xde7c,0xde7c,0xe78b),(0xe204,0xe101,0xe100,0xea18),(0xe489,0xc3ce,0xc0b4,0xeca6),(0xcb5e,0xa51d,0xa18c,0),(0xb20a,0x8a3e,0x8697,0),(0x9c5f,0x7354,0x6f9d,0)],
    [(0,0,0,0),(0xd76b,0xd63a,0xd639,0xe0ae),(0xda55,0xd26e,0xd1af,0xe3a4),(0xd91b,0xb476,0xb114,0xe69c),(0xbe50,0x9805,0x948a,0),(0xa741,0x7f9f,0x7c12,0),(0x93c2,0x6b0d,0x6773,0)],
    [(0,0,0,0),(0xd039,0xcedb,0xced9,0xdaaf),(0xd389,0xc2c3,0xc139,0xde0e),(0xcb4d,0xa68b,0xa33c,0xe170),(0xb2d2,0x8ca0,0x893d,0),(0x9df8,0x769e,0x732d,0)],
    [(0,0,0,0),(0xc9e7,0xc85a,0xc858,0xd58c),(0xcd9b,0xb4d0,0xb29a,0xd954),(0xbf15,0x9a5c,0x9723,0xdd1f),(0xa8d9,0x82e2,0x7f98,0),(0x9625,0x6f2f,0x6bda,0)],
    [(0,0,0,0),(0xc46f,0xc2b5,0xc2a6,0xd142),(0xc888,0xa888,0xa5c0,0xd573),(0xb469,0x8fdb,0x8cb9,0),(0xa05c,0x7abb,0x778c,0)],
    [(0,0,0,0),(0xbfd0,0xb5d8,0xb4fb,0xcdd1),(0xc0aa,0x9d8d,0x9a94,0xd26b),(0xab3d,0x86f9,0x83f0,0),(0x9952,0x7422,0x710f,0)],
    [(0,0,0,0),(0xbc07,0xaa84,0xa90c,0xcb37),(0xb6cd,0x93eb,0x9109,0),(0xa38b,0x7faa,0x7cbc,0)],
    [(0,0,0,0),(0xb910,0xa0c6,0x9ec9,0xc972),(0xae6e,0x8be3,0x8919,0),(0x9d4a,0x79e5,0x7711,0)],
    [(0,0,0,0),(0xb6ec,0x9892,0x9626,0),(0xa786,0x856b,0x82ba,0)],
    [(0xaf8f,0xa4ad,0xa3d1,0),(0xb26d,0x91a1,0x8f13,0),(0xa20c,0x8078,0x7de1,0)],
    [(0xaea5,0x9d5d,0x9c09,0),(0xac4d,0x8bfc,0x8987,0)],
    [(0xae88,0x978a,0x95d0,0),(0xa79b,0x87da,0x857e,0)],
    [(0xaf37,0x932d,0x911f,0)],
    [(0xadf8,0x900e,0x8dea,0)]],?_⟩
  decide +kernel

lemma test34z4 : Willow.Trial 34 4 15 0 (Tundra.gate 34 4) := by
  refine ⟨0x278d0,0x11f1c,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x117c2,0xf733,0xf418,0),(0xf85e,0xd59d,0xd25b,0),(0xdd0d,0xb87e,0xb51f,0),(0xc59b,0x9f94,0x9c1f,0),(0xb1d7,0x8aa4,0x871f,0),(0xa19b,0x797a,0x75ea,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10d04,0x10cad,0x10cad,0),(0x10de4,0xf1d4,0xef42,0x111ab),(0xf383,0xd1d3,0xceca,0),(0xd92f,0xb5d7,0xb2b4,0),(0xc2ac,0x9dfc,0x9ac5,0),(0xafcc,0x8a09,0x86c5,0),(0xa06b,0x79d2,0x7683,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1014e,0x100c9,0x100c9,0),(0x1029a,0xff08,0xfeb5,0),(0xffd2,0xdf9f,0xdcc1,0),(0xe402,0xc20d,0xbf13,0),(0xcc15,0xa8b2,0xa5a3,0),(0xb7dc,0x9352,0x9033,0),(0xa72e,0x81bc,0x7e91,0),(0x99eb,0x73c6,0x7094,0)],
    [(0,0,0,0),(0,0,0,0),(0xf5b6,0xf503,0xf502,0xfd02),(0xf76d,0xf6ba,0xf6ba,0xfebf),(0xf925,0xec76,0xeb57,0),(0xef8b,0xcf01,0xcc30,0),(0xd62d,0xb41e,0xb135,0),(0xc094,0x9d49,0x9a4f,0),(0xae94,0x8a4e,0x8748,0),(0xa00a,0x7b02,0x77f3,0)],
    [(0,0,0,0),(0xea3c,0xe959,0xe958,0xf335),(0xec5c,0xeb7a,0xeb79,0xf55d),(0xee7d,0xed9b,0xed9b,0xf786),(0xf09e,0xdbc1,0xd9f8,0),(0xe0f6,0xc041,0xbd80,0),(0xc9f6,0xa7f1,0xa51d,0),(0xb69e,0x938c,0x90aa,0),(0xa6ca,0x82e5,0x7ff9,0),(0x9a5a,0x75d4,0x72e1,0)],
    [(0,0,0,0),(0xe166,0xe054,0xe053,0xec09),(0xe3ef,0xe2dd,0xe2dc,0xee9c),(0xe678,0xe567,0xe566,0xf131),(0xe903,0xccd8,0xca80,0xf3c6),(0xd405,0xb34d,0xb09e,0),(0xbf50,0x9d78,0x9ab9,0),(0xae2c,0x8b6f,0x88a6,0),(0xa077,0x7d0a,0x7a39,0)],
    [(0,0,0,0),(0xd97a,0xd837,0xd836,0xe5c0),(0xdc6a,0xdb28,0xdb27,0xe8bd),(0xdf5a,0xd8ac,0xd820,0xebbd),(0xdec5,0xbf60,0xbcd6,0xeebe),(0xc8ac,0xa813,0xa578,0),(0xb633,0x94a4,0x91fd,0),(0xa735,0x84e6,0x8236,0),(0x9b94,0x78b6,0x75ff,0)],
    [(0,0,0,0),(0xd273,0xd0ff,0xd0fe,0xe055),(0xd5c8,0xd456,0xd454,0xe3bd),(0xd920,0xcad1,0xc9ac,0xe728),(0xd2b5,0xb362,0xb0ea,0),(0xbee0,0x9e85,0x9c00,0),(0xae94,0x8d69,0x8ada,0),(0xa1b1,0x7fe7,0x7d51,0)],
    [(0,0,0,0),(0xcc4b,0xcaa7,0xcaa5,0xdbc8),(0xd006,0xce64,0xce62,0xdf9b),(0xd3c4,0xbea7,0xbd02,0xe370),(0xc837,0xa915,0xa6b2,0),(0xb698,0x9696,0x9427,0),(0xa86d,0x87bd,0x8547,0),(0x9d9b,0x7c6a,0x79ee,0)],
    [(0,0,0,0),(0xc701,0xc52c,0xc52a,0xd816),(0xcb21,0xc94e,0xc94c,0xdc53),(0xcf44,0xb41f,0xb211,0xe094),(0xbf42,0xa06e,0x9e20,0),(0xafcb,0x903a,0x8de3,0),(0xa3b7,0x8397,0x813a,0)],
    [(0,0,0,0),(0xc290,0xc08b,0xc088,0xd53e),(0xc715,0xbeaf,0xbe0f,0xd9e6),(0xc896,0xaaf5,0xa8c7,0),(0xb7cd,0x9960,0x9728,0),(0xaa73,0x8b68,0x892a,0),(0xa06d,0x80f0,0x7ead,0)],
    [(0,0,0,0),(0xbef6,0xbcc1,0xbcbd,0xd33f),(0xc3e0,0xb51c,0xb40a,0xd852),(0xc075,0xa330,0xa117,0),(0xb1d0,0x93e0,0x91bf,0),(0xa689,0x8819,0x85f3,0)],
    [(0,0,0,0),(0xbc31,0xb9cc,0xb9c7,0xd218),(0xc180,0xad1a,0xaba9,0),(0xb9d1,0x9d00,0x9afc,0),(0xad45,0x8fe7,0x8ddd,0),(0xa40a,0x8647,0x8439,0)],
    [(0,0,0,0),(0xba3e,0xb719,0xb6e1,0xd1c9),(0xbff2,0xa69e,0xa4e1,0),(0xb4a3,0x985a,0x966d,0),(0xaa28,0x8d6d,0x8b7b,0)],
    [(0,0,0,0),(0xb91d,0xb000,0xaf62,0),(0xbca5,0xa175,0x9fa3,0),(0xb0e6,0x9537,0x9360,0),(0xa875,0x8c6e,0x8a93,0)],
    [(0,0,0,0),(0xb8cc,0xaa68,0xa976,0),(0xb845,0x9da7,0x9beb,0),(0xae95,0x9392,0x91d2,0)],
    [(0,0,0,0),(0xb94a,0xa64c,0xa515,0),(0xb555,0x9b59,0x99b3,0),(0xadae,0x9365,0x91bc,0)],
    [(0xb352,0xaf24,0xaee1,0),(0xba98,0xa3a4,0xa237,0),(0xb3d0,0x9a87,0x98f7,0)],
    [(0xb506,0xabe5,0xab57,0),(0xba93,0xa24d,0xa0d4,0),(0xb3b5,0x9b2d,0x99b2,0)],
    [(0xb789,0xaa1a,0xa94d,0),(0xb9db,0xa24e,0xa0ea,0)],
    [(0xbadb,0xa9bd,0xa8c0,0),(0xba8e,0xa3c6,0xa277,0)],
    [(0xbefe,0xaacd,0xa9ac,0)],
    [(0xc23a,0xad32,0xac0c,0)]],?_⟩
  decide +kernel

lemma test33z1 : Willow.Trial 33 1 3 0 (Tundra.gate 33 1) := by
  refine ⟨0x278d0,0x12818,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11b32,0xec9d,0xe64d,0),(0xebfc,0xb8ae,0xb1ed,0),(0xc1ba,0x8a90,0x837f,0)],
    [],
    [(0,0,0,0),(0x1123c,0x111f6,0x111f6,0),(0x11327,0xeaef,0xe5a3,0),(0xeae2,0xb912,0xb2b1,0),(0xc195,0x8c1e,0x8574,0)],
    [(0x10453,0x103e9,0x103e9,0),(0x105af,0x10134,0x1009c,0),(0x100e3,0xd1e8,0xcbe5,0),(0xd5ab,0xa2c3,0x9c6b,0),(0xaf23,0x7908,0x7275,0)],
    [(0xf85b,0xf7ce,0xf7cd,0),(0xfa27,0xe80a,0xe5b8,0xfc91),(0xeaae,0xba6f,0xb46d,0),(0xc24d,0x8e9b,0x8855,0)],
    [(0xed64,0xecb3,0xecb3,0),(0xef9f,0xd10c,0xcd3d,0xf28d),(0xd65f,0xa52d,0x9f36,0xf4ce),(0xb0b9,0x7c7f,0x7651,0)],
    [(0xe369,0xe294,0xe294,0),(0xe611,0xbc1f,0xb70b,0xe97d),(0xc3e3,0x9205,0x8c21,0xec2d)],
    [(0xda63,0xd0b1,0xcf84,0),(0xd7f3,0xa887,0xa2ef,0),(0xb329,0x80de,0x7b13,0)],
    [(0xd24e,0xbcea,0xba63,0),(0xc656,0x9659,0x90d5,0)],
    [(0xcb25,0xab10,0xa760,0),(0xb674,0x8623,0x80b8,0)],
    [(0xc4e5,0x9b0f,0x9661,0)],
    [(0xba9a,0x8c4d,0x8740,0)]],?_⟩
  decide +kernel

lemma test33z2 : Willow.Trial 33 2 4 0 (Tundra.gate 33 2) := by
  refine ⟨0x278d0,0x12174,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11705,0xec8b,0xe754,0),(0xecfc,0xbeb9,0xb930,0),(0xc7aa,0x964f,0x908a,0),(0xa6c4,0x72e3,0x6cf5,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10d58,0x10d07,0x10d07,0),(0x10e44,0xe98c,0xe52e,0),(0xea94,0xbdaa,0xb874,0),(0xc641,0x9670,0x9104,0),(0xa64b,0x741d,0x6e8b,0)],
    [(0,0,0,0),(0x10016,0xff9a,0xff9a,0x1033f),(0x10173,0xfcd3,0xfc46,0),(0xfd58,0xd2c3,0xcdd8,0),(0xd73d,0xa98e,0xa465,0),(0xb59a,0x8561,0x800d,0),(0x982b,0x65e3,0x6071,0)],
    [(0,0,0,0),(0xf4c5,0xf41f,0xf41f,0xf8e4),(0xf694,0xe5cf,0xe3df,0xfab6),(0xe914,0xbd97,0xb8b4,0),(0xc5b9,0x9784,0x926f,0),(0xa6ac,0x7640,0x7109,0)],
    [(0,0,0,0),(0xea76,0xe9a4,0xe9a3,0xef81),(0xecb3,0xd0e4,0xcdc7,0xf1c4),(0xd6ad,0xaa8c,0xa5b7,0),(0xb5f7,0x8775,0x8279,0),(0x9968,0x68f8,0x63e0,0)],
    [(0,0,0,0),(0xe120,0xe024,0xe023,0xe711),(0xe3cc,0xbdfc,0xb9dd,0xe9c5),(0xc611,0x9987,0x94c7,0),(0xa7e8,0x794a,0x746a,0)],
    [(0,0,0,0),(0xd8c1,0xcfa7,0xceaa,0xdf91),(0xd6ff,0xac7c,0xa7fa,0xe2b4),(0xb730,0x8a72,0x85cb,0),(0x9b7d,0x6cf0,0x682f,0)],
    [(0,0,0,0),(0xd152,0xbde2,0xbbd4,0xd8fd),(0xc747,0x9c76,0x980a,0xdc90),(0xa9fd,0x7d39,0x78ae,0)],
    [(0,0,0,0),(0xcacf,0xadfd,0xab06,0xd353),(0xb945,0x8e57,0x8a03,0xd755),(0x9e69,0x71c8,0x6d5c,0)],
    [(0,0,0,0),(0xc535,0x9fe6,0x9c29,0xce90),(0xaceb,0x820b,0x7dd3,0)],
    [(0,0,0,0),(0xbc36,0x9321,0x8f1e,0),(0xa22d,0x7781,0x7367,0)],
    [(0xb786,0xa30f,0xa112,0),(0xb0b3,0x87bf,0x83d8,0)],
    [(0xb42a,0x97b3,0x9501,0),(0xa6ca,0x7e19,0x7a4f,0)],
    [(0xb1ac,0x8dff,0x8ab4,0)],
    [(0xac40,0x8591,0x8214,0)]],?_⟩
  decide +kernel

lemma test33z3 : Willow.Trial 33 3 7 0 (Tundra.gate 33 3) := by
  refine ⟨0x278d0,0x11f80,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x116ab,0xf0c9,0xec9d,0),(0xf1c9,0xc8ef,0xc488,0),(0xd168,0xa620,0xa18e,0),(0xb546,0x8804,0x8353,0),(0x9d27,0x6e4f,0x6988,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10c39,0x10be1,0x10be1,0),(0x10d26,0xec6f,0xe8f6,0),(0xee03,0xc664,0xc245,0),(0xceab,0xa4cb,0xa085,0),(0xb381,0x87cd,0x836c,0),(0x9c4e,0x6f23,0x6aae,0)],
    [(0,0,0,0),(0,0,0,0),(0xff94,0xff0e,0xff0d,0),(0x100f4,0xfcb3,0xfc40,0),(0xfd88,0xd7d1,0xd3ed,0),(0xdc85,0xb467,0xb059,0),(0xbfc9,0x95b7,0x9189,0),(0xa719,0x7b72,0x772e,0),(0x9240,0x6558,0x6104,0)],
    [(0,0,0,0),(0xf311,0xf25c,0xf25b,0xf8fb),(0xf4e2,0xf42d,0xf42d,0xfad1),(0xf6b4,0xe7c3,0xe63b,0),(0xeb2b,0xc4db,0xc104,0),(0xccd3,0xa46d,0xa072,0),(0xb29c,0x8885,0x8471,0),(0x9c50,0x70de,0x6cb8,0)],
    [(0,0,0,0),(0xe8f0,0xe80b,0xe80b,0xf035),(0xeb31,0xea4c,0xea4c,0xf27d),(0xed73,0xd4dd,0xd26b,0xf4c6),(0xdaa2,0xb3f4,0xb02e,0),(0xbedd,0x965e,0x927b,0),(0xa716,0x7d22,0x792b,0),(0x931d,0x6800,0x63fb,0)],
    [(0,0,0,0),(0xdfcc,0xdeb6,0xdeb5,0xe864),(0xe27b,0xe166,0xe165,0xeb1d),(0xe52b,0xc3ec,0xc0b5,0xedd8),(0xcbde,0xa502,0xa151,0),(0xb295,0x8a28,0x865f,0),(0x9d2c,0x737e,0x6fa5,0)],
    [(0,0,0,0),(0xd79e,0xd658,0xd657,0xe182),(0xdaba,0xd2ab,0xd1e5,0xe4ac),(0xd9a5,0xb476,0xb0f7,0xe7d8),(0xbed0,0x97f3,0x945a,0),(0xa7ef,0x7fb8,0x7c0c,0),(0x94d2,0x6b8a,0x67d1,0)],
    [(0,0,0,0),(0xd062,0xceeb,0xceea,0xdb8e),(0xd3ea,0xc2db,0xc143,0xdf28),(0xcbcc,0xa688,0xa31e,0xe2c5),(0xb36a,0x8cb3,0x8934,0),(0x9edf,0x7700,0x7372,0)],
    [(0,0,0,0),(0xca13,0xc86c,0xc86a,0xd683),(0xce07,0xb4e0,0xb298,0xda8e),(0xbfa2,0x9a72,0x9720,0),(0xa9a1,0x8332,0x7fcf,0),(0x975e,0x6ff2,0x6c84,0)],
    [(0,0,0,0),(0xc4ae,0xc2d7,0xc2ca,0xd262),(0xc90d,0xa8aa,0xa5ce,0xd6dc),(0xb51c,0x9024,0x8cec,0),(0xa16c,0x7b63,0x781d,0)],
    [(0,0,0,0),(0xc02f,0xb607,0xb524,0xcf26),(0xc152,0x9dd9,0x9acc,0xd412),(0xac2e,0x878f,0x8472,0),(0x9ac1,0x753a,0x7212,0)],
    [(0,0,0,0),(0xbc94,0xaad6,0xa953,0xccd0),(0xb7a9,0x9479,0x9186,0),(0xa4d1,0x80a6,0x7da6,0)],
    [(0,0,0,0),(0xb9d9,0xa153,0x9f4a,0),(0xaf96,0x8ccd,0x89f4,0),(0x9efd,0x7b5f,0x787c,0)],
    [(0,0,0,0),(0xb7fe,0x9973,0x96fb,0),(0xa910,0x86c8,0x840b,0)],
    [(0xb091,0xa58b,0xa4aa,0),(0xb3d8,0x92ec,0x9054,0),(0xa411,0x8261,0x7fc0,0)],
    [(0xb004,0x9e9e,0x9d43,0),(0xae29,0x8dc9,0x8b4c,0)],
    [(0xb052,0x9944,0x9785,0),(0xaa00,0x8a42,0x87e0,0)],
    [(0xb17a,0x9578,0x9366,0)],
    [(0xb0cb,0x9301,0x90db,0)]],?_⟩
  decide +kernel

lemma test33z4 : Willow.Trial 33 4 16 0 (Tundra.gate 33 4) := by
  refine ⟨0x278d0,0x121d8,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a3b,0xf953,0xf61f,0),(0xfa82,0xd756,0xd3f9,0),(0xdf1e,0xba19,0xb69e,0),(0xc7d4,0xa153,0x9dc1,0),(0xb473,0x8cc5,0x8922,0),(0xa4d0,0x7c39,0x788a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10ef6,0x10e99,0x10e99,0),(0x10fe5,0xf392,0xf0ed,0x113f1),(0xf54f,0xd344,0xd025,0),(0xdafa,0xb73f,0xb404,0),(0xc4b0,0x9f9a,0x9c4c,0),(0xb243,0x8c1b,0x88be,0),(0xa38a,0x7c91,0x792a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x102e6,0x10259,0x10258,0),(0x10449,0x100c9,0x10076,0),(0x1018d,0xe10c,0xde1b,0),(0xe5a5,0xc35a,0xc04b,0),(0xcddd,0xaa1f,0xa6fa,0),(0xba01,0x951d,0x91e8,0),(0xa9e8,0x8420,0x80e0,0),(0x9d6f,0x76fc,0x73b4,0)],
    [(0,0,0,0),(0,0,0,0),(0xf6f6,0xf637,0xf637,0xfec7),(0xf8cc,0xf80d,0xf80d,0),(0xfaa2,0xedde,0xecba,0),(0xf111,0xd03d,0xcd5a,0),(0xd7c2,0xb564,0xb268,0),(0xc272,0x9ed8,0x9bcb,0),(0xb0f3,0x8c61,0x8948,0),(0xa321,0x7dd3,0x7ab0,0)],
    [(0,0,0,0),(0xeb27,0xea35,0xea35,0xf4c2),(0xed6c,0xec7b,0xec7b,0xf710),(0xefb3,0xeec2,0xeec2,0xf95f),(0xf1fa,0xdcf2,0xdb1e,0),(0xe262,0xc16b,0xbe99,0),(0xcb97,0xa94e,0xa669,0),(0xb8ad,0x9558,0x9265,0),(0xa97c,0x855a,0x825d,0),(0x9de4,0x792a,0x7626,0)],
    [(0,0,0,0),(0xe22b,0xe106,0xe105,0xed8c),(0xe4df,0xe3bc,0xe3bb,0xf04d),(0xe795,0xe672,0xe671,0xf30f),(0xea4d,0xcdef,0xcb8a,0),(0xd573,0xb482,0xb1c5,0),(0xc117,0x9f07,0x9c3a,0),(0xb083,0x8d93,0x8abb,0),(0xa394,0x7ffb,0x7d1b,0)],
    [(0,0,0,0),(0xda28,0xd8cf,0xd8ce,0xe748),(0xdd4a,0xdbf3,0xdbf1,0xea7b),(0xe06e,0xd9b4,0xd924,0xedb0),(0xe00a,0xc078,0xbde2,0),(0xca36,0xa970,0xa6c9,0),(0xb839,0x9680,0x93cc,0),(0xa9ed,0x877b,0x84be,0),(0x9f34,0x7c3b,0x7979,0)],
    [(0,0,0,0),(0xd318,0xd18c,0xd18a,0xe1f2),(0xd6a7,0xd51c,0xd51b,0xe597),(0xda39,0xcbd1,0xcaa7,0xe93e),(0xd40b,0xb496,0xb214,0),(0xc09f,0xa024,0x9d95,0),(0xb0f1,0x8fac,0x8d13,0),(0xa4e2,0x8306,0x8066,0)],
    [(0,0,0,0),(0xccf7,0xcb37,0xcb35,0xdd88),(0xd0f2,0xcf35,0xcf32,0xe19f),(0xd4f1,0xbfbb,0xbe10,0xe5b9),(0xc9b8,0xaa81,0xa816,0),(0xb8a4,0x9891,0x961b,0),(0xab39,0x8a81,0x8802,0),(0xa15d,0x802d,0x7daa,0)],
    [(0,0,0,0),(0xc7c1,0xc5ce,0xc5cb,0xda09),(0xcc29,0xca38,0xca35,0xde92),(0xd094,0xb561,0xb34e,0xe31f),(0xc107,0xa22c,0x9fd8,0),(0xb23c,0x92ac,0x904f,0),(0xa70b,0x86f4,0x8491,0)],
    [(0,0,0,0),(0xc373,0xc14c,0xc149,0xd772),(0xc847,0xbfd1,0xbf2f,0xdc6d),(0xca1d,0xac7f,0xaa4d,0),(0xb9ed,0x9b89,0x994d,0),(0xad62,0x8e69,0x8c26,0),(0xa460,0x8500,0x82b8,0)],
    [(0,0,0,0),(0xc00b,0xbdb0,0xbdac,0xd5c3),(0xc54a,0xb67d,0xb569,0xdb32),(0xc24e,0xa51c,0xa301,0),(0xb464,0x968f,0x946c,0),(0xaa0e,0x8bc2,0x899a,0)],
    [(0,0,0,0),(0xbd84,0xbaf7,0xbaf2,0xd4fb),(0xc330,0xaed2,0xad60,0),(0xbc14,0x9f66,0x9d62,0),(0xb065,0x9333,0x9129,0),(0xa83d,0x8ab1,0x88a3,0)],
    [(0,0,0,0),(0xbbdf,0xb8a9,0xb870,0xd51b),(0xc1f7,0xa8c6,0xa70a,0),(0xb768,0x9b54,0x9968,0),(0xadec,0x9170,0x8f80,0)],
    [(0,0,0,0),(0xbb18,0xb1f7,0xb158,0),(0xbf19,0xa426,0xa258,0),(0xb445,0x98de,0x970a,0),(0xacf5,0x9141,0x8f6a,0)],
    [(0,0,0,0),(0xbb30,0xacde,0xabed,0),(0xbb49,0xa0fa,0x9f43,0),(0xb2a6,0x97fe,0x9642,0)],
    [(0,0,0,0),(0xbc26,0xa959,0xa826,0),(0xb901,0x9f68,0x9dc8,0),(0xb28a,0x98b0,0x970d,0)],
    [(0xb632,0xb1f8,0xb1b4,0),(0xbdf9,0xa761,0xa5fa,0),(0xb83d,0x9f6a,0x9de1,0)],
    [(0xb872,0xaf5f,0xaed2,0),(0xbe9b,0xa6d2,0xa562,0),(0xb8fc,0xa0fd,0x9f8c,0)],
    [(0xbb8f,0xae51,0xad89,0),(0xbeb3,0xa7b6,0xa65c,0)],
    [(0xbf8b,0xaecb,0xadd5,0),(0xc04f,0xaa2b,0xa8e7,0)],
    [(0xc465,0xb0ca,0xafb3,0)],
    [(0xc884,0xb439,0xb320,0)]],?_⟩
  decide +kernel

lemma test32z1 : Willow.Trial 32 1 3 0 (Tundra.gate 32 1) := by
  refine ⟨0x278d0,0x12a70,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ccc,0xecf4,0xe642,0),(0xec41,0xb768,0xb03b,0),(0xc0ff,0x8815,0x8091,0)],
    [],
    [(0,0,0,0),(0x11372,0x11328,0x11327,0),(0x1146d,0xeb26,0xe58a,0),(0xeb15,0xb7d1,0xb10e,0),(0xc0d8,0x89bf,0x82ac,0)],
    [(0x1050f,0x1049e,0x1049e,0),(0x10683,0x101fd,0x1015f,0),(0x101a3,0xd15f,0xcb02,0),(0xd55c,0xa0f7,0x9a3e,0),(0xae12,0x7654,0x6f5c,0)],
    [(0xf8bf,0xf829,0xf828,0),(0xfaab,0xe812,0xe59d,0xfd41),(0xeadd,0xb947,0xb2eb,0),(0xc19d,0x8c69,0x85c5,0)],
    [(0xed83,0xecc6,0xecc6,0),(0xefe5,0xd07a,0xcc73,0xf307),(0xd61d,0xa38c,0x9d3e,0xf570),(0xafc4,0x7a0a,0x7381,0)],
    [(0xe352,0xe270,0xe26f,0),(0xe629,0xbb17,0xb5b9,0xe9d2),(0xc34e,0x9010,0x89d7,0xecb1)],
    [(0xda28,0xd023,0xcee3,0),(0xd7cd,0xa721,0xa13b,0),(0xb25f,0x7eb6,0x789a,0)],
    [(0xd1fe,0xbbfb,0xb94f,0),(0xc5eb,0x94b1,0x8ee1,0)],
    [(0xcad1,0xa9e0,0xa5fd,0),(0xb5e2,0x8458,0x7ea5,0)],
    [(0xc49b,0x99bd,0x94d2,0)],
    [(0xba50,0x8aef,0x85a3,0)]],?_⟩
  decide +kernel

end Reed
end
end Packet617
end Bounty
