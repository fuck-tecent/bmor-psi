import Mathlib
import Conjectures.Erdos.P617.Part017
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! The range from 56 through 69. -/

namespace Bounty

/- IX. The estimates for r from 56 to 69 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Bay
open Strong Sample Infer Boost

variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}

def den (a t k f : ℝ) := a*f+t*k*(1-f)
def hit (t k f : ℝ) := t*k*(1-f)
def base (p o : ℝ) := (1-p)*(0.75001+0.24999*o)
def off (p o : ℝ) := (1-p)*(0.5+0.5*o)
def al (p o a t k f : ℝ) :=
  off p o*den a t k f+p*hit t k f
def total (p o a t k f : ℝ) :=
  base p o*den a t k f+p*hit t k f
def share (p a k : ℝ) := p*a*k

structure Mix (p t o a k f : ℝ) : Prop where
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  la : 1 ≤ a
  pk : 0 < k
  uk : k ≤ 1
  nf : 0 ≤ f
  uf : f ≤ 1

namespace Mix
variable (m : Mix p t o a k f)
include m
lemma pa : 0 < a := zero_lt_one.trans_le m.la
lemma up : p ≤ 1 := m.pt.trans m.ut
lemma pk' : 0 < t*k := mul_pos m.nt m.pk
lemma tk : t*k ≤ a := ((mul_le_of_le_one_left m.pk.le m.ut).trans m.uk).trans m.la
lemma nh : 0 ≤ hit t k f := mul_nonneg m.pk'.le (sub_nonneg.mpr m.uf)
lemma size : t*k ≤ den a t k f := by
  unfold den
  linarith only [mul_le_mul_of_nonneg_right m.tk m.nf]
lemma positive : 0 < den a t k f := m.pk'.trans_le m.size

lemma affordable : share p a k ≤ a*den a t k f := by
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right m.pt m.pk.le).trans m.size) m.pa.le
  unfold share
  linarith only [h]

lemma outer (j : Point δ z γ ν 0 c k e P B F J u h f r)
    (uc : c ≤ 1) (vv : 1-δ+F ≤ 1) :
    den a t k f * (r-a*P/(t*k)) ≤ hit t k f*(1-(γ*u+ν*h))+a*B := by
  have l := j.test (t*k/a) 1 (div_pos m.pk' m.pa)
    ((div_le_one m.pa).mpr m.tk) uc vv
  simp only [denom,zero_mul,add_zero,div_one] at l
  rw [div_div_eq_mul_div,mul_comm P a] at l
  have h := mul_le_mul_of_nonneg_left l m.pa.le
  have k1 : a*(t*k/a)=t*k := mul_div_cancel₀ _ m.pa.ne'
  unfold den hit
  rw [mul_add a _ B,← mul_assoc,← mul_assoc,mul_add a f,
    ← mul_assoc a (t*k/a),k1] at h
  exact h

lemma cash (j : Point δ z γ ν 0 c k e P B F J u h f r) (np : 0 ≤ P)
    (nν : 0 ≤ ν) (nb : 0 ≤ B) (uc : c ≤ 1) (vv : 1-δ+F ≤ 1) :
    k*den a t k f*(r+(γ*u-min 1 (γ*u))) ≤
      a*P*den a t k f + share p a k*B +
      k*(total p o a t k f-al p o a t k f*(min 1 (γ*u)+ν*h)) := by
  have cap := j.cap
  have lg := j.large
  simp only [zero_mul,add_zero] at cap lg
  have f₁ := mul_le_mul_of_nonneg_left (m.outer j uc vv) (mul_nonneg m.np m.pk.le)
  have f₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m.pt m.pk.le) (mul_nonneg
    (mul_nonneg m.positive.le m.pa.le) np)
  have p : p*k*(den a t k f*(a*P/(t*k))) ≤ a*P*den a t k f := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ m.pk']
    linarith only [f₂]
  have c₁ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) m.no)
  have c₂ := mul_le_mul_of_nonneg_left lg
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  unfold total al share base off
  rcases le_total (γ*u) 1 with l|l
  · rw [min_eq_right l]
    linarith only [f₁,p,c₁,c₂]
  rw [min_eq_left l]
  have c₃ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg m.pk.le m.positive.le) m.np)
  have iv : 0 ≤ den a t k f-hit t k f := by
    unfold den hit
    linarith only [mul_nonneg m.pa.le m.nf]
  have c₄ := mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.np) iv) (mul_nonneg nν j.extra)
  have c₅ := mul_nonneg (mul_nonneg (mul_nonneg m.np m.pa.le) m.pk.le) nb
  have c₆ := mul_nonneg (mul_nonneg m.pa.le np) m.positive.le
  have c₇ := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
    (sub_nonneg.mpr l)
  have c₈ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  linarith only [c₁,c₃,c₄,c₅,c₆,c₇,c₈,mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
      (mul_nonneg nν j.extra),
    mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo)]

end Mix



/-- A constant floor and a contribution from the union of neighbourhoods
can share a single quadratic estimate. -/
def extraPay (d v R : ℝ) := 2*d*v+v^2*R
def pick (d v g : ℝ) := d+v*max 0 g

lemma pick_fits {R v g : ℝ} (ng : 0 ≤ R) (ug : g ≤ R) :
    (pick d v g)^2 ≤ extraPay d v R * max 0 g + d^2 := by
  have m := le_max_left (0:ℝ) g
  have h := max_le ng ug
  unfold pick extraPay
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg v) m)]

variable {s b m M Y v i L R H₀ : ℝ}
def overall (s b : ℝ) := s+b/2
def charge (s b x y : ℝ) := 2*s*x+b*y
def amount (M s b w z : ℝ) := M+overall s b*w^2*z
def quote (δ z k e T γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*γ*T - M*H₀

def test (δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f)

def mark (δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  (a+m)*γ-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)

def slope (δ z T γ s b m Y x y : ℝ) :=
  (m+Y)*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)

def primary (δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote δ z k e T γ R H₀ L s b m M Y w v j+test δ z k e s b w v x y i f+
      mark δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)

def secondary (δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope δ z T γ s b m Y x y+al p o a t k f*γ

def third (z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k

def fourth (z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + ν*a-i)-share p a k * ν

/-- The hypotheses for the weighted row calculation. -/
structure Stage (δ z k e T γ ν R H₀ c E J P F H n : ℝ) : Prop where
  pd : 0 < δ
  ud : δ < 1
  nz : 0 ≤ z
  pk : 0 < k
  uk : k ≤ 1
  ne : 0 ≤ e
  pg : 0 < γ
  nv : 0 ≤ ν
  nc : 0 ≤ c
  uc : c ≤ 1
  edge : c+k=1+z
  nE : 0 ≤ E
  et : E ≤ T
  nJ : 0 ≤ J
  np : 0 ≤ P
  price : 0.24999*k+P+(γ*E+ν*J) ≤ z
  var : 1-δ+F ≤ 1
  bound : H+n*z ≤ R
  small : H ≤ H₀

structure Pass (δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
  nj : 0 ≤ j
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  nx : 0 ≤ x
  ux : x ≤ 1
  ny : 0 ≤ y
  uy : y ≤ 1
  ni : 0 ≤ i
  first : 0 ≤ primary δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth z k ν s b M Y w j p t i f

structure Table (δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f

lemma between {a b c : ℝ} (n : 0 ≤ E) (u : E ≤ T)
    (l : 0 ≤ a*(b+c*0) - (x+y*0)) (h : 0 ≤ a*(b+c*T) - (x+y*T)) :
    0 ≤ a*(b+c*E) - (x+y*E) := by
  rcases le_total 0 (a*c-y) with i|i
  · linarith only [l,mul_nonneg n i]
  linarith only [h,mul_le_mul_of_nonpos_left u i]

lemma balance {W a A B C D K N O : ℝ}
    (pw : 0 < W) (nh : 0 ≤ h) (nu : 0 ≤ u) (nJ : 0 ≤ J)
    (nk : 0 ≤ k) (mix : k*W*(r+(γ*u-min 1 (γ*u))) ≤
      a*P*W+K*(γ*E+ν*J)+k*(A-B*(min 1 (γ*u)+ν*h)))
    (clip : B ≤ W)
    (one : 0 ≤ W*C-(k*A+K*γ*E))
    (two : 0 ≤ W*D+B*γ)
    (three : 0 ≤ W*O+B*ν*k)
    (four : 0 ≤ W*N-K*ν) :
    k*r ≤ a*P+C+k*D*u+O*h+N*J := by
  apply le_of_mul_le_mul_left _ pw
  have aa := mul_nonneg (mul_nonneg nk (sub_nonneg.mpr clip)) (sub_nonneg.mpr (min_le_right 1 (γ*u)))
  linarith only [mix,aa,one,mul_nonneg (mul_nonneg nk nu) two,mul_nonneg three nh,mul_nonneg four nJ]

lemma Mix.clip (d : Mix p t o a k f) : al p o a t k f ≤ den a t k f := by
  have h : hit t k f ≤ den a t k f := by
    unfold hit den
    linarith only [mul_nonneg d.pa.le d.nf]
  have p' := mul_nonneg (mul_nonneg (sub_nonneg.mpr d.up) (sub_nonneg.mpr d.uo)) d.positive.le
  unfold al off
  linarith only [p',mul_le_mul_of_nonneg_left h d.np]

def award (δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote δ z k e T γ R H₀ L s b m M Y w v 0 + test δ z k e s b w v x y 0 f +
      mark δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope δ z T γ s b m Y x y*u +
    k*(amount M s b w z + ν*Y-charge s b x y*v)*h +
    (amount M s b w z + ν*(1+2*Y))*J

lemma net {δ z k e T γ ν R H₀ L s b m M Y w v j x y i f E P J h u r : ℝ}
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote δ z k e T γ R H₀ L s b m M Y w v j + test δ z k e s b w v x y i f +
        mark δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope δ z T γ s b m Y x y*u+
      (k*(amount M s b w z + ν*Y-charge s b x y*v)-i*f)*h+
      (amount M s b w z + ν*(1+2*Y+j)-i)*J) :
    k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]

lemma Stage.proceed (d : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (r₀ : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f) :
    k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  have g : Mix p t o (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,r₀.zero,r₀.full.trans d.uc⟩
  have v := g.cash r₀ d.np d.nv
    (add_nonneg (mul_nonneg d.pg.le d.nE) (mul_nonneg d.nv d.nJ)) d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  apply net common p₀.ni p₀.nj d.price
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four


def menu (z k e γ s b m M Y w v : ℝ) : Rates :=
  { S := s, B := b/2, L := m*γ, H := amount M s b w z, Y := Y,
    Q := extraPay (w*z) v (1-k+e), O := extraPay (w*z) v (1-k+e) }

lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e γ s b m M Y w v
    k*(r-tariff ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have e₁ : 1-k+e-f-h = c-z+e-f-h := by linarith only [g.edge]
  have r₁ : w*z+v*(1-k+e-f-h) ≤ q := by
    rw [e₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) nv)
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ charge s b x y by unfold charge; positivity))
  have w₁ := mul_le_mul_of_nonneg_left g.bound
    (mul_nonneg (mul_nonneg (show 0 ≤ overall s b by unfold overall; positivity) (sq_nonneg w)) g.nz)
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,slope,amount,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,boxFee,amount,overall,zero_mul,add_zero,sub_zero]
  unfold overall at w₁
  unfold charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]

theorem Stage.deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tab : Table δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices ((w*z)^2) ((w*z)^2) n (menu z k e γ s b m M Y w v)
       δ z γ ν 0 c k e T E P (γ*E+ν*J) J F H L := by
  have n : 0 ≤ 1-k+e := by linarith only [g.uk,g.ne]
  have w₀ := mul_nonneg tab.nw g.nz
  have q : 0 ≤ extraPay (w*z) v (1-k+e) := by
    unfold extraPay
    have := tab.nv
    positivity
  have a : 0 ≤ amount M s b w z := by
    have := tab.nM
    have := tab.ns
    have := tab.nb
    have := g.nz
    unfold amount overall
    positivity
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm g.pg.le,a,tab.nY,le_rfl⟩,
    sq_nonneg _,sq_nonneg _,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,d⟩ := tab.get f r₀.zero (r₀.full.trans g.uc)
  have p₁ := pick_fits (d:=w*z) (v:=v) n
    (show c-z+e-f-h ≤ 1-k+e by linarith only [g.edge,r₀.zero,r₀.extra])
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (g.proceed r₀ tab.nY d)⟩

end Bay

end
end Packet617

namespace Bits

/-- Read the ith item of a finite table, with an explicit fallback value. -/
def lookupD {α : Type} (fallback : α) : List α → ℕ → α
  | [], _ => fallback
  | x::_, 0 => x
  | _::xs, i+1 => lookupD fallback xs i

/-- A seven-field choice uses twenty bits per field, lowest field first. -/
def field20 (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (20*i)) 0xfffff

/-- A compact subdivision tree. A leaf has four zero low bits, with its
payload above them. A fork has the one-based coordinate (four bits),
the cut (24 bits), the width of the left payload (16 bits), then both
payloads with the left first. Fuel bounds the height. Every input gives
a tree. The proof uses only the test on that tree and its coverage lemma. -/
def readTree {n : ℕ} [NeZero n] : ℕ → ℕ → Tree n
  | 0, x => .leaf (Nat.shiftRight x 4)
  | h+1, x =>
    let i := Nat.land x 15
    bif Nat.beq i 0 then .leaf (Nat.shiftRight x 4) else
      let m := Nat.land (Nat.shiftRight x 4) 0xffffff
      let k := Nat.land (Nat.shiftRight x 28) 0xffff
      let t := Nat.shiftRight x 44
      .fork (Fin.ofNat n (i-1)) m
        (readTree h (Nat.land t (Nat.sub (Nat.shiftLeft 1 k) 1)))
        (readTree h (Nat.shiftRight t k))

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

namespace Bay.Reef
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)

def cash0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 16 (B 2).1 (B 2).2
  let a16 := Pack.aff b 64 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 64 1 1)
  let a24 := a23.times (Pack.aff b 16 1 1)
  let a25 := a24.plus a21
  let a26 := a15.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 64 1 1)
  let a28 := a17.minus a27
  let a29 := Pack.aff b 256 (B 0).1 (B 0).2
  let a30 := a6.times (Pack.aff b 256 1 1)
  let a31 := a30.minus a29
  let a32 := Pack.const gS
  let a33 := a32.times a3
  let a34 := a6.times (Pack.aff b 16 1 1)
  let a35 := a34.plus a15
  let a36 := a35.times (Pack.const 100000)
  let a37 := a36.times (Pack.aff b 64 1 1)
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := Pack.const gB
  let a41 := a40.times a3
  let a42 := a41.times (Pack.const 10000000000)
  let a43 := a42.times (Pack.aff b 64 1 1)
  let a44 := a43.times (Pack.aff b 16 1 1)
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (Pack.const 100000000000000000000)
  let a48 := a47.times (Pack.aff b 256 1 1)
  let a49 := a48.times (Pack.aff b 64 1 1)
  let a50 := a49.times (Pack.aff b 16 1 1)
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := Pack.const 24999
  let a55 := a54.times a17
  let a56 := a15.times (Pack.const 10000000000)
  let a57 := a56.times (Pack.aff b 64 1 1)
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (Pack.const 10000000000)
  let a61 := a60.times (Pack.aff b 256 1 1)
  let a62 := a61.times (Pack.aff b 64 1 1)
  let a63 := a62.times (Pack.aff b 16 1 1)
  let a64 := a52.minus a63
  let a65 := Pack.const 1
  let a66 := a41.times a65
  let a67 := a33.times (Pack.const 2)
  let a68 := a67.plus a66
  let a69 := Pack.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := Pack.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (Pack.const 10000000000)
  let a78 := a77.times (Pack.aff b 64 1 1)
  let a79 := a78.times (Pack.aff b 16 1 1)
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (Pack.const 100000)
  let a83 := a82.times (Pack.aff b 64 1 1)
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := Pack.const 261
  let a89 := Pack.const 13
  let a90 := Pack.aff b 4 (B 3).1 (B 3).2
  let a91 := a89.times a90
  let a92 := a88.times (Pack.const 3200)
  let a93 := a92.times (Pack.aff b 4 1 1)
  let a94 := a93.minus a91
  let a95 := a87.times a94
  let a96 := a85.times (Pack.aff b 4 1 1)
  let a97 := a95.times (Pack.const 1250000000)
  let a98 := a97.times (Pack.aff b 64 1 1)
  let a99 := a98.times (Pack.aff b 64 1 1)
  let a100 := a99.times (Pack.aff b 16 1 1)
  let a101 := a96.plus a100
  let a102 := a68.times a101
  let a103 := a64.times (Pack.const 200000)
  let a104 := a103.times (Pack.aff b 4 1 1)
  let a105 := a102.times (Pack.aff b 256 1 1)
  let a106 := a104.minus a105
  let a107 := Pack.const gM
  let a108 := a107.times a3
  let a109 := Pack.const 89
  let a110 := Pack.const 12
  let a111 := a110.times a15
  let a112 := a109.times (Pack.const 2000)
  let a113 := a112.times (Pack.aff b 16 1 1)
  let a114 := a113.plus a111
  let a115 := Pack.const 81
  let a116 := a115.times a90
  let a117 := a114.times (Pack.const 100)
  let a118 := a117.times (Pack.aff b 4 1 1)
  let a119 := a116.times (Pack.aff b 16 1 1)
  let a120 := a118.plus a119
  let a121 := a29.times a120
  let a122 := a108.times a121
  let a123 := a122.times a90
  let a124 := a106.times (Pack.aff b 4 1 1)
  let a125 := a123.times (Pack.const 20000000000000)
  let a126 := a125.times (Pack.aff b 64 1 1)
  let a127 := a126.times (Pack.aff b 64 1 1)
  let a128 := a127.times (Pack.aff b 16 1 1)
  let a129 := a124.minus a128
  let a130 := Pack.const gH
  let a131 := a130.times a3
  let a132 := Pack.const 186
  let a133 := Pack.const 639
  let a134 := a133.times a90
  let a135 := a132.times (Pack.const 400000)
  let a136 := a135.times (Pack.aff b 4 1 1)
  let a137 := a136.minus a134
  let a138 := Pack.const 27
  let a139 := a138.times a90
  let a140 := a139.times a90
  let a141 := a137.times (Pack.const 10000)
  let a142 := a141.times (Pack.aff b 4 1 1)
  let a143 := a142.minus a140
  let a144 := Pack.const 13
  let a145 := a144.times a90
  let a146 := a145.times a90
  let a147 := a146.times a90
  let a148 := a143.times (Pack.const 20000)
  let a149 := a148.times (Pack.aff b 4 1 1)
  let a150 := a149.minus a147
  let a151 := a15.times a150
  let a152 := a94.times (Pack.const 250000000000000)
  let a153 := a152.times (Pack.aff b 16 1 1)
  let a154 := a153.times (Pack.aff b 4 1 1)
  let a155 := a154.times (Pack.aff b 4 1 1)
  let a156 := a155.minus a151
  let a157 := a131.times a156
  let a158 := a129.times (Pack.aff b 4 1 1)
  let a159 := a157.times (Pack.const 10000000000)
  let a160 := a159.times (Pack.aff b 256 1 1)
  let a161 := a160.times (Pack.aff b 64 1 1)
  let a162 := a161.times (Pack.aff b 64 1 1)
  let a163 := a162.times (Pack.aff b 16 1 1)
  let a164 := a158.minus a163
  let a165 := Pack.const rX
  let a166 := a165.times a3
  let a167 := a33.times a166
  let a168 := a31.times a38
  let a169 := a168.times (Pack.aff b 1 1 1)
  let a170 := a11.times (Pack.const 10000000000)
  let a171 := a170.times (Pack.aff b 256 1 1)
  let a172 := a171.times (Pack.aff b 64 1 1)
  let a173 := a172.times (Pack.aff b 16 1 1)
  let a174 := a169.minus a173
  let a175 := a1.times a174
  let a176 := a29.times a17
  let a177 := a31.times (Pack.const 10000000000)
  let a178 := a177.times (Pack.aff b 64 1 1)
  let a179 := a178.times (Pack.aff b 16 1 1)
  let a180 := a179.plus a176
  let a181 := a180.times a166
  let a182 := a175.times (Pack.const 100000)
  let a183 := a181.times (Pack.aff b 1 1 1)
  let a184 := a182.minus a183
  let a185 := a167.times a184
  let a186 := Pack.const rY
  let a187 := a186.times a3
  let a188 := a41.times a187
  let a189 := a17.times a65
  let a190 := a31.times (Pack.const 200000)
  let a191 := a190.times (Pack.aff b 64 1 1)
  let a192 := a191.times (Pack.aff b 16 1 1)
  let a193 := a189.times (Pack.aff b 256 1 1)
  let a194 := a192.minus a193
  let a195 := a194.times (Pack.aff b 1 1 1)
  let a196 := a11.times (Pack.const 200000)
  let a197 := a196.times (Pack.aff b 256 1 1)
  let a198 := a197.times (Pack.aff b 64 1 1)
  let a199 := a198.times (Pack.aff b 16 1 1)
  let a200 := a195.minus a199
  let a201 := a188.times a200
  let a202 := a201.times (Pack.const 5000000000)
  let a203 := a185.plus a202
  let a204 := a1.times a33
  let a205 := a204.times a166
  let a206 := a205.plus a188
  let a207 := a80.times (Pack.aff b 1 1 1)
  let a208 := a11.times (Pack.const 100000)
  let a209 := a208.times (Pack.aff b 64 1 1)
  let a210 := a209.times (Pack.aff b 16 1 1)
  let a211 := a207.minus a210
  let a212 := a74.times a211
  let a213 := a71.times (Pack.const 100000)
  let a214 := a213.times (Pack.aff b 64 1 1)
  let a215 := a214.times (Pack.aff b 1 1 1)
  let a216 := a215.plus a212
  let a217 := a206.times a216
  let a218 := a217.times (Pack.const 100000)
  let a219 := a218.times (Pack.aff b 256 1 1)
  let a220 := a203.plus a219
  let a221 := a17.times a220
  let a222 := Pack.const rI
  let a223 := a222.times a3
  let a224 := a223.times a11
  let a225 := a80.minus a27
  let a226 := a225.times (Pack.aff b 1 1 1)
  let a227 := a226.minus a210
  let a228 := a224.times a227
  let a229 := a221.times (Pack.aff b 1 1 1)
  let a230 := a228.times (Pack.const 100000000000000000000)
  let a231 := a230.times (Pack.aff b 256 1 1)
  let a232 := a231.times (Pack.aff b 64 1 1)
  let a233 := a232.times (Pack.aff b 16 1 1)
  let a234 := a229.plus a233
  let a235 := a164.times (Pack.const 50000)
  let a236 := a235.times (Pack.aff b 1 1 1)
  let a237 := a236.times (Pack.aff b 1 1 1)
  let a238 := a234.times (Pack.aff b 4 1 1)
  let a239 := a238.times (Pack.aff b 4 1 1)
  let a240 := a239.times (Pack.aff b 4 1 1)
  let a241 := a237.plus a240
  let a242 := a25.times a241
  let a243 := Pack.const rP
  let a244 := a243.times a3
  let a245 := a6.minus a244
  let a246 := Pack.const 75001
  let a247 := Pack.const rO
  let a248 := a247.times a3
  let a249 := a54.times a248
  let a250 := a246.times (Pack.const 100000)
  let a251 := a250.plus a249
  let a252 := a245.times a251
  let a253 := a252.times a25
  let a254 := a244.times a21
  let a255 := a254.times (Pack.const 10000000000)
  let a256 := a253.plus a255
  let a257 := a17.times a256
  let a258 := a257.times (Pack.const 1000000000000000)
  let a259 := a258.times (Pack.aff b 256 1 1)
  let a260 := a259.times (Pack.aff b 64 1 1)
  let a261 := a260.times (Pack.aff b 16 1 1)
  let a262 := a261.times (Pack.aff b 4 1 1)
  let a263 := a262.times (Pack.aff b 4 1 1)
  let a264 := a263.times (Pack.aff b 4 1 1)
  let a265 := a264.times (Pack.aff b 1 1 1)
  let a266 := a265.times (Pack.aff b 1 1 1)
  let a267 := a242.minus a266
  Pack.pass b 512 a267

lemma cash0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 100000 (cash0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.044-1.625*u 3))-↑(gM)*0.00001*(u 0*(1.78+12*u 2+0.81*u 3))*u 3-↑(gH)*0.00001*(1.044-1.625*u 3-u 2*(7.44-6.39*u 3-2.7*u 3*u 3-6.5*u 3*u 3*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![256,64,16,4,1]
  let b := 249
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := p15.scale 100000
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 100000
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 10000000000
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 100000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 10000000000
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 10000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 10000000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 100000
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p90 := hr 3
  have p91 := p89.mul p90
  have p92 := p88.scale 3200
  have p93 := p92.lift 3
  have p94 := p93.sub p91 (by decide +kernel)
  have p95 := p87.mul p94
  have p96 := p85.lift 3
  have p97 := p95.scale 1250000000
  have p98 := p97.lift 1
  have p99 := p98.lift 1
  have p100 := p99.lift 2
  have p101 := p96.add p100 (by decide +kernel)
  have p102 := p68.mul p101
  have p103 := p64.scale 200000
  have p104 := p103.lift 3
  have p105 := p102.lift 0
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := Cert.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p108 := p107.mul p3
  have p109 := Cert.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p110 := Cert.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p111 := p110.mul p15
  have p112 := p109.scale 2000
  have p113 := p112.lift 2
  have p114 := p113.add p111 (by decide +kernel)
  have p115 := Cert.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p116 := p115.mul p90
  have p117 := p114.scale 100
  have p118 := p117.lift 3
  have p119 := p116.lift 2
  have p120 := p118.add p119 (by decide +kernel)
  have p121 := p29.mul p120
  have p122 := p108.mul p121
  have p123 := p122.mul p90
  have p124 := p106.lift 3
  have p125 := p123.scale 20000000000000
  have p126 := p125.lift 1
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p124.sub p128 (by decide +kernel)
  have p130 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p131 := p130.mul p3
  have p132 := Cert.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p133 := Cert.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p134 := p133.mul p90
  have p135 := p132.scale 400000
  have p136 := p135.lift 3
  have p137 := p136.sub p134 (by decide +kernel)
  have p138 := Cert.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p139 := p138.mul p90
  have p140 := p139.mul p90
  have p141 := p137.scale 10000
  have p142 := p141.lift 3
  have p143 := p142.sub p140 (by decide +kernel)
  have p144 := Cert.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p145 := p144.mul p90
  have p146 := p145.mul p90
  have p147 := p146.mul p90
  have p148 := p143.scale 20000
  have p149 := p148.lift 3
  have p150 := p149.sub p147 (by decide +kernel)
  have p151 := p15.mul p150
  have p152 := p94.scale 250000000000000
  have p153 := p152.lift 2
  have p154 := p153.lift 3
  have p155 := p154.lift 3
  have p156 := p155.sub p151 (by decide +kernel)
  have p157 := p131.mul p156
  have p158 := p129.lift 3
  have p159 := p157.scale 10000000000
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 2
  have p164 := p158.sub p163 (by decide +kernel)
  have p165 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p166 := p165.mul p3
  have p167 := p33.mul p166
  have p168 := p31.mul p38
  have p169 := p168.lift 4
  have p170 := p11.scale 10000000000
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p169.sub p173 (by decide +kernel)
  have p175 := p1.mul p174
  have p176 := p29.mul p17
  have p177 := p31.scale 10000000000
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p179.add p176 (by decide +kernel)
  have p181 := p180.mul p166
  have p182 := p175.scale 100000
  have p183 := p181.lift 4
  have p184 := p182.sub p183 (by decide +kernel)
  have p185 := p167.mul p184
  have p186 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p187 := p186.mul p3
  have p188 := p41.mul p187
  have p189 := p17.mul p65
  have p190 := p31.scale 200000
  have p191 := p190.lift 1
  have p192 := p191.lift 2
  have p193 := p189.lift 0
  have p194 := p192.sub p193 (by decide +kernel)
  have p195 := p194.lift 4
  have p196 := p11.scale 200000
  have p197 := p196.lift 0
  have p198 := p197.lift 1
  have p199 := p198.lift 2
  have p200 := p195.sub p199 (by decide +kernel)
  have p201 := p188.mul p200
  have p202 := p201.scale 5000000000
  have p203 := p185.add p202 (by decide +kernel)
  have p204 := p1.mul p33
  have p205 := p204.mul p166
  have p206 := p205.add p188 (by decide +kernel)
  have p207 := p80.lift 4
  have p208 := p11.scale 100000
  have p209 := p208.lift 1
  have p210 := p209.lift 2
  have p211 := p207.sub p210 (by decide +kernel)
  have p212 := p74.mul p211
  have p213 := p71.scale 100000
  have p214 := p213.lift 1
  have p215 := p214.lift 4
  have p216 := p215.add p212 (by decide +kernel)
  have p217 := p206.mul p216
  have p218 := p217.scale 100000
  have p219 := p218.lift 0
  have p220 := p203.add p219 (by decide +kernel)
  have p221 := p17.mul p220
  have p222 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p223 := p222.mul p3
  have p224 := p223.mul p11
  have p225 := p80.sub p27 (by decide +kernel)
  have p226 := p225.lift 4
  have p227 := p226.sub p210 (by decide +kernel)
  have p228 := p224.mul p227
  have p229 := p221.lift 4
  have p230 := p228.scale 100000000000000000000
  have p231 := p230.lift 0
  have p232 := p231.lift 1
  have p233 := p232.lift 2
  have p234 := p229.add p233 (by decide +kernel)
  have p235 := p164.scale 50000
  have p236 := p235.lift 4
  have p237 := p236.lift 4
  have p238 := p234.lift 3
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p237.add p240 (by decide +kernel)
  have p242 := p25.mul p241
  have p243 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p244 := p243.mul p3
  have p245 := p6.sub p244 (by decide +kernel)
  have p246 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p247 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p248 := p247.mul p3
  have p249 := p54.mul p248
  have p250 := p246.scale 100000
  have p251 := p250.add p249 (by decide +kernel)
  have p252 := p245.mul p251
  have p253 := p252.mul p25
  have p254 := p244.mul p21
  have p255 := p254.scale 10000000000
  have p256 := p253.add p255 (by decide +kernel)
  have p257 := p17.mul p256
  have p258 := p257.scale 1000000000000000
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p261.lift 3
  have p263 := p262.lift 3
  have p264 := p263.lift 3
  have p265 := p264.lift 4
  have p266 := p265.lift 4
  have p267 := p242.sub p266 (by decide +kernel)
  refine p267.yes (m:=512) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=256) rfl ?_
  refine Grid.next (n:=64) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 16 (B 2).1 (B 2).2
  let a16 := Pack.aff b 64 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 64 1 1)
  let a24 := a23.times (Pack.aff b 16 1 1)
  let a25 := a24.plus a21
  let a26 := a15.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 64 1 1)
  let a28 := a17.minus a27
  let a29 := Pack.aff b 256 (B 0).1 (B 0).2
  let a30 := a6.times (Pack.aff b 256 1 1)
  let a31 := a30.minus a29
  let a32 := Pack.const gS
  let a33 := a32.times a3
  let a34 := a6.times (Pack.aff b 16 1 1)
  let a35 := a34.plus a15
  let a36 := a35.times (Pack.const 100000)
  let a37 := a36.times (Pack.aff b 64 1 1)
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := Pack.const gB
  let a41 := a40.times a3
  let a42 := a41.times (Pack.const 10000000000)
  let a43 := a42.times (Pack.aff b 64 1 1)
  let a44 := a43.times (Pack.aff b 16 1 1)
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (Pack.const 100000000000000000000)
  let a48 := a47.times (Pack.aff b 256 1 1)
  let a49 := a48.times (Pack.aff b 64 1 1)
  let a50 := a49.times (Pack.aff b 16 1 1)
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := Pack.const 24999
  let a55 := a54.times a17
  let a56 := a15.times (Pack.const 10000000000)
  let a57 := a56.times (Pack.aff b 64 1 1)
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (Pack.const 10000000000)
  let a61 := a60.times (Pack.aff b 256 1 1)
  let a62 := a61.times (Pack.aff b 64 1 1)
  let a63 := a62.times (Pack.aff b 16 1 1)
  let a64 := a52.minus a63
  let a65 := Pack.const 1
  let a66 := a41.times a65
  let a67 := a33.times (Pack.const 2)
  let a68 := a67.plus a66
  let a69 := Pack.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := Pack.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (Pack.const 10000000000)
  let a78 := a77.times (Pack.aff b 64 1 1)
  let a79 := a78.times (Pack.aff b 16 1 1)
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (Pack.const 100000)
  let a83 := a82.times (Pack.aff b 64 1 1)
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := Pack.const 261
  let a89 := Pack.const 13
  let a90 := Pack.aff b 4 (B 3).1 (B 3).2
  let a91 := a89.times a90
  let a92 := a88.times (Pack.const 3200)
  let a93 := a92.times (Pack.aff b 4 1 1)
  let a94 := a93.minus a91
  let a95 := a87.times a94
  let a96 := a85.times (Pack.aff b 4 1 1)
  let a97 := a95.times (Pack.const 1250000000)
  let a98 := a97.times (Pack.aff b 64 1 1)
  let a99 := a98.times (Pack.aff b 64 1 1)
  let a100 := a99.times (Pack.aff b 16 1 1)
  let a101 := a96.plus a100
  let a102 := a68.times a101
  let a103 := a64.times (Pack.const 200000)
  let a104 := a103.times (Pack.aff b 4 1 1)
  let a105 := a102.times (Pack.aff b 256 1 1)
  let a106 := a104.minus a105
  let a107 := Pack.const gM
  let a108 := a107.times a3
  let a109 := Pack.const 89
  let a110 := Pack.const 12
  let a111 := a110.times a15
  let a112 := a109.times (Pack.const 2000)
  let a113 := a112.times (Pack.aff b 16 1 1)
  let a114 := a113.plus a111
  let a115 := Pack.const 81
  let a116 := a115.times a90
  let a117 := a114.times (Pack.const 100)
  let a118 := a117.times (Pack.aff b 4 1 1)
  let a119 := a116.times (Pack.aff b 16 1 1)
  let a120 := a118.plus a119
  let a121 := a29.times a120
  let a122 := a108.times a121
  let a123 := a122.times a90
  let a124 := a106.times (Pack.aff b 4 1 1)
  let a125 := a123.times (Pack.const 20000000000000)
  let a126 := a125.times (Pack.aff b 64 1 1)
  let a127 := a126.times (Pack.aff b 64 1 1)
  let a128 := a127.times (Pack.aff b 16 1 1)
  let a129 := a124.minus a128
  let a130 := Pack.const gH
  let a131 := a130.times a3
  let a132 := Pack.const 186
  let a133 := Pack.const 639
  let a134 := a133.times a90
  let a135 := a132.times (Pack.const 400000)
  let a136 := a135.times (Pack.aff b 4 1 1)
  let a137 := a136.minus a134
  let a138 := Pack.const 27
  let a139 := a138.times a90
  let a140 := a139.times a90
  let a141 := a137.times (Pack.const 10000)
  let a142 := a141.times (Pack.aff b 4 1 1)
  let a143 := a142.minus a140
  let a144 := Pack.const 13
  let a145 := a144.times a90
  let a146 := a145.times a90
  let a147 := a146.times a90
  let a148 := a143.times (Pack.const 20000)
  let a149 := a148.times (Pack.aff b 4 1 1)
  let a150 := a149.minus a147
  let a151 := a15.times a150
  let a152 := a94.times (Pack.const 250000000000000)
  let a153 := a152.times (Pack.aff b 16 1 1)
  let a154 := a153.times (Pack.aff b 4 1 1)
  let a155 := a154.times (Pack.aff b 4 1 1)
  let a156 := a155.minus a151
  let a157 := a131.times a156
  let a158 := a129.times (Pack.aff b 4 1 1)
  let a159 := a157.times (Pack.const 10000000000)
  let a160 := a159.times (Pack.aff b 256 1 1)
  let a161 := a160.times (Pack.aff b 64 1 1)
  let a162 := a161.times (Pack.aff b 64 1 1)
  let a163 := a162.times (Pack.aff b 16 1 1)
  let a164 := a158.minus a163
  let a165 := Pack.const rX
  let a166 := a165.times a3
  let a167 := a33.times a166
  let a168 := a31.times a38
  let a169 := a168.times (Pack.aff b 1 1 1)
  let a170 := a11.times (Pack.const 10000000000)
  let a171 := a170.times (Pack.aff b 256 1 1)
  let a172 := a171.times (Pack.aff b 64 1 1)
  let a173 := a172.times (Pack.aff b 16 1 1)
  let a174 := a169.minus a173
  let a175 := a1.times a174
  let a176 := a29.times a17
  let a177 := a31.times (Pack.const 10000000000)
  let a178 := a177.times (Pack.aff b 64 1 1)
  let a179 := a178.times (Pack.aff b 16 1 1)
  let a180 := a179.plus a176
  let a181 := a180.times a166
  let a182 := a175.times (Pack.const 100000)
  let a183 := a181.times (Pack.aff b 1 1 1)
  let a184 := a182.minus a183
  let a185 := a167.times a184
  let a186 := Pack.const rY
  let a187 := a186.times a3
  let a188 := a41.times a187
  let a189 := a17.times a65
  let a190 := a31.times (Pack.const 200000)
  let a191 := a190.times (Pack.aff b 64 1 1)
  let a192 := a191.times (Pack.aff b 16 1 1)
  let a193 := a189.times (Pack.aff b 256 1 1)
  let a194 := a192.minus a193
  let a195 := a194.times (Pack.aff b 1 1 1)
  let a196 := a11.times (Pack.const 200000)
  let a197 := a196.times (Pack.aff b 256 1 1)
  let a198 := a197.times (Pack.aff b 64 1 1)
  let a199 := a198.times (Pack.aff b 16 1 1)
  let a200 := a195.minus a199
  let a201 := a188.times a200
  let a202 := a201.times (Pack.const 5000000000)
  let a203 := a185.plus a202
  let a204 := a1.times a33
  let a205 := a204.times a166
  let a206 := a205.plus a188
  let a207 := a80.times (Pack.aff b 1 1 1)
  let a208 := a11.times (Pack.const 100000)
  let a209 := a208.times (Pack.aff b 64 1 1)
  let a210 := a209.times (Pack.aff b 16 1 1)
  let a211 := a207.minus a210
  let a212 := a74.times a211
  let a213 := a71.times (Pack.const 100000)
  let a214 := a213.times (Pack.aff b 64 1 1)
  let a215 := a214.times (Pack.aff b 1 1 1)
  let a216 := a215.plus a212
  let a217 := a206.times a216
  let a218 := a217.times (Pack.const 100000)
  let a219 := a218.times (Pack.aff b 256 1 1)
  let a220 := a203.plus a219
  let a221 := a17.times a220
  let a222 := Pack.const rI
  let a223 := a222.times a3
  let a224 := a223.times a11
  let a225 := a80.minus a27
  let a226 := a225.times (Pack.aff b 1 1 1)
  let a227 := a226.minus a210
  let a228 := a224.times a227
  let a229 := a221.times (Pack.aff b 1 1 1)
  let a230 := a228.times (Pack.const 100000000000000000000)
  let a231 := a230.times (Pack.aff b 256 1 1)
  let a232 := a231.times (Pack.aff b 64 1 1)
  let a233 := a232.times (Pack.aff b 16 1 1)
  let a234 := a229.plus a233
  let a235 := a164.times (Pack.const 50000)
  let a236 := a235.times (Pack.aff b 1 1 1)
  let a237 := a236.times (Pack.aff b 1 1 1)
  let a238 := a234.times (Pack.aff b 4 1 1)
  let a239 := a238.times (Pack.aff b 4 1 1)
  let a240 := a239.times (Pack.aff b 4 1 1)
  let a241 := a237.plus a240
  let a242 := a10.plus a108
  let a243 := a242.times a121
  let a244 := a33.times a29
  let a245 := a1.times a38
  let a246 := a245.times (Pack.aff b 4 1 1)
  let a247 := a90.times (Pack.const 100000)
  let a248 := a247.times (Pack.aff b 64 1 1)
  let a249 := a248.times (Pack.aff b 16 1 1)
  let a250 := a246.plus a249
  let a251 := a1.times a17
  let a252 := a251.times a166
  let a253 := a250.times (Pack.const 100000)
  let a254 := a252.times (Pack.aff b 4 1 1)
  let a255 := a253.plus a254
  let a256 := a244.times a255
  let a257 := a243.times (Pack.const 100000000)
  let a258 := a257.times (Pack.aff b 64 1 1)
  let a259 := a258.minus a256
  let a260 := a38.times (Pack.aff b 256 1 1)
  let a261 := a31.times (Pack.const 100000)
  let a262 := a261.times (Pack.aff b 64 1 1)
  let a263 := a262.times (Pack.aff b 16 1 1)
  let a264 := a260.minus a263
  let a265 := a90.times a65
  let a266 := a264.times (Pack.aff b 4 1 1)
  let a267 := a265.times (Pack.const 50000)
  let a268 := a267.times (Pack.aff b 256 1 1)
  let a269 := a268.times (Pack.aff b 64 1 1)
  let a270 := a269.times (Pack.aff b 16 1 1)
  let a271 := a266.plus a270
  let a272 := a17.times a187
  let a273 := a271.times (Pack.const 100000)
  let a274 := a272.times (Pack.aff b 256 1 1)
  let a275 := a274.times (Pack.aff b 4 1 1)
  let a276 := a273.plus a275
  let a277 := a41.times a276
  let a278 := a277.times (Pack.const 100000)
  let a279 := a259.minus a278
  let a280 := a279.times a90
  let a281 := a280.times (Pack.const 10000000000)
  let a282 := a281.times (Pack.aff b 64 1 1)
  let a283 := a282.times (Pack.aff b 16 1 1)
  let a284 := a283.times (Pack.aff b 4 1 1)
  let a285 := a284.times (Pack.aff b 1 1 1)
  let a286 := a285.times (Pack.aff b 1 1 1)
  let a287 := a241.plus a286
  let a288 := a25.times a287
  let a289 := Pack.const rP
  let a290 := a289.times a3
  let a291 := a6.minus a290
  let a292 := Pack.const 75001
  let a293 := Pack.const rO
  let a294 := a293.times a3
  let a295 := a54.times a294
  let a296 := a292.times (Pack.const 100000)
  let a297 := a296.plus a295
  let a298 := a291.times a297
  let a299 := a298.times a25
  let a300 := a290.times a21
  let a301 := a300.times (Pack.const 10000000000)
  let a302 := a299.plus a301
  let a303 := a17.times a302
  let a304 := a290.times a10
  let a305 := a304.times a17
  let a306 := a305.times a121
  let a307 := a306.times a90
  let a308 := a303.times (Pack.aff b 256 1 1)
  let a309 := a308.times (Pack.aff b 4 1 1)
  let a310 := a309.times (Pack.aff b 4 1 1)
  let a311 := a307.times (Pack.const 100000000)
  let a312 := a311.times (Pack.aff b 64 1 1)
  let a313 := a312.times (Pack.aff b 1 1 1)
  let a314 := a310.plus a313
  let a315 := a314.times (Pack.const 1000000000000000)
  let a316 := a315.times (Pack.aff b 64 1 1)
  let a317 := a316.times (Pack.aff b 16 1 1)
  let a318 := a317.times (Pack.aff b 4 1 1)
  let a319 := a318.times (Pack.aff b 1 1 1)
  let a320 := a319.times (Pack.aff b 1 1 1)
  let a321 := a288.minus a320
  Pack.pass b 512 a321

lemma cash1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 100000 (cash1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.044-1.625*u 3))-↑(gM)*0.00001*(u 0*(1.78+12*u 2+0.81*u 3))*u 3-↑(gH)*0.00001*(1.044-1.625*u 3-u 2*(7.44-6.39*u 3-2.7*u 3*u 3-6.5*u 3*u 3*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(1.78+12*u 2+0.81*u 3))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(1.78+12*u 2+0.81*u 3))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![256,64,16,4,1]
  let b := 249
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := p15.scale 100000
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 100000
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 10000000000
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 100000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 10000000000
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 10000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 10000000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 100000
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p90 := hr 3
  have p91 := p89.mul p90
  have p92 := p88.scale 3200
  have p93 := p92.lift 3
  have p94 := p93.sub p91 (by decide +kernel)
  have p95 := p87.mul p94
  have p96 := p85.lift 3
  have p97 := p95.scale 1250000000
  have p98 := p97.lift 1
  have p99 := p98.lift 1
  have p100 := p99.lift 2
  have p101 := p96.add p100 (by decide +kernel)
  have p102 := p68.mul p101
  have p103 := p64.scale 200000
  have p104 := p103.lift 3
  have p105 := p102.lift 0
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := Cert.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p108 := p107.mul p3
  have p109 := Cert.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p110 := Cert.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p111 := p110.mul p15
  have p112 := p109.scale 2000
  have p113 := p112.lift 2
  have p114 := p113.add p111 (by decide +kernel)
  have p115 := Cert.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p116 := p115.mul p90
  have p117 := p114.scale 100
  have p118 := p117.lift 3
  have p119 := p116.lift 2
  have p120 := p118.add p119 (by decide +kernel)
  have p121 := p29.mul p120
  have p122 := p108.mul p121
  have p123 := p122.mul p90
  have p124 := p106.lift 3
  have p125 := p123.scale 20000000000000
  have p126 := p125.lift 1
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p124.sub p128 (by decide +kernel)
  have p130 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p131 := p130.mul p3
  have p132 := Cert.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p133 := Cert.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p134 := p133.mul p90
  have p135 := p132.scale 400000
  have p136 := p135.lift 3
  have p137 := p136.sub p134 (by decide +kernel)
  have p138 := Cert.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p139 := p138.mul p90
  have p140 := p139.mul p90
  have p141 := p137.scale 10000
  have p142 := p141.lift 3
  have p143 := p142.sub p140 (by decide +kernel)
  have p144 := Cert.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p145 := p144.mul p90
  have p146 := p145.mul p90
  have p147 := p146.mul p90
  have p148 := p143.scale 20000
  have p149 := p148.lift 3
  have p150 := p149.sub p147 (by decide +kernel)
  have p151 := p15.mul p150
  have p152 := p94.scale 250000000000000
  have p153 := p152.lift 2
  have p154 := p153.lift 3
  have p155 := p154.lift 3
  have p156 := p155.sub p151 (by decide +kernel)
  have p157 := p131.mul p156
  have p158 := p129.lift 3
  have p159 := p157.scale 10000000000
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 2
  have p164 := p158.sub p163 (by decide +kernel)
  have p165 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p166 := p165.mul p3
  have p167 := p33.mul p166
  have p168 := p31.mul p38
  have p169 := p168.lift 4
  have p170 := p11.scale 10000000000
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p169.sub p173 (by decide +kernel)
  have p175 := p1.mul p174
  have p176 := p29.mul p17
  have p177 := p31.scale 10000000000
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p179.add p176 (by decide +kernel)
  have p181 := p180.mul p166
  have p182 := p175.scale 100000
  have p183 := p181.lift 4
  have p184 := p182.sub p183 (by decide +kernel)
  have p185 := p167.mul p184
  have p186 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p187 := p186.mul p3
  have p188 := p41.mul p187
  have p189 := p17.mul p65
  have p190 := p31.scale 200000
  have p191 := p190.lift 1
  have p192 := p191.lift 2
  have p193 := p189.lift 0
  have p194 := p192.sub p193 (by decide +kernel)
  have p195 := p194.lift 4
  have p196 := p11.scale 200000
  have p197 := p196.lift 0
  have p198 := p197.lift 1
  have p199 := p198.lift 2
  have p200 := p195.sub p199 (by decide +kernel)
  have p201 := p188.mul p200
  have p202 := p201.scale 5000000000
  have p203 := p185.add p202 (by decide +kernel)
  have p204 := p1.mul p33
  have p205 := p204.mul p166
  have p206 := p205.add p188 (by decide +kernel)
  have p207 := p80.lift 4
  have p208 := p11.scale 100000
  have p209 := p208.lift 1
  have p210 := p209.lift 2
  have p211 := p207.sub p210 (by decide +kernel)
  have p212 := p74.mul p211
  have p213 := p71.scale 100000
  have p214 := p213.lift 1
  have p215 := p214.lift 4
  have p216 := p215.add p212 (by decide +kernel)
  have p217 := p206.mul p216
  have p218 := p217.scale 100000
  have p219 := p218.lift 0
  have p220 := p203.add p219 (by decide +kernel)
  have p221 := p17.mul p220
  have p222 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p223 := p222.mul p3
  have p224 := p223.mul p11
  have p225 := p80.sub p27 (by decide +kernel)
  have p226 := p225.lift 4
  have p227 := p226.sub p210 (by decide +kernel)
  have p228 := p224.mul p227
  have p229 := p221.lift 4
  have p230 := p228.scale 100000000000000000000
  have p231 := p230.lift 0
  have p232 := p231.lift 1
  have p233 := p232.lift 2
  have p234 := p229.add p233 (by decide +kernel)
  have p235 := p164.scale 50000
  have p236 := p235.lift 4
  have p237 := p236.lift 4
  have p238 := p234.lift 3
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p237.add p240 (by decide +kernel)
  have p242 := p10.add p108 (by decide +kernel)
  have p243 := p242.mul p121
  have p244 := p33.mul p29
  have p245 := p1.mul p38
  have p246 := p245.lift 3
  have p247 := p90.scale 100000
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p246.add p249 (by decide +kernel)
  have p251 := p1.mul p17
  have p252 := p251.mul p166
  have p253 := p250.scale 100000
  have p254 := p252.lift 3
  have p255 := p253.add p254 (by decide +kernel)
  have p256 := p244.mul p255
  have p257 := p243.scale 100000000
  have p258 := p257.lift 1
  have p259 := p258.sub p256 (by decide +kernel)
  have p260 := p38.lift 0
  have p261 := p31.scale 100000
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p260.sub p263 (by decide +kernel)
  have p265 := p90.mul p65
  have p266 := p264.lift 3
  have p267 := p265.scale 50000
  have p268 := p267.lift 0
  have p269 := p268.lift 1
  have p270 := p269.lift 2
  have p271 := p266.add p270 (by decide +kernel)
  have p272 := p17.mul p187
  have p273 := p271.scale 100000
  have p274 := p272.lift 0
  have p275 := p274.lift 3
  have p276 := p273.add p275 (by decide +kernel)
  have p277 := p41.mul p276
  have p278 := p277.scale 100000
  have p279 := p259.sub p278 (by decide +kernel)
  have p280 := p279.mul p90
  have p281 := p280.scale 10000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p283.lift 3
  have p285 := p284.lift 4
  have p286 := p285.lift 4
  have p287 := p241.add p286 (by decide +kernel)
  have p288 := p25.mul p287
  have p289 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p290 := p289.mul p3
  have p291 := p6.sub p290 (by decide +kernel)
  have p292 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p293 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p294 := p293.mul p3
  have p295 := p54.mul p294
  have p296 := p292.scale 100000
  have p297 := p296.add p295 (by decide +kernel)
  have p298 := p291.mul p297
  have p299 := p298.mul p25
  have p300 := p290.mul p21
  have p301 := p300.scale 10000000000
  have p302 := p299.add p301 (by decide +kernel)
  have p303 := p17.mul p302
  have p304 := p290.mul p10
  have p305 := p304.mul p17
  have p306 := p305.mul p121
  have p307 := p306.mul p90
  have p308 := p303.lift 0
  have p309 := p308.lift 3
  have p310 := p309.lift 3
  have p311 := p307.scale 100000000
  have p312 := p311.lift 1
  have p313 := p312.lift 4
  have p314 := p310.add p313 (by decide +kernel)
  have p315 := p314.scale 1000000000000000
  have p316 := p315.lift 1
  have p317 := p316.lift 2
  have p318 := p317.lift 3
  have p319 := p318.lift 4
  have p320 := p319.lift 4
  have p321 := p288.sub p320 (by decide +kernel)
  refine p321.yes (m:=512) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=256) rfl ?_
  refine Grid.next (n:=64) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 175
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 4 (B 2).1 (B 2).2
  let a16 := Pack.aff b 12 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 12 1 1)
  let a24 := a23.times (Pack.aff b 4 1 1)
  let a25 := a24.plus a21
  let a26 := Pack.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := Pack.aff b 24 (B 0).1 (B 0).2
  let a30 := Pack.const 89
  let a31 := Pack.const 12
  let a32 := a31.times a15
  let a33 := a30.times (Pack.const 2000)
  let a34 := a33.times (Pack.aff b 4 1 1)
  let a35 := a34.plus a32
  let a36 := Pack.const 81
  let a37 := Pack.aff b 2 (B 3).1 (B 3).2
  let a38 := a36.times a37
  let a39 := a35.times (Pack.const 100)
  let a40 := a39.times (Pack.aff b 2 1 1)
  let a41 := a38.times (Pack.aff b 4 1 1)
  let a42 := a40.plus a41
  let a43 := a29.times a42
  let a44 := a28.times a43
  let a45 := Pack.const gS
  let a46 := a45.times a3
  let a47 := Pack.const rX
  let a48 := a47.times a3
  let a49 := a46.times a48
  let a50 := a49.times a29
  let a51 := a6.times (Pack.aff b 4 1 1)
  let a52 := a51.plus a15
  let a53 := a1.times a52
  let a54 := a53.times (Pack.aff b 2 1 1)
  let a55 := a37.times (Pack.aff b 4 1 1)
  let a56 := a54.plus a55
  let a57 := a50.times a56
  let a58 := a44.times (Pack.const 1000)
  let a59 := a58.minus a57
  let a60 := Pack.const gB
  let a61 := a60.times a3
  let a62 := Pack.const rY
  let a63 := a62.times a3
  let a64 := a61.times a63
  let a65 := a15.times (Pack.aff b 24 1 1)
  let a66 := a29.times (Pack.aff b 4 1 1)
  let a67 := a65.plus a66
  let a68 := Pack.const 1
  let a69 := a37.times a68
  let a70 := a67.times (Pack.const 2)
  let a71 := a70.times (Pack.aff b 2 1 1)
  let a72 := a69.times (Pack.aff b 24 1 1)
  let a73 := a72.times (Pack.aff b 4 1 1)
  let a74 := a71.plus a73
  let a75 := a64.times a74
  let a76 := a75.times (Pack.const 50000)
  let a77 := a59.minus a76
  let a78 := a25.times a77
  let a79 := Pack.const rP
  let a80 := a79.times a3
  let a81 := a6.minus a80
  let a82 := Pack.const rO
  let a83 := a82.times a3
  let a84 := a68.times a83
  let a85 := a68.times (Pack.const 100000)
  let a86 := a85.plus a84
  let a87 := a81.times a86
  let a88 := a87.times a25
  let a89 := a80.times a21
  let a90 := a89.times (Pack.const 200000)
  let a91 := a88.plus a90
  let a92 := a91.times a43
  let a93 := a78.times (Pack.const 200)
  let a94 := a93.plus a92
  Pack.pass b 48 a94

lemma cash2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 100000 (cash2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(1.78+12*u 2+0.81*u 3))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(1.78+12*u 2+0.81*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 175
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p31 := Cert.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p32 := p31.mul p15
  have p33 := p30.scale 2000
  have p34 := p33.lift 2
  have p35 := p34.add p32 (by decide +kernel)
  have p36 := Cert.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p37 := hr 3
  have p38 := p36.mul p37
  have p39 := p35.scale 100
  have p40 := p39.lift 3
  have p41 := p38.lift 2
  have p42 := p40.add p41 (by decide +kernel)
  have p43 := p29.mul p42
  have p44 := p28.mul p43
  have p45 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p46 := p45.mul p3
  have p47 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p48 := p47.mul p3
  have p49 := p46.mul p48
  have p50 := p49.mul p29
  have p51 := p6.lift 2
  have p52 := p51.add p15 (by decide +kernel)
  have p53 := p1.mul p52
  have p54 := p53.lift 3
  have p55 := p37.lift 2
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p44.scale 1000
  have p59 := p58.sub p57 (by decide +kernel)
  have p60 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p61 := p60.mul p3
  have p62 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p63 := p62.mul p3
  have p64 := p61.mul p63
  have p65 := p15.lift 0
  have p66 := p29.lift 2
  have p67 := p65.add p66 (by decide +kernel)
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p69 := p37.mul p68
  have p70 := p67.scale 2
  have p71 := p70.lift 3
  have p72 := p69.lift 0
  have p73 := p72.lift 2
  have p74 := p71.add p73 (by decide +kernel)
  have p75 := p64.mul p74
  have p76 := p75.scale 50000
  have p77 := p59.sub p76 (by decide +kernel)
  have p78 := p25.mul p77
  have p79 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p80 := p79.mul p3
  have p81 := p6.sub p80 (by decide +kernel)
  have p82 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p83 := p82.mul p3
  have p84 := p68.mul p83
  have p85 := p68.scale 100000
  have p86 := p85.add p84 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.mul p25
  have p89 := p80.mul p21
  have p90 := p89.scale 200000
  have p91 := p88.add p90 (by decide +kernel)
  have p92 := p91.mul p43
  have p93 := p78.scale 200
  have p94 := p93.add p92 (by decide +kernel)
  refine p94.yes (m:=48) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 213
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 3 (B 2).1 (B 2).2
  let a16 := Pack.aff b 15 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 15 1 1)
  let a24 := a23.times (Pack.aff b 3 1 1)
  let a25 := a24.plus a21
  let a26 := Pack.const gH
  let a27 := a26.times a3
  let a28 := Pack.const gS
  let a29 := a28.times a3
  let a30 := Pack.const gB
  let a31 := a30.times a3
  let a32 := Pack.const 1
  let a33 := a31.times a32
  let a34 := a29.times (Pack.const 2)
  let a35 := a34.plus a33
  let a36 := Pack.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (Pack.const 2000000000000000)
  let a42 := a41.times (Pack.aff b 3 1 1)
  let a43 := a42.plus a40
  let a44 := Pack.const 53
  let a45 := Pack.aff b 45 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := Pack.const 59
  let a48 := a47.times a15
  let a49 := a48.times a15
  let a50 := a46.times (Pack.const 200000)
  let a51 := a50.times (Pack.aff b 3 1 1)
  let a52 := a51.times (Pack.aff b 3 1 1)
  let a53 := a49.times (Pack.aff b 45 1 1)
  let a54 := a52.plus a53
  let a55 := a54.times a4
  let a56 := a43.times (Pack.aff b 45 1 1)
  let a57 := a56.times (Pack.aff b 3 1 1)
  let a58 := a55.times (Pack.const 4000)
  let a59 := a57.plus a58
  let a60 := a1.times a29
  let a61 := Pack.const rX
  let a62 := a61.times a3
  let a63 := a60.times a62
  let a64 := Pack.const rY
  let a65 := a64.times a3
  let a66 := a31.times a65
  let a67 := a63.plus a66
  let a68 := Pack.const gV
  let a69 := a68.times a3
  let a70 := a67.times a69
  let a71 := a70.times (Pack.const 200000)
  let a72 := a71.times (Pack.aff b 45 1 1)
  let a73 := a72.times (Pack.aff b 3 1 1)
  let a74 := a73.times (Pack.aff b 3 1 1)
  let a75 := a59.minus a74
  let a76 := a17.times a75
  let a77 := Pack.const rI
  let a78 := a77.times a3
  let a79 := a78.times a11
  let a80 := a76.times (Pack.aff b 1 1 1)
  let a81 := a79.times (Pack.const 200000000000000000000)
  let a82 := a81.times (Pack.aff b 45 1 1)
  let a83 := a82.times (Pack.aff b 15 1 1)
  let a84 := a83.times (Pack.aff b 3 1 1)
  let a85 := a84.times (Pack.aff b 3 1 1)
  let a86 := a85.times (Pack.aff b 3 1 1)
  let a87 := a80.minus a86
  let a88 := a25.times a87
  let a89 := Pack.const rP
  let a90 := a89.times a3
  let a91 := a6.minus a90
  let a92 := Pack.const rO
  let a93 := a92.times a3
  let a94 := a32.times a93
  let a95 := a32.times (Pack.const 100000)
  let a96 := a95.plus a94
  let a97 := a91.times a96
  let a98 := a97.times a25
  let a99 := a90.times a21
  let a100 := a99.times (Pack.const 200000)
  let a101 := a98.plus a100
  let a102 := a101.times a54
  let a103 := a102.times a17
  let a104 := a88.times (Pack.const 50)
  let a105 := a103.times (Pack.aff b 1 1 1)
  let a106 := a104.plus a105
  Pack.pass b 90 a106

lemma cash3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 100000 (cash3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.12*u 0+1.18*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.12*u 0+1.18*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![45,15,3,3,1]
  let b := 213
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := Cert.atom (x:=t) (s:=s) (b:=b) 53 25 2.12 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := Cert.atom (x:=t) (s:=s) (b:=b) 59 50 1.18 (by norm_num)
  have p48 := p47.mul p15
  have p49 := p48.mul p15
  have p50 := p46.scale 200000
  have p51 := p50.lift 2
  have p52 := p51.lift 2
  have p53 := p49.lift 0
  have p54 := p52.add p53 (by decide +kernel)
  have p55 := p54.mul p4
  have p56 := p43.lift 0
  have p57 := p56.lift 2
  have p58 := p55.scale 4000
  have p59 := p57.add p58 (by decide +kernel)
  have p60 := p1.mul p29
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p62 := p61.mul p3
  have p63 := p60.mul p62
  have p64 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p65 := p64.mul p3
  have p66 := p31.mul p65
  have p67 := p63.add p66 (by decide +kernel)
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p69 := p68.mul p3
  have p70 := p67.mul p69
  have p71 := p70.scale 200000
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p73.lift 2
  have p75 := p59.sub p74 (by decide +kernel)
  have p76 := p17.mul p75
  have p77 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p78 := p77.mul p3
  have p79 := p78.mul p11
  have p80 := p76.lift 4
  have p81 := p79.scale 200000000000000000000
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p83.lift 2
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p80.sub p86 (by decide +kernel)
  have p88 := p25.mul p87
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p90 := p89.mul p3
  have p91 := p6.sub p90 (by decide +kernel)
  have p92 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p93 := p92.mul p3
  have p94 := p32.mul p93
  have p95 := p32.scale 100000
  have p96 := p95.add p94 (by decide +kernel)
  have p97 := p91.mul p96
  have p98 := p97.mul p25
  have p99 := p90.mul p21
  have p100 := p99.scale 200000
  have p101 := p98.add p100 (by decide +kernel)
  have p102 := p101.mul p54
  have p103 := p102.mul p17
  have p104 := p88.scale 50
  have p105 := p103.lift 4
  have p106 := p104.add p105 (by decide +kernel)
  refine p106.yes (m:=90) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
  let b := 165
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 2 (B 2).1 (B 2).2
  let a16 := Pack.aff b 8 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 8 1 1)
  let a24 := a23.times (Pack.aff b 2 1 1)
  let a25 := a24.plus a21
  let a26 := Pack.const gH
  let a27 := a26.times a3
  let a28 := Pack.const gS
  let a29 := a28.times a3
  let a30 := Pack.const gB
  let a31 := a30.times a3
  let a32 := Pack.const 1
  let a33 := a31.times a32
  let a34 := a29.times (Pack.const 2)
  let a35 := a34.plus a33
  let a36 := Pack.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (Pack.const 2000000000000000)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a42.plus a40
  let a44 := Pack.const 53
  let a45 := Pack.aff b 16 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := Pack.const 59
  let a48 := a47.times a15
  let a49 := a48.times a15
  let a50 := a46.times (Pack.const 200000)
  let a51 := a50.times (Pack.aff b 2 1 1)
  let a52 := a51.times (Pack.aff b 2 1 1)
  let a53 := a49.times (Pack.aff b 16 1 1)
  let a54 := a52.plus a53
  let a55 := a54.times a10
  let a56 := a43.times (Pack.aff b 16 1 1)
  let a57 := a56.times (Pack.aff b 2 1 1)
  let a58 := a55.times (Pack.const 4000)
  let a59 := a57.plus a58
  let a60 := Pack.const rI
  let a61 := a60.times a3
  let a62 := a61.times (Pack.const 2000000000000000)
  let a63 := a62.times (Pack.aff b 16 1 1)
  let a64 := a63.times (Pack.aff b 2 1 1)
  let a65 := a64.times (Pack.aff b 2 1 1)
  let a66 := a59.minus a65
  let a67 := a25.times a66
  let a68 := Pack.const rP
  let a69 := a68.times a3
  let a70 := a69.times a10
  let a71 := a70.times a17
  let a72 := a71.times a54
  let a73 := a72.times (Pack.const 400000000)
  let a74 := a73.times (Pack.aff b 1 1 1)
  let a75 := a67.minus a74
  Pack.pass b 32 a75

lemma cash4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 100000 (cash4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.12*u 0+1.18*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.12*u 0+1.18*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![16,8,2,2,1]
  let b := 165
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := Cert.atom (x:=t) (s:=s) (b:=b) 53 25 2.12 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := Cert.atom (x:=t) (s:=s) (b:=b) 59 50 1.18 (by norm_num)
  have p48 := p47.mul p15
  have p49 := p48.mul p15
  have p50 := p46.scale 200000
  have p51 := p50.lift 2
  have p52 := p51.lift 2
  have p53 := p49.lift 0
  have p54 := p52.add p53 (by decide +kernel)
  have p55 := p54.mul p10
  have p56 := p43.lift 0
  have p57 := p56.lift 2
  have p58 := p55.scale 4000
  have p59 := p57.add p58 (by decide +kernel)
  have p60 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p61 := p60.mul p3
  have p62 := p61.scale 2000000000000000
  have p63 := p62.lift 0
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p59.sub p65 (by decide +kernel)
  have p67 := p25.mul p66
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p69 := p68.mul p3
  have p70 := p69.mul p10
  have p71 := p70.mul p17
  have p72 := p71.mul p54
  have p73 := p72.scale 400000000
  have p74 := p73.lift 4
  have p75 := p67.sub p74 (by decide +kernel)
  refine p75.yes (m:=32) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Fare where
  gS : ℕ
  gB : ℕ
  gM : ℕ
  gH : ℕ
  gY : ℕ
  gW : ℕ
  gV : ℕ

structure Move where
  rJ : ℕ
  rP : ℕ
  rO : ℕ
  rT : ℕ
  rX : ℕ
  rY : ℕ
  rI : ℕ

def Move.read (i : ℕ) : Move :=
  ⟨Bits.field20 i 0, Bits.field20 i 1, Bits.field20 i 2, Bits.field20 i 3,
   Bits.field20 i 4, Bits.field20 i 5, Bits.field20 i 6⟩

def Fare.accept (p : Fare) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 100000 ∧ m.rO ≤ 100000 ∧
    m.rX ≤ 100000 ∧ m.rY ≤ 100000) &&
    cash0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    cash1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    cash2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    cash3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    cash4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B

def height (T : ℝ) := 1.044-1.625*T
def lever (T : ℝ) := 7.44-6.39*T-2.7*T*T-6.5*T*T*T
def short (z T : ℝ) := height T-z*lever T
def fee (δ z T : ℝ) := δ*(1.78+12*z+0.81*T)
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 100000 B y) (t : p.accept pick B i = true) :
    p.goal (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,zero_add,half]
  · exact cash0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact cash1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact cash2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact cash3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact cash4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4

structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,100000)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0 s b m M Y w v

lemma Page.good (p : Page) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
  let r := p.fare
  refine ⟨cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  have d : Inside 100000 (extend B) ![y 0,y 1,y 2,y 3,f] := by
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    norm_num [extend]
    constructor <;> linarith
  exact Tree.good (P:=fun x => r.goal (x 0) (x 1) (x 2) (x 3) (x 4)) (r.sound p.pick) p.tree d t

def run (ps : ℕ → Page) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run B) B

def Covers (B : Block 4) :=
  ∀ y, Inside 100000 B y → Ready (y 0) (y 1) (y 2) (y 3)

lemma cover (ps : ℕ → Page) (t : Tree 4) (B : Block 4)
    (z : run ps t B = true) : Covers B :=
  fun _ h => Tree.good (P:=fun x => Ready (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good x b h) t h z

lemma Covers.join {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers (Tree.lower B i m)) (r : Covers (Tree.upper B i m)) : Covers B := by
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



def wave1Page0 : Page :=
  ⟨⟨84594,0,6990,17,12452,21947,1524⟩,Move.read,
  (Bits.readTree 5 0x7b9186260056a18626000000c0000010cfc61a800000061a8000000001f80493e17dd20b5f981c9c0b5f98000007261870538004e070538008304000004461c25a9c0000025a9c0abbc280000025414079920000007992004441de0000013ccc03aec0000001b030000000085000c355013200186a501db0030d45026b0061a8502fa00c3505)⟩

def wave1List : ℕ → Page := fun _ => wave1Page0

def wave1Tree : Tree 4 :=
  (.leaf 0)

theorem wave1 : Covers ![(1428,2174),(210000,400100),(5000,7800),(0,62000)] :=
  cover wave1List wave1Tree _ (by decide +kernel)



def wave0LPage0 : Page :=
  ⟨⟨79202,0,12900,46,0,12383,626⟩,Move.read,
  (Bits.readTree 5 0x1af861a7c61a8061a7c0000022c80bef98c3500bef9800000003180927c2c200000139242b58e30d402b58e0000017c000002e810448f800980448e0000002d4000003934c3303c000003303c00000002100124f96ac00000210ec1156200000115620000018580000091630258000000025800000007480000014724033c4000000153b0000000087000c355013900186a501ea0030d4503490061a8503f700c3505)⟩


def wave0LPage1 : Page :=
  ⟨⟨84251,189,10654,344,0,16409,1710⟩,Move.read,
  (Bits.readTree 4 0xc3500144d8c350000000c350000000780000026ac0c350000000c350000000004000927c2f0d784a428ae498003f0ae49800000500776057f40b73f000210b73e000000004000493e2e941d1ca2722c000002722c000001861a80431fc3ae3c000003ae3c00000001fc0124f970d40255e013ebc0000013ebc00000186a014e04034730000002d27000000007900186a5011e0030d4502670061a8503b700c3505)⟩


def wave0LPage2 : Page :=
  ⟨⟨56350,18815,57049,4545,0,8368,5053⟩,Move.read,
  (Bits.readTree 9 0x49d186a000000186a00000008dba007f78c350000000c350000000003c80b71b2cc6f806bc061a800000061a8000000001e405573164128096f030d400000030d4000000000f20249f0b9c13bc208ad5161970000416197000000ad44e60437cdc5a21c000005a21c00000002180249f165c8b5df8727e8ad78800000ad7880000055f17c140eef912fd10000012fd10000000087005573581a309e81f5b621d360000421d3600000192461a80412fc3d4bc000003d4bc000000021c010c8d7360c3500887f86b3a8000006b3a8000006a6186a011c060bb93000000bb9300000000870036ee5013a003d09502a000493e5df030d4024d26144be00000144be00000100030c4a261a60ced0000000ced0000000011000493eb4b0303a0293ba0a048000000a04800000101818216090027ac00018027ac000000c498c0048b35980a800000000a800000006083c59e44036bc000c8036bc00000314c305ae2d12a00a800000000a8000000184a1840e1691d00199000000010a00000000890000c35013e000186501e300030d5029800061a50345000c35503f900186a505600030d4509920061a850af500c3505)⟩


def wave0LPage3 : Page :=
  ⟨⟨72193,1484,5897,7275,0,8899,4793⟩,Move.read,
  (Bits.readTree 7 0x1215806b8061a800000061a8000000316c0eccc61a800000061a8000000001d005573162600000029078c350000000c350000000004380927c2d46007e707db617aad0000017aad000000815000000c96b1746b000001746b000000008800927c5b7b17c9e0f3191139c000001139c000000e32186a01132b0ea8f000000ea8f00000088c8c35008c65068e400000068e40000004a3461a804861c308940000030894000000022400dbb9404f800f425407c80124f968a030d40246721803c000001803c00000167e186a0134be09d090000009d090000000089002ab95cbc8c35009ee783d0a0000003d0a000000004480124faee3061a80536701247000000124700000023d2186a015dc70245700000024570000008eac619e459f3004ca40000004ca40000025a4186a0172e00090300000004a6000000008a00030d5014000061a501f6000c35502ab00186a504ca0030d45079c0061a85090300c3505)⟩


def wave0LPage4 : Page :=
  ⟨⟨80693,0,8531,929,0,17147,2298⟩,Move.read,
  (Bits.readTree 5 0x4f2a30d400000030d40000001ac0000011b4461a800000061a80000000020c0493e17000000489e0aa230004e8aa2300000071000000ad8216ab9055c416ab9000000008300927c5b8000001c5b0257900000025790000001480000085f6071080000007108000000004100249f2cab6024d840000024d84000002771005ece0000005ece000001428701f4c00000012330000000065000c35500f600186a501870030d4502e40061a85043e00c3505)⟩


def wave0LPage5 : Page :=
  ⟨⟨73252,126,5867,9263,0,7139,4929⟩,Move.read,
  (Bits.readTree 5 0x1919186a000000186a000000094a0aac83014a0b6923014a00000000e60249f0b1ba000001591229ca606cd429ca6000001d8e30d4021ffc1e988000001e988000001bdb186a01383108a4b0000008a4b000000ac5c61a80552cc10d780000010d78000002cc9186a01613702592000000143a000000008a000c355014000186a501f50030d4502a90061a85035d00c3505)⟩

def wave0LList : ℕ → Page :=
  Bits.lookupD (wave0LPage5)
    [wave0LPage0,
     wave0LPage1,
     wave0LPage2,
     wave0LPage3,
     wave0LPage4]

def wave0LTree : Tree 4 :=
  (Bits.readTree 4 0xa100001c00bc48f080001800791920000a005e24600d2007918800010025e43)

theorem wave0L : Covers ![(1428,2174),(135000,210000),(5000,14400),(0,31000)] :=
  cover wave0LList wave0LTree _ (by decide +kernel)


def wave0RPage0 : Page :=
  ⟨⟨79666,0,7924,165,0,24400,1671⟩,Move.read,
  (Bits.readTree 7 0x596061a800000061a8000000392417d950004a17d95000000c000000395c186a000000186a0000000008000f4245010e0124f85d0000005d0b1759a1866c1759a000000d000000982514ea4185a614ea4000000f000000a06515396186a0153960000000080007a125012c00927c5880000059508a70a0ba060a70a00000048000002e1844e2a83221c4e2a800000260000017d80245880f5e8245880000000102009eb0a025c00aae6b4000000c60e10c4e04f8a10c4e000000a00000066cc07ac081a3107ac08000000040802191ad40000034d94373c406b30373c4000002a000001b37817fc600f2217fc60000000102006ddca025c007a12a051000927cb5000000ec1109adc00ec209adc000000b8000007d7d839ae002a1039ae000000004080124faec000004332c1127000000112700000023000001181702ab600000026d100000093cb807940044e00794000000690000012a3e00ea700000004ef000000008300030d5011400061a501c2000c355026f00186a503c90030d4508840061a850a8800c3505)⟩


def wave0RPage1 : Page :=
  ⟨⟨73106,0,5307,6666,0,19903,4140⟩,Move.read,
  (Bits.readTree 7 0xe408c2f5800888c2f58000005a00000016930c350000000c350000000004200aae62c370000003c06186a000000186a000000000870124f85bd8000000ce583008830d40300880000017e800000587c097b780000097b78000004188000005e048a5d1000000a5d10000000044003d092809d00493e2ccb0000006f6c0915280000091528000005390000007b3887ded0000007ded0000000044002ab9ade48000008347073d580000073d580000064b800000883406b308000006b308000000044002191aeca0000008ca806236000000623600000076c8000009067058e200000058e20000000044001b772809e001e84a815200249f2c1b8000004a448247300000024730000002a8e00000269740cece000000cece000000011200493ebef00000014202047710000003fc000000088ac0000053f6c0904c000000904c000003bc00000574780484c000040484c00000241500000166ae007e00000000380000000008a00030d5013a00061a501f0000c35502a500186a5040f0030d4508470061a850a6000c3505)⟩

def wave0RList : ℕ → Page :=
  Bits.lookupD (wave0RPage1)
    [wave0RPage0]

def wave0RTree : Tree 4 :=
  (Bits.readTree 1 0x2000010025e43)

theorem wave0R : Covers ![(1428,2174),(135000,210000),(5000,14400),(31000,62000)] :=
  cover wave0RList wave0RTree _ (by decide +kernel)

theorem wave0 : Covers ![(1428,2174),(135000,210000),(5000,14400),(0,62000)] := by
  refine Covers.join 3 31000 ?_ ?_
  · rw [show Tree.lower ![(1428,2174),(135000,210000),(5000,14400),(0,62000)] 3 31000 = ![(1428,2174),(135000,210000),(5000,14400),(0,31000)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(1428,2174),(135000,210000),(5000,14400),(0,62000)] 3 31000 = ![(1428,2174),(135000,210000),(5000,14400),(31000,62000)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R



def tilt (B : Block 1) : Bool :=
  let b := 119
  let a0 := Pack.const 46
  let a1 := Pack.const 261
  let a2 := Pack.const 13
  let a3 := Pack.aff b 1 (B 0).1 (B 0).2
  let a4 := a2.times a3
  let a5 := a1.times (Pack.const 3200)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.minus a4
  let a8 := a0.times a7
  let a9 := Pack.const 186
  let a10 := Pack.const 639
  let a11 := a10.times a3
  let a12 := a9.times (Pack.const 400000)
  let a13 := a12.times (Pack.aff b 1 1 1)
  let a14 := a13.minus a11
  let a15 := Pack.const 27
  let a16 := a15.times a3
  let a17 := a16.times a3
  let a18 := a14.times (Pack.const 10000)
  let a19 := a18.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a17
  let a21 := Pack.const 13
  let a22 := a21.times a3
  let a23 := a22.times a3
  let a24 := a23.times a3
  let a25 := a20.times (Pack.const 20000)
  let a26 := a25.times (Pack.aff b 1 1 1)
  let a27 := a26.minus a24
  let a28 := a8.times (Pack.const 2500000000)
  let a29 := a28.times (Pack.aff b 1 1 1)
  let a30 := a29.times (Pack.aff b 1 1 1)
  let a31 := a30.plus a27
  let a32 := a3.times (Pack.const 20000000000)
  let a33 := a32.times (Pack.aff b 1 1 1)
  let a34 := a33.times (Pack.aff b 1 1 1)
  let a35 := a27.plus a34
  let a36 := a35.times a35
  let a37 := a31.times (Pack.const 2000000000000000)
  let a38 := a37.times (Pack.aff b 1 1 1)
  let a39 := a38.times (Pack.aff b 1 1 1)
  let a40 := a39.times (Pack.aff b 1 1 1)
  let a41 := a40.minus a36
  Pack.pass b 7 a41

lemma tilt_ok : Proves 1 100000 tilt (fun u => 0 ≤ 46*(height (u 0))+lever (u 0)-(lever (u 0)+u 0)*(lever (u 0)+u 0)) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 119
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 46 1 46 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p3 := hr 0
  have p4 := p2.mul p3
  have p5 := p1.scale 3200
  have p6 := p5.lift 0
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := p0.mul p7
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p11 := p10.mul p3
  have p12 := p9.scale 400000
  have p13 := p12.lift 0
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p16 := p15.mul p3
  have p17 := p16.mul p3
  have p18 := p14.scale 10000
  have p19 := p18.lift 0
  have p20 := p19.sub p17 (by decide +kernel)
  have p21 := Cert.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p22 := p21.mul p3
  have p23 := p22.mul p3
  have p24 := p23.mul p3
  have p25 := p20.scale 20000
  have p26 := p25.lift 0
  have p27 := p26.sub p24 (by decide +kernel)
  have p28 := p8.scale 2500000000
  have p29 := p28.lift 0
  have p30 := p29.lift 0
  have p31 := p30.add p27 (by decide +kernel)
  have p32 := p3.scale 20000000000
  have p33 := p32.lift 0
  have p34 := p33.lift 0
  have p35 := p27.add p34 (by decide +kernel)
  have p36 := p35.mul p35
  have p37 := p31.scale 2000000000000000
  have p38 := p37.lift 0
  have p39 := p38.lift 0
  have p40 := p39.lift 0
  have p41 := p40.sub p36 (by decide +kernel)
  refine p41.yes (m:=7) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def angles : Tree 1 := (.leaf 0)
lemma tilt_good : angles.run (fun B _ => tilt B) ![(0,62000)] = true := by decide +kernel

lemma lever_good {T : ℝ} (nt : 0 ≤ T) (ut : T ≤ 0.62) :
    0 ≤ 46*(height T)+lever T-(lever T+T)*(lever T+T) := by
  have h : Inside 100000 ![(0,62000)] ![T] := by
    intro i
    fin_cases i
    norm_num
    constructor <;> linarith
  simpa using Tree.good (P:=fun u => 0 ≤ 46*(height (u 0))+lever (u 0)-(lever (u 0)+u 0)*(lever (u 0)+u 0))
    (fun u B _ => tilt_ok u B) angles h tilt_good


variable {A H m T z a : ℝ}

lemma range (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) : z ≤ 0.144 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.range]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,d] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.9) h.nd.le, d,
    mul_lt_mul_of_pos_left x h.pz,x]

lemma high (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) :
    H+m*z ≤ height T := by
  unfold height
  linarith only [h.av,d,h.safe]

lemma low (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) :
    H ≤ short z T := by
  unfold short
  rcases le_total (lever T) m with l|l
  · linarith only [high h d,mul_le_mul_of_nonneg_right l h.pz.le]
  have p : 0 ≤ (m+T)^2-m := nonneg_of_mul_nonneg_right
    ((add_nonneg h.nh (mul_nonneg h.pm.le h.pz.le)).trans h.pal) h.nd
  have k : 0 ≤ m-1+2.31*T := by linarith only [h.bm,h.nt]
  have b : 46*z ≤ m+lever T+2*T-1 := by
    linarith only [h.small,mul_le_mul_of_nonneg_right d k,l,h.bm,h.ut]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr l),
    lever_good h.nt h.ut,mul_le_mul_of_nonneg_right d p,h.pal]

end Bay.Reef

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

namespace Bay.Reef
open Bits

def wave2LLLLPage0 : Page :=
  ⟨⟨0xf2a2,0x2b41,0x93e4,0,0x874,0x6d76,0x7dd⟩,Move.read,
  (Bits.readTree 6 0xc2928c3500c292800000480640a8145c7f0000005c7f000000001e40493e1675a81117a2ddc630d402ddc605470161620e9da0e7b8000000e7b802eff0cc30d40228b6105a600000105a60000019461a804b3a412640000001264000000309022763005570000000557000000186a014969012c50000000b57000000007900061a5011e000c35501cd00186a5027c0030d4503210061a8503c600c3505)⟩

def wave2LLLLList : ℕ → Page := fun _ => wave2LLLLPage0

def wave2LLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x24b8),(0,0x3c8c)] :=
  cover wave2LLLLList wave2LLLLTree _ (by decide +kernel)


def wave2LLLRLPage0 : Page :=
  ⟨⟨0x6560,0xd64f,0x2b23a,595,0,0x5986,0x972⟩,Move.read,
  (Bits.readTree 4 0x2729005e0c61a800000061a800000021d444074b82ec74000702ec6400000000fa0249f0b17db205c0a124a3000001249b000000d86160c3b3bc2ef7c005702e7e800000304612ec4e6f01c14c005d01c14c00000327186a01537c0208e000000208e000000008600186a501360030d4501e40061a85028d00c3505)⟩


def wave2LLLRLPage1 : Page :=
  ⟨⟨0x13554,0x1d78,0x7970,0,0xfd2,0x63fc,0x77b⟩,Move.read,
  (Bits.readTree 5 0x20e5e04f1430d400000030d400000011b9d04de2186a000000186a000000000790124f859fa8049688c0c50b3620c0c5022dd862307e01d288234d000000234d0000001d8c350080e6080f680000080f6800000004100249f2e461a80488fc27a6c0000027a6c000003430d4025606089a600000089a600000186a0137b1029420000001b620000000079000c355012600186a501d30030d45032f0061a8503d400c3505)⟩


def wave2LLLRLPage2 : Page :=
  ⟨⟨0x138ca,0x2430,0x9d5f,0x8fb,1,0x5dab,0x778⟩,Move.read,
  (Bits.readTree 4 0x435780c0bc61a800000061a800000037e266040b02030d400000030d40000000010a0249f0b8107a74862620c350000000c350017348709152150fc1e186a000000186a002be009fd17c6e10d0d0f125000000f125000000008800493e5f161846c11aba0970b000000970b000000f3f186a01342d03fc90000002eed000000008800186a5013c0030d4502a30061a85035500c3505)⟩


def wave2LLLRLPage3 : Page :=
  ⟨⟨0x7234,0xd779,0x2e9ad,385,0,0x6f21,0x86f⟩,Move.read,
  (Bits.readTree 5 0xd17000000186a000000186a0000000ad64000000c1768c3500c176800000003c80927c2d87e0235405cf00237c45cf000fa0037a2face1fde81bf62000001bf62000001380619c444f1c1f5f0000001f5f00000026b061a804b90410ae80000010ae800000333186a014ab6011eb00000011eb0000000086000c355013a00186a501ed0030d45029e0061a85034300c3505)⟩


def wave2LLLRLPage4 : Page :=
  ⟨⟨0x9d6c,0xa1c3,0x26719,0x126c,0,0x6636,0x1518⟩,Move.read,
  (Bits.readTree 6 0x1d7b00000030d400000030d40000001599300000186a000000186a000000000790155cc5d6c543200be3861a800000061a8000000002180493e16a314a450cf6c186a000000186a005c4d0c942eca41f0dc2902000000290200764011fa30b68209001bb1c000001bb1c000000011000927cb80c30d4024164136640000013664000001e6c30d402587c0e54c000000e54c000000011000493eb0231864613a7704b9a0000004b9a000000ea830d40290a4065c600000065c60000016de186a014abb00a3b000000087c000000008900061a5013c000c35501f100186a503590030d4504c00061a85057200c3505)⟩


def wave2LLLRLPage5 : Page :=
  ⟨⟨0x91b7,0xafbf,0x2066c,0xdbf,0,0x6804,0x140d⟩,Move.read,
  (Bits.readTree 5 0x3cce00000061a800000061a8000000247145f4024fe186a000000186a000000000860124f85980a13506aaa0c350000000c3500300804c71757c0e33d147fe00000147fe0355d0c3830be81dd861bd900001c1bd90000000010e00927cb23030c50226ac1011e000001011e00000174a30d40254680a606000080a6060000014d1186a01404b017d100000011470000000089000c355013d00186a501f10030d4503570061a85040800c3505)⟩

def wave2LLLRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRLPage5)
    [wave2LLLRLPage0,
     wave2LLLRLPage1,
     wave2LLLRLPage2,
     wave2LLLRLPage3,
     wave2LLLRLPage4]

def wave2LLLRLTree : Tree 4 :=
  (Bits.readTree 5 0xa100001c001c24700006002d6948000180e4488a0000a004fb060001001e464)

theorem wave2LLLRL : Covers ![(0x594,0x87e),(0x33450,0x3edf5),(0x24b8,0x2af8),(0,0x3c8c)] :=
  cover wave2LLLRLList wave2LLLRLTree _ (by decide +kernel)


def wave2LLLRRLPage0 : Page :=
  ⟨⟨0x4007,0xff08,0x314db,285,0x4c2,0x883b,0x9f7⟩,Move.read,
  (Bits.readTree 4 0x1074209d4230d400000030d400000010d62010de17ae60692117ad500000000790124f85b9be01d56099d580941899cd806bf0480c0ce07ef106d39002a006d3080edf0680619b4497f81e6f0006b41e6f0014bc21c1869813270020b600057020b6000000008600186a501370030d4501e70061a85028c00c3505)⟩

def wave2LLLRRLList : ℕ → Page := fun _ => wave2LLLRRLPage0

def wave2LLLRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLRRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x1e46)] :=
  cover wave2LLLRRLList wave2LLLRRLTree _ (by decide +kernel)


def wave2LLLRRRLPage0 : Page :=
  ⟨⟨0xbdaf,0x6517,0x15f3f,0,610,0x78b5,0xa11⟩,Move.read,
  (Bits.readTree 9 0xc3460c3500c34600000050e1406e245a1c4000005a19000000001e40493e16aef80dee62fec230d402fec20935416dc40ca87169ab00000169ab04e200baad874790c076800000c07684e2004c181e11039414fa20000014fa20a28f00083003d095012800493e5d430d40226e016bdc0000016bdc0000213061a8046e5c28e040000028e0400000200c35008f4004b498000004b4980000000418013d62809900155cada30d402444011acc0000011acc00000130c350091b8043a200000043a2000000004100118c2c030d4024930102380000010238000001b186a01256507a940000007a94000000008100200a5012f0021915d186a01276d076f100000076f1000000c186a0127930737100000073710000000080001dc0580c3500938a8372580000037258000000040800e7ead0c350093ff8344a000000344a0000007186a0128bc0633e000000633e000000007f0019f05012b001b7750330001e84505e700249f59c61a80499fc161a000000161a00000035186a0126c404c760000004c76000000008200155c5d430d40249e6075920000007592000000010600249eb857512a43023af00000023af000000c2b3895d60090f000000090f000000616e84aaa401d080000001d080000030a88258d4009260000000926000001858712daa0004c000000003f00000000790000c35011e000186501c300030d5026800061a5030d000c355051800186a50d380030d450f310061a850fd600c3505)⟩


def wave2LLLRRRLPage1 : Page :=
  ⟨⟨0x527b,0xe278,0x2f2b5,0,0,0x8b0a,0xa51⟩,Move.read,
  (Bits.readTree 5 0x327a000000c350000000c3500000006e08800000c350000000c35001e728003c00927c2dd2e4176f851f8c61a8051f8c1e6382f678194a81a5cc000001a5cc0bee41161850c10996072ba00000072ba0000009fc61a8049b04137d800000137d800000230186a01357700f3f0000000f3f0000000086000c355013800186a501e90030d45028e0061a85033300c3505)⟩


def wave2LLLRRRLPage2 : Page :=
  ⟨⟨0x6739,0xc880,0x2e0e1,27,609,0x9196,0xb5f⟩,Move.read,
  (Bits.readTree 6 0x3d28800000c350000000c3500000007a5f000000c350000000c350021a08003c00927c2dad1006e4c56a641092056a640753c2e212084a82f49630d402f4960e958000f20124f8b85fa542d7b8394a8003b03948800018302d61bd9830d400000030d401e566000f200927cb1c30d4021324138320000013832024c611630d40232640ccde000000ccde000000010800493eb1030d4024d3407f860000007f8600000141861d12cf4021b50000b021b3000000a6186a0138eb009480000000859000000008400061a50131000c35501e100186a503410030d4504910061a8505db00c3505)⟩


def wave2LLLRRRLPage3 : Page :=
  ⟨⟨0x44ab,0xf996,0x2d330,505,761,0x9578,0xe60⟩,Move.read,
  (Bits.readTree 5 0x6126800000c350000000c350000000404300000061a800000061a8011a10001e40493e1681ca0000030b3430d4030b3409c4010b6ff82c6f8a1a5000010a1a501b5d8003f00493e2defac2e0203c988000343c900000002bc607b8381bc31f740002031f080002c002100124f97d230a92208860e8d4000000e8d4000001f28c350095ed0288a000008288a0000005b7186a014707013bf00000010860000000087000c355013900186a501ea0030d45033f0061a85048e00c3505)⟩

def wave2LLLRRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRRRLPage3)
    [wave2LLLRRRLPage0,
     wave2LLLRRRLPage1,
     wave2LLLRRRLPage2]

def wave2LLLRRRLTree : Tree 4 :=
  (Bits.readTree 3 0x30800018001c2460000a005ad280001044ac72)

theorem wave2LLLRRRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x1e46,0x3c8c)] :=
  cover wave2LLLRRRLList wave2LLLRRRLTree _ (by decide +kernel)


def wave2LLLRRRRLPage0 : Page :=
  ⟨⟨0x594b,0xdc3e,0x2e5ad,0x7ee,10,0x7dff,0x1151⟩,Move.read,
  (Bits.readTree 5 0x4c360257e8c350000000c35000000050b980c54861a800000061a8000000001e40493e16ab96191242d2ee000002d2ee09c46129173c80e984123bd0000d123bd03e670da46087c3ec1831abc0000031abc00000002180124f96b68c3278848e84c7a0000004c7a0000006d11869f12025080b600007080b6000000008700249f5a321866711b3803cc80000003cc8000000a0b186a013a2d00eb00000000eb00000000088000c355013c00186a502a20030d4504050061a8504aa00c3505)⟩


def wave2LLLRRRRLPage1 : Page :=
  ⟨⟨0x7dab,0xbad5,0x2b93f,0x1627,200,0x72e2,0x1d3e⟩,Move.read,
  (Bits.readTree 7 0x30d400000030d400000010c9600000186a000000186a000000000790155cc581a2a27402bba30d400000030d40000000010e0249f0b890a92c855a00c273000000c27303c0004a7171a40f97316a5e0000016a5e0784708091811c0ec6314d170000014d170895308ad186a0102f7127df00000127df0958e00088003d095013c00493e5946186a01195d0a250000000a250000000a2f186a011e5b08ce20000008ce20000000088002ab95b7d186a012283079440000007944000000d59186a01265e065d100000065d10000000088001e845013c00249f5a041865812e2804ff30000004ff30000009d60c2ee0992601d388000001d388000000044800927aeeb8614644de0407e080000007e08000003d4a3084c2872201fb40000001fb40000019f1184a6146700046700000003e7000000008900030d5013e00061a501f3000c355035c00186a5062c0030d4508470061a8508f900c3505)⟩


def wave2LLLRRRRLPage2 : Page :=
  ⟨⟨0x63ae,0xd2fe,0x267c1,0x1438,0,0x7002,0x1e3b⟩,Move.read,
  (Bits.readTree 6 0xc350000000c350000000770e000000c350000000c350000000003c00aae62d1dcc0454061a800000061a8000000001e40493e172451b9c3c22460f600000060f601c7682ad0bc6f067450a803800000a80382685061a783ff043d14c000003ce78000003938c35008189872980000007298016fd00043801e84a809600249f2c158c350088c28490d800000490d8000004ef8c35008f8d035150000003515000000004400124fae8d1868e1409e047ea00000047ea000000e8c30d40289f804fee0000004fee0000019fb186a014968009a100000007a3000000008900061a5013c000c35501ef00186a503570030d4505620061a85061200c3505)⟩

def wave2LLLRRRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRRRRLPage2)
    [wave2LLLRRRRLPage0,
     wave2LLLRRRRLPage1]

def wave2LLLRRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a000e1220001002d694)

theorem wave2LLLRRRRL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x1e46,0x3c8c)] :=
  cover wave2LLLRRRRLList wave2LLLRRRRLTree _ (by decide +kernel)


def wave2LLLRRRRRLPage0 : Page :=
  ⟨⟨0x1f78,0x11235,0x39ed5,0xbe1,508,0x87ed,0x19ee⟩,Move.read,
  (Bits.readTree 6 0x1690e0000030d400000030d4000000137f900000186a000000186a000000000790124f85ad9b800000c350000000c35004e2005eb3c3c5f43710c000003710c1aa203aa30be41f6060dd2e000000dd2e000001078c343898b50240f800040240f80000044630d32276ca0458c000040458c000001869f14af300bfd0000000bfd000000007900061a5012b000c35501dd00186a5028e0030d4503330061a8503d800c3505)⟩

def wave2LLLRRRRRLList : ℕ → Page := fun _ => wave2LLLRRRRRLPage0

def wave2LLLRRRRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLRRRRRL : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x2d69)] :=
  cover wave2LLLRRRRRLList wave2LLLRRRRRLTree _ (by decide +kernel)


def wave2LLLRRRRRRLPage0 : Page :=
  ⟨⟨0x6160,0xd1ed,0x306a0,0xb28,538,0x8f8a,0x1512⟩,Move.read,
  (Bits.readTree 7 0xee7600000186a000000186a0000000a3bd815570c350000000c350009560003c80927c2d43e43f32c5a93c000005a93c14508358176850dbf812c000000612bfd04bfa0ade2fdd41d25c231ba00000231ba0c2e01ab06141c3e88046b140000046b142031c0021c00f425404e80124f97a58c2ed084d20512b800038512b8000e043b8c35008bd2847d680000047d6800000004400155cacd78c35008db103bf60000003bf60000005c30c35008ea70307f800000307f8000000044000f422809e00124faf3c8c35008e8a024fd00000024fd00000047dc61748498800cce0000000cce0000000022400493d692a30a42263da03d220000003d22000001494184fb137f300f660000000f66000000f1b185851386f0041600000003cc000000008800030d5013d00061a501f2000c355035b00186a5062a0030d4508420061a8508e700c3505)⟩


def wave2LLLRRRRRRLPage1 : Page :=
  ⟨⟨0x58a0,0xd720,0x31696,0xf83,0x4a2,0x912d,0x1a51⟩,Move.read,
  (Bits.readTree 8 0x1d7b40000030d400000030d400000014a1600000186a000000186a0046bf000790124f85cc14fba0dd4f17349000001734905fa90d945d8743cffc49e5c0004c49e5c116702f08c240072b5865868001a065860002207261837f101800f9b5000000f9b506dc000087003d095013a00493e589c186a0110230eafe000000eafe08bf40974186a0116fd0978c000000978c02dc900088002ab95a43186a0121e6076500000007650000000b0c186a0123eb06b860000006b8600000000880021915c79186a01209105c000000005c000000000088001e84501f000249f5f8c186a0121650478d000000478d000000a078c332892d70199900000019990000000044800927ae424616384ce740762c000000762c00000320830b3626fd001de20000001de20000014616444e2a402530000000253000000234918683138cb01b6a0000000000000000008a0001865013500030d501ea00061a5029f000c355040800186a5078c0030d4509a40061a850a5400c3505)⟩


def wave2LLLRRRRRRLPage2 : Page :=
  ⟨⟨0x61bc,0xd037,0x305ac,0x156c,303,0x912b,0x1d98⟩,Move.read,
  (Bits.readTree 7 0xf4fe00000186a000000186a0000000a6e7000000c350000000c3500258c0003c80927c2f9c2ae201644a30d060000030d060cf2610442ee741c6e22934000004293400c7341718302a21d28a277840000027784105ea19e230b60202b022b2c0000022b2c122be00110007a12a027800927cbda230d4022eb215ab40000015ab4056621065186a011fde08e480000008e48005ba08b68c350090f403fd70000003fd700000000448013d62809f00155cacbc861a80482d01bee8000001bee8000002d8630d40241c00b636000000b6360000000112003d08a027c00493ebc37186a0122e20484c000000484c000000fde8c2aa099cf818d680000018d68000000044800927afc4c615a84e028076fc00000076fc00000306430b3a275b401f380000001f38000001987185a113f7c0040200000003bb000000008900030d5013e00061a501f3000c355035d00186a506e50030d4509010061a8509b300c3505)⟩


def wave2LLLRRRRRRLPage3 : Page :=
  ⟨⟨0x4927,0xd5c7,0x30fa9,0x1477,312,0x8449,0x21f3⟩,Move.read,
  (Bits.readTree 8 0x9d0807e4c186a000000186a0000000a027009aa8c350000000c350027100003c80927c2c742a6bc1445c2d634000002d6340dac018f8ba2507d01892d880000092d882a8186f1180230e66a1110e000001110e05f580ee2309341ff4222fea0000022fea131c80010e007a12a027400927cb0da30d40223361b2c0000001b2c01028812a230d4022d4a0fe62000000fe620000000110005572b45230d4023efc0df7e000000df7e00000159430d40245620cc42000000cc420000000110004322b81e30d402413e0aeb6000000aeb60000000110003d08a03e000493ebc6a30d4024ee808c0c0000008c0c00000132b186a01268c02fcb0000002fcb000000008900124f5df28c342094ed00d9b0000000d9b0000007644618584dc700370000000037000000030c6827a7e0130600000013060000017801864c13b47001c400000001ad00000000890001865012e00030d501e300061a50298000c355040100186a507850030d45099d0061a850a4f00c3505)⟩

def wave2LLLRRRRRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRRRRRRLPage3)
    [wave2LLLRRRRRRLPage0,
     wave2LLLRRRRRRLPage1,
     wave2LLLRRRRRRLPage2]

def wave2LLLRRRRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x3080001811e4c0a00001047930200320029683)

theorem wave2LLLRRRRRRL : Covers ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] :=
  cover wave2LLLRRRRRRLList wave2LLLRRRRRRLTree _ (by decide +kernel)


def wave2LLLRRRRRRRPage0 : Page :=
  ⟨⟨0x3a52,0xf59f,0x2c01c,0xdbe,0x851,0x8b13,0x1cee⟩,Move.read,
  (Bits.readTree 7 0x6133000000c350000000c350000000507340000061a800000061a80006a8001e40493e16ad3c169942d8d8000002d8d809c40117f240bbdf0fe93000170fe4e0000008545fd0c3e978384c000000384c013168002180124f960f8c35008185848de00000048de0000004f9186a010ffc062990000006299000000008700249f5be230d4024c0e0796c000000796c00000131830d4026fae03d7a0000003d7a0000012a30d1e297fe01ed20000001ed2000001350186a014dd20043a000000038e000000008900030d5013900061a501ed000c35502a000186a504060030d4505610061a85060600c3505)⟩

def wave2LLLRRRRRRRList : ℕ → Page := fun _ => wave2LLLRRRRRRRPage0

def wave2LLLRRRRRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLRRRRRRR : Covers ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] :=
  cover wave2LLLRRRRRRRList wave2LLLRRRRRRRTree _ (by decide +kernel)

theorem wave2LLLRRRRRR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] 0 0x709 = ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] 0 0x709 = ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRRR

theorem wave2LLLRRRRR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 3 0x2d69 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 3 0x2d69 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x2d69)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 3 0x2d69 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRR

theorem wave2LLLRRRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 1 0x44ac7 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 1 0x44ac7 = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 1 0x44ac7 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRR

theorem wave2LLLRRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 2 0x27d8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] 2 0x27d8 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] 2 0x27d8 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRR

theorem wave2LLLRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 3 0x1e46 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x1e46)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRR

theorem wave2LLLR : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 1 0x3edf5 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 1 0x3edf5 = ![(0x594,0x87e),(0x33450,0x3edf5),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 1 0x3edf5 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRR

theorem wave2LLL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 2 0x24b8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x3c8c)] 2 0x24b8 = ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x24b8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x3c8c)] 2 0x24b8 = ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLR


def wave2LLRLPage0 : Page :=
  ⟨⟨0x14a32,493,0,0,0x33c1,0x7158,0x808⟩,Move.read,
  (Bits.readTree 6 0x61a800996461a800000061a800000034da81336861a800000061a8000000001e00493e1650000004bf50b8c68c3500b8c68025904c000001cd44224b000000224b005b7e1e0c35008cba84d288000004d2880730861a804bd98141ec00000141ec0000030d4026b06061ee00000061ee00000186a0142840208b0000000fde000000007900061a5011e000c35501c300186a502710030d45031f0061a8503ce00c3505)⟩

def wave2LLRLList : ℕ → Page := fun _ => wave2LLRLPage0

def wave2LLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x24b8),(0x3c8c,0x7918)] :=
  cover wave2LLRLList wave2LLRLTree _ (by decide +kernel)


def wave2LLRRLPage0 : Page :=
  ⟨⟨0x162a8,110,0x19a5,2,0x1284,0x69a8,0x74c⟩,Move.read,
  (Bits.readTree 4 0x5f4230d400000030d400000010c000001520061a800000061a80000000020c0493e1703dc1281e2d844000002d844000001068a10c401154c100000154c1000000007d00927c5b230cce1b3c42c0fe000002c0fe06d681b000001054f1008700000100870409d0008100493e5e30d4024a8a13ec40000013ec400000186a013d6a0475b00000032c5000000007900186a501240030d4502800061a8503ce00c3505)⟩


def wave2LLRRLPage1 : Page :=
  ⟨⟨0x12c40,0x12e6,0x42b3,0x198e,0x1412,0x5a29,0x15b4⟩,Move.read,
  (Bits.readTree 8 0x1c5dc066d230d400000030d400000010c4d04b77186a000000186a0000000de61f6480ca2030d400000030d40000000010e01e848a02580249f0b6b01b40831b7461a800000061a8009fd8288c3cd303b9206176800000617681f204354057cf0401cc5f4a8000005f4a81edb43d6c61a804336c4fec8000004fec816dcc202630d4022f201f170000001f17003d5610b3186a011ae00e471000000e4710145f08920c35008dc1069530000006953005720004480192d2809f0019f0a80f9801b7728153801e84a81ad80249f2c66061a804712c30790000003079000000240e30d4023b161786a000001786a0000000112005e9ab28d186a011e430b34c000000b34c0000000089002dc659dd0c35008fc1050a180000050a1800000004480155cada9461a80489142255c000002255c00000357230a32249c20e184000000e1840000000112003d08a027c00493ebf5e1799c12d2004761000000476100000089d851d9451c6c0954000000095400000023bd146ca1540d016f60000000c46000000008a00061a50140000c35501f500186a506330030d450a6e0061a850b2100c3505)⟩


def wave2LLRRLPage2 : Page :=
  ⟨⟨0x13159,0,0x129e,0x2558,774,0x5c9d,0x18cd⟩,Move.read,
  (Bits.readTree 5 0x16d9186a000000186a00000008ad00000046a9186a000000186a000000000880124f85a8168110876e177a900000177a9000000f6c5a0442ffd05466c000005466c00000002180249f17e1061a803e4a84853c000004853c000082686000002198e1c6b0000001c6b005d660011200927cb8570000013392089b500000089b500000081f861a804ee0c137700000013770000002f89000001533b02f4f00000015ac000000008a000c355014000186a501f50030d45035e0061a8504c000c3505)⟩

def wave2LLRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRLPage2)
    [wave2LLRRLPage0,
     wave2LLRRLPage1]

def wave2LLRRLTree : Tree 4 :=
  (Bits.readTree 2 0x82000010027d830032005ad24)

theorem wave2LLRRL : Covers ![(0x594,0x87e),(0x33450,0x3edf5),(0x24b8,0x2af8),(0x3c8c,0x7918)] :=
  cover wave2LLRRLList wave2LLRRLTree _ (by decide +kernel)


def wave2LLRRRLLLPage0 : Page :=
  ⟨⟨0x132e2,0xf5c,0x2976,215,0x21aa,0x741b,0x9dd⟩,Move.read,
  (Bits.readTree 6 0x616861a800000061a80000002000000063a0186a000000186a000000000820124f85accc1494630c6a0000030c6a090301b8c81ce1c30d400000030d4009c441109a70883c789749000000974903e318004100249f2f30c35008b3a85a4e8000005a4e811a38538c3500928f0463780000046378000d85f0c3500930d8389b000000389b0000000042000f422809a00124fac6134c49f301180000028118000000023088e25a68027fa00054027fa000001c6186a012f220185b0000000d37000000008500061a5012e000c35501d700186a503e70030d4505390061a8505dc00c3505)⟩

def wave2LLRRRLLLList : ℕ → Page := fun _ => wave2LLRRRLLLPage0

def wave2LLRRRLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRRRLLL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] :=
  cover wave2LLRRRLLLList wave2LLRRRLLLTree _ (by decide +kernel)


def wave2LLRRRLLRLLPage0 : Page :=
  ⟨⟨0xdc8b,0x2f0f,0x9d1c,0x3fe,0x4f0,0x88ab,0xbed⟩,Move.read,
  (Bits.readTree 6 0xcbe0094f62c606000002c6060000010a13a780fd662c670000002c67000000001080249f0b521b3f819cf429172000002917209c401300a3a40846687c8b8000007c8b835e98745186a010fd20b776000000b77604842090b186a011d64066950000006695000000008800249f5d09186a0124e903be50000003be5000000d65181441317601ed80000001ed8000000e3b186a0135f3014820000000b25000000008800061a5013c000c35501f000186a503570030d4504090061a8504b900c3505)⟩


def wave2LLRRRLLRLLPage1 : Page :=
  ⟨⟨0x120af,0x189d,0x2bf3,106,0x3460,0x822a,0x919⟩,Move.read,
  (Bits.readTree 7 0x23ff1830700000183070000009a41d01c61a800000061a8000000001c80493e16081868c302705bdfc000005bdfc0f8103341d2fc1bd102beb2000002be9c0abe01e90a23f082070b4a9000000b4a905bcc8004300249f2eea186a0112d00cbcb000000cbcb050ae091a186a01202e0a0e2000000a0e202a2009c6186a0121ff08809000000880901ab5000880021915a8d186a0124f1072c400000072c4000000b72186a0127e90674200000067420000000088001b775013c001e84502a400249f5cc9186a01288c054e300000054e3000000d0b186a012a6f03bcc0000003bcc000000008800124f5c6f186a012d16022470000002247000000cb7181b3130df0103e000000103e000000dda1867f1334200e0c0000000717000000008800030d5013c00061a501f0000c355035800186a506db0030d45083e0061a8508ee00c3505)⟩

def wave2LLRRRLLRLLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLLRLLPage1)
    [wave2LLRRRLLRLLPage0]

def wave2LLRRRLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010026483)

theorem wave2LLRRRLLRLL : Covers ![(0x594,0x709),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLLRLLList wave2LLRRRLLRLLTree _ (by decide +kernel)


def wave2LLRRRLLRLRPage0 : Page :=
  ⟨⟨0xba85,0x7dc5,0x17b59,0,0xe2e,0x8e1a,0xa02⟩,Move.read,
  (Bits.readTree 7 0x3be100000061a800000061a80000002599e06f2830d400000030d4000000000f20249f0b3f7e0aa1d167c800000167c804e200c68b3488663389c010000009c0102af806b82f3b61f1ac2317400000231740c0c00010c00927cb80061a8043c4c2ab04000002ab04000003e48c35008e1c8445c000000445c0000004a48c35008f41836b600000036b60000000044000f422809d80124fadca8c35008fbb0291d000000291d0000006040c3428911301d0e0000001d0e0000000044000927ad940c2bf8947c811a280000011a28000005dc186a012ac9010a600000010a6000000abc185751300b008b2000000056d000000008800030d5013b00061a501ef000c355035700186a505710030d4506d40061a85077900c3505)⟩


def wave2LLRRRLLRLRPage1 : Page :=
  ⟨⟨0x41fc,0xfb12,0x2f6e8,552,0,0x9979,0xf22⟩,Move.read,
  (Bits.readTree 7 0x18a5c0000030d400000030d40000001f3780000030d400000030d40036f6115cc00000186a000000186a00494d0007900f4245011d0124f859f0d800000c31a0c3500c31a0271005a3700465c61a800000061a80223c0001e40249f16e59213cea30d400000030d40106801798c0e13417ee30000017ee3116310007900493e58c8c28207bd184e448000004e4480000046230d4021b7a17616000001761608c600010c005572bc9186a010c7e078d800000078d8000000b8861a804636c19afc0000019afc0000000218007a11404dc00927d7a2186a01196d04d860000004d8600000092e30cdc23da206b960000006b96000000010e00249ebf40c3488980581717800000171780000047f8c3378923780d518000000d518000000044000493ae540c3188948e007a000000007a00000007dc1869112d5a004a100000003ea000000008700030d5013b00061a502a1000c355040600186a506cc0030d4508160061a85096000c3505)⟩


def wave2LLRRRLLRLRPage2 : Page :=
  ⟨⟨0x12db2,0x1a64,0x2645,32,0x3a26,0x8057,0x97b⟩,Move.read,
  (Bits.readTree 6 0x904061a800000061a800000039780d94e30d400000030d4000000000ea0249f0b900782862470c056000000c0560271004e2208bc1fcf825d9c0000025d9c10ae61ea061a8044cc83c20c000003c20c1e07826cc61a8048a441e93c000001e93c000000022000927d76f861a804a5bc11bb00000011bb000000325186a012daa02e640000002e64000000f19186a0135fc019370000000cff000000008800061a5013a000c35501ee00186a503550030d4504070061a8504b500c3505)⟩


def wave2LLRRRLLRLRPage3 : Page :=
  ⟨⟨0x12b7e,0x2a70,0x47ef,0x48c,0x4e26,0x7fd5,0xd55⟩,Move.read,
  (Bits.readTree 7 0xc95b02df7186a000000186a0000000f2a3056a4186a000000186a000000000780124f85d605a6c862df0c350000000c35000000045f2343289c48d040000048b84000043828b68f07c1e0a776000000a77603b170004380249f2d068c350088f286e428000006e428240086390c35008fda04c190000004c1900b5d873f8c3500927003b980000003b980000000044000f422809e00124fac78061a8049dc4170a800000170a800000286a30d40254c6083440000008344000000011200249eb392186a012e91024d400000024d40000009c030c6e2640c0263a000000263a000001520186a0135d200f0e00000007ae000000008900030d5013c00061a501f1000c355035b00186a505770030d4506d30061a85078400c3505)⟩

def wave2LLRRRLLRLRList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLLRLRPage3)
    [wave2LLRRRLLRLRPage0,
     wave2LLRRRLLRLRPage1,
     wave2LLRRRLLRLRPage2]

def wave2LLRRRLLRLRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a00883a80001047930200640026483)

theorem wave2LLRRRLLRLR : Covers ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLLRLRList wave2LLRRRLLRLRTree _ (by decide +kernel)

theorem wave2LLRRRLLRL : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLRLR


end Bay.Reef
end
end Packet617
end Bounty
