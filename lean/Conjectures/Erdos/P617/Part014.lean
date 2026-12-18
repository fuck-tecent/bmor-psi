import Mathlib
import Conjectures.Erdos.P617.Part013A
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
namespace Boost
open Strong Soft Arcs Track Infer
variable {c b z n A Q T u γ ν β k e P J E H R : ℝ}
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
lemma box_bound (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.boxFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.box (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x


open Strong.Sample
def capCost (A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-0.24999*k-P-B))-a.V*F

def tariff (ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*sqFee δ c k T E f u x s + a.B*boxFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f

def Suffices (A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff ν β z a δ γ c k T E u h f x y s t) + capCost A B₀ n a δ z γ c k T E P B J F H ≤
        R + (k-z)+P+B

section
variable {B₀ : ℝ} (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m

def job (ν β : ℝ) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  tariff ν β z a δ γ c k T E (l i-1) (surplus G X w z i) (Track.front G Y w t i) (x i) (y i) (p i) (q i)

lemma sum_rate (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c (1+e) z a.Q A) (q' : Grant G X Y w t q c (1+e) z a.O B₀) :
    (∑ i ∈ tail Y t,rem w t i * job ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (square m.survey cap nn nk u p' m.len) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-0.24999*k-P-(γ*E+ν*J)) by linarith only [m.cost]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff
    rw [price,deep,front_eq m.book.cut]
    ring)

theorem apply_charge (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (claim : Suffices A B₀ n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H
  let cost := job ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c (1+e) z a.Q A := by
    refine ⟨claim.1.2.2.1,claim.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c (1+e) z a.O B₀ := by
    refine ⟨claim.1.2.2.2.1,claim.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m cp nn claim.1 nx ux ny uy bp bq
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+P+(γ*E+ν*J)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (m.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := m.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,m.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * cost i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← m.survey.other]
      conv_rhs => rhs; lhs; rw [← m.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]


end
end Boost

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Chord
open Boost Infer Strong Sample
variable {δ z γ ν β c k e T P F E J u h f r b n B A W D L H q p x y : ℝ}

def span (k f : ℝ) := f+k*(1-f)
def slope (δ : ℝ) := 0.16+δ
def gift (z k : ℝ) := 0.95*z*k
def rest (δ b : ℝ) := b*slope δ-1.1*δ
def value (δ z k : ℝ) := 1-δ-k/2+gift z k
def base (δ z k b : ℝ) :=
  (k-z)*(1-(1-δ)*b)-rest δ b*(2*(0.16-z))-b*k*gift z k/2
def score (δ z k b f : ℝ) :=
  base δ z k b*slope δ*span k f+k*((rest δ b*span k f+2.2*δ*k*(1-f))*
      (value δ z k-f)-slope δ*k*(1-f))

structure Pays (δ z k b : ℝ) : Prop where
  pb : 0 < b
  low : 2.2*δ*k ≤ rest δ b*(1-k)
  first : 0 ≤ base δ z k b+k*(b*value δ z k-0.75001)
  last : 0 ≤ base δ z k b+k*(b*(value δ z k-k)-0.50002)
  mid : 0 ≤ score δ z k b k
  top : 0 ≤ score δ z k b (1+z-k)

/-- Lower envelope of the two available projection estimates. -/
lemma partial_cost (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (c1 : c ≤ 1) (f1 : 1-δ+F ≤ 1) (_pk : 0 < k)
    (h : f ≤ k) (uk : k ≤ 1/2) (np : 0 ≤ P) (nb : 0 ≤ B) :
    k*r ≤ P + B/2 + k*(0.75001-γ*u/2) - 0.24999*f := by
  have l := (Bright.point_bounds h₀).2
  have h1 := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h)
  rcases h₀.zero.eq_or_lt with hf|hf
  · rw [← hf] at h1 ⊢
    linarith only [h1,np,nb]
  have one : 0 < 1-f := by linarith only [h,uk]
  have i : f/(1-f) ≤ 1 := (div_le_one one).mpr (by linarith only [h,uk])
  have d := h₀.test (f/(1-f)) 1 (div_pos hf one) i c1 f1
  simp only [zero_mul,add_zero,denom,div_one,div_mul_cancel₀ _ one.ne'] at d
  rw [div_div_eq_mul_div] at d
  have d' := mul_le_mul_of_nonneg_right d hf.le
  have w : f*r ≤ P+B/2+f*(0.5-γ*u/2) := by
    field_simp at d'
    linarith only [d',mul_nonneg np hf.le]
  linarith only [w,h1,hf]


lemma Pays.low_range (w : Pays δ z k b) (pk : 0 < k) (nf : 0 ≤ f) (kf : f ≤ k) :
    0 ≤ base δ z k b+k*(b*(value δ z k-f)-0.75001)+0.24999*f := by
  apply nonneg_of_mul_nonneg_left _ pk
  linarith only [mul_nonneg w.first (sub_nonneg.mpr kf),mul_nonneg w.last nf]

lemma Pays.upper_range (w : Pays δ z k b) (pk : 0 < k) (edge : c+k=1+z)
    (kf : k ≤ f) (cf : f ≤ c) :
    0 ≤ score δ z k b f := by
  have top : 0 ≤ score δ z k b c := by rw [show c=1+z-k by linarith only [edge]]; exact w.top
  rcases (kf.trans cf).eq_or_lt with e|lt
  · rw [show f=k by linarith only [e,kf,cf]]; exact w.mid
  have a := mul_nonneg w.mid (sub_nonneg.mpr cf)
  have d := mul_nonneg top (sub_nonneg.mpr kf)
  have v := mul_nonneg (mul_nonneg pk.le (sub_nonneg.mpr w.low))
    (mul_nonneg (sub_nonneg.mpr cf) (sub_nonneg.mpr kf))
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr lt)
  unfold score span at *
  linarith only [a,d,mul_nonneg v (sub_pos.mpr lt).le]

def rules (δ b : ℝ) : Rates := { B := b/2, L := rest δ b }

structure Range (δ z γ k c T n : ℝ) : Prop where
  pd : 0 < δ
  nz : 0 ≤ z
  pk : 0 < k
  uk : k ≤ 1/2
  edge : c+k=1+z
  c1 : c ≤ 1
  sk : slope δ ≤ k
  ga : 2.2*δ ≤ γ
  paid : 0.95*z*n ≤ 1
  t : T ≤ 2*(0.16-z)

namespace Range
variable (g : Range δ z γ k c T n) (w : Pays δ z k b)
include g

lemma rpos : 0 < slope δ := by unfold slope; linarith only [g.pd]
include w

lemma rn : 0 ≤ rest δ b := by
  refine nonneg_of_mul_nonneg_left ((show 0 ≤ 2.2*δ*k from ?_).trans w.low)
    (by linarith only [g.uk])
  exact mul_nonneg (mul_nonneg (by norm_num) g.pd.le) g.pk.le

omit w in
lemma gift_bound : (gift z k)^2*n ≤ k*gift z k := by
  unfold gift
  linarith only [mul_le_mul_of_nonneg_left g.paid (mul_nonneg g.nz (sq_nonneg k))]


def clears (δ z γ k b P E u f r y : ℝ) :=
    k*r+(b*y*slope δ-rest δ b)*k*u+(b*(slope δ-k+k*y)-rest δ b)*E ≤
      P+γ*E+base δ z k b+k*b*y*(value δ z k-f)

lemma translate (ny : 0 ≤ y) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (ok : clears δ z γ k b (P+ν*J) E u f r y) :
    k*(r-tariff ν β z (rules δ b) δ γ c k T E u h f 0 y 0 (gift z k)) +
      capCost 0 ((gift z k)^2) n (rules δ b) δ z γ c k T E P (γ*E+ν*J) J F H ≤
        0 + (k-z)+P+(γ*E+ν*J) := by
  have i1 := mul_le_mul_of_nonneg_left g.t (g.rn w)
  have i2 := mul_le_mul_of_nonneg_left g.gift_bound w.pb.le
  have i3 := mul_le_mul_of_nonneg_left g.t (mul_nonneg w.pb.le ne)
  have i4 := mul_le_mul_of_nonneg_left g.t
    (mul_nonneg (mul_nonneg (mul_nonneg g.pk.le w.pb.le) ny) nu)
  simp only [tariff,capCost,rules,boxFee,zero_mul,add_zero,sub_zero]
  rw [show c=1+z-k by linarith only [g.edge]]
  unfold clears base value slope at ok
  linarith only [ok,i1,i2,i3,i4]

lemma first_part (p : Point δ z γ 0 0 c k e P (γ*E) F J u h f r)
    (np : 0 ≤ P) (ne : 0 ≤ E) (f1 : 1-δ+F ≤ 1) (fk : f ≤ k) :
    clears δ z γ k b P E u f r 1 := by
  have a := partial_cost p g.c1 f1 g.pk fk g.uk np
    (mul_nonneg (by linarith only [g.ga,g.pd]) ne)
  have j := w.low_range g.pk p.zero fk
  have u1 := mul_le_mul_of_nonneg_right g.ga (mul_nonneg g.pk.le p.length)
  have e1 := mul_le_mul_of_nonneg_right g.ga ne
  unfold clears
  generalize base δ z k b = s at j ⊢
  unfold rest
  linarith only [a,j,u1,e1]

lemma latter (p : Point δ z γ 0 0 c k e P (γ*E) F J u h f r)
    (ne : 0 ≤ E) (f1 : 1-δ+F ≤ 1) (kf : k ≤ f) :
    ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ clears δ z γ k b P E u f r y := by
  have a : 0 ≤ k*(1-f) := mul_nonneg g.pk.le (sub_nonneg.mpr (p.full.trans g.c1))
  have d : 0 < span k f := add_pos_of_pos_of_nonneg (g.pk.trans_le kf) a
  have v : 2*(k*(1-f)) ≤ span k f := by
    unfold span
    linarith only [kf,mul_nonneg g.pk.le p.zero]
  have u' : k+k*(1-f) ≤ span k f := by unfold span; linarith only [kf]
  have den := mul_pos (mul_pos w.pb g.rpos) d
  let y := (rest δ b*span k f+2.2*δ*k*(1-f))/(b*slope δ*span k f)
  have py : 0 ≤ y := by
    exact div_nonneg (add_nonneg (mul_nonneg (g.rn w) d.le) (by
      linarith only [mul_nonneg g.pd.le a])) den.le
  have uy : y ≤ 1 := by
    apply (div_le_one den).mpr
    unfold rest
    linarith only [mul_le_mul_of_nonneg_left v g.pd.le]
  have hy : y*(b*slope δ*span k f) = rest δ b*span k f+2.2*δ*k*(1-f) :=
    div_mul_cancel₀ _ den.ne'
  refine ⟨y,py,uy,?_⟩
  have pay : (b*y*slope δ-rest δ b)*span k f ≤ γ*(k*(1-f)) := by
    linarith only [hy,mul_le_mul_of_nonneg_right g.ga a]
  have pay' : (b*(slope δ-k+k*y)-rest δ b)*span k f ≤ γ*(span k f-k) := by
    have w1 := mul_nonneg (mul_nonneg w.pb.le (sub_nonneg.mpr uy))
      (mul_nonneg (sub_nonneg.mpr g.sk) d.le)
    linarith only [pay,w1,mul_le_mul_of_nonneg_left u'
      (by linarith only [g.ga,g.pd] : 0 ≤ γ)]
  have env : k*(k*(1-f)) ≤ span k f*(base δ z k b+k*b*y*(value δ z k-f)) := by
    apply le_of_mul_le_mul_left _ g.rpos
    have i := w.upper_range g.pk g.edge kf p.full
    unfold score at i
    rw [← hy] at i
    linarith only [i]
  have r₀ := p.test k 1 g.pk (by linarith only [g.uk]) g.c1 f1
  simp only [zero_mul,add_zero,denom,div_one] at r₀
  change span k f*(r-P/k) ≤ _ at r₀
  have r₁ := mul_le_mul_of_nonneg_right r₀ g.pk.le
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ g.pk.ne'] at r₁
  unfold clears
  apply le_of_mul_le_mul_left _ d
  linarith only [env,r₁,mul_le_mul_of_nonneg_right pay' ne,
    mul_le_mul_of_nonneg_right pay (mul_nonneg g.pk.le p.length)]

theorem offer (f1 : 1-δ+F ≤ 1) (np : 0 ≤ P) (ne : 0 ≤ E)
    (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    Suffices 0 ((gift z k)^2) n (rules δ b) δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  refine ⟨⟨le_rfl,div_nonneg w.pb.le (by norm_num),le_rfl,le_rfl,g.rn w,le_rfl,
    le_rfl,le_rfl⟩,le_rfl,sq_nonneg _,?_⟩
  intro u h f r i
  have p := Fold.discount i nν nβ nJ
  have s : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ clears δ z γ k b (P+ν*J) E u f r y := by
    rcases le_total f k with a|a
    · exact ⟨_,zero_le_one,le_rfl,g.first_part w p (add_nonneg np (mul_nonneg nν nJ)) ne f1 a⟩
    exact g.latter w p ne f1 a
  obtain ⟨y,ny,uy,v⟩ := s
  exact ⟨0,y,0,gift z k,le_rfl,zero_le_one,ny,uy,
    by simp [rules],by simp [rules],g.translate w ny i.length ne v⟩
end Range
end Chord

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Chord.Prune
open Bits

def form0 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 84
  let a0 := Pack.aff b 2 (B 1).1 (B 1).2
  let a1 := Pack.aff b 6 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 6 1 1)
  let a3 := a1.times (Pack.aff b 2 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 6 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 2 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a0.times a39
  let a46 := a9.times (Pack.const 2)
  let a47 := a46.times (Pack.aff b 2 1 1)
  let a48 := a45.times (Pack.aff b 1 1 1)
  let a49 := a47.minus a48
  let a50 := a49.times (Pack.const 1000000)
  let a51 := a50.times (Pack.aff b 6 1 1)
  let a52 := a37.times (Pack.aff b 1 1 1)
  let a53 := a51.plus a52
  let a54 := a12.times a53
  let a55 := Pack.const 75001
  let a56 := a55.times (Pack.const 200000000000)
  let a57 := a56.times (Pack.aff b 6 1 1)
  let a58 := a57.times (Pack.aff b 2 1 1)
  let a59 := a58.times (Pack.aff b 1 1 1)
  let a60 := a54.minus a59
  let a61 := a0.times a60
  let a62 := a61.times (Pack.const 2)
  let a63 := a44.plus a62
  Pack.pass b 12 a63

lemma form0_ok (rate : ℕ) : Proves 3 100000 (form0 rate) (fun u => 0 ≤ (u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5+u 1*(↑(rate)*0.00001*(1-u 2-u 1*0.5+0.95*u 0*u 1)-0.75001)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![6,2,1]
  let b := 84
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p0.mul p39
  have p46 := p9.scale 2
  have p47 := p46.lift 1
  have p48 := p45.lift 2
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p49.scale 1000000
  have p51 := p50.lift 0
  have p52 := p37.lift 2
  have p53 := p51.add p52 (by decide +kernel)
  have p54 := p12.mul p53
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p56 := p55.scale 200000000000
  have p57 := p56.lift 0
  have p58 := p57.lift 1
  have p59 := p58.lift 2
  have p60 := p54.sub p59 (by decide +kernel)
  have p61 := p0.mul p60
  have p62 := p61.scale 2
  have p63 := p44.add p62 (by decide +kernel)
  refine p63.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form1 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 84
  let a0 := Pack.aff b 2 (B 1).1 (B 1).2
  let a1 := Pack.aff b 6 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 6 1 1)
  let a3 := a1.times (Pack.aff b 2 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 6 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 2 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a0.times a39
  let a46 := a9.times (Pack.const 2)
  let a47 := a46.times (Pack.aff b 2 1 1)
  let a48 := a45.times (Pack.aff b 1 1 1)
  let a49 := a47.minus a48
  let a50 := a49.times (Pack.const 1000000)
  let a51 := a50.times (Pack.aff b 6 1 1)
  let a52 := a37.times (Pack.aff b 1 1 1)
  let a53 := a51.plus a52
  let a54 := a0.times (Pack.const 2000000)
  let a55 := a54.times (Pack.aff b 6 1 1)
  let a56 := a55.times (Pack.aff b 1 1 1)
  let a57 := a53.minus a56
  let a58 := a12.times a57
  let a59 := Pack.const 25001
  let a60 := a59.times (Pack.const 400000000000)
  let a61 := a60.times (Pack.aff b 6 1 1)
  let a62 := a61.times (Pack.aff b 2 1 1)
  let a63 := a62.times (Pack.aff b 1 1 1)
  let a64 := a58.minus a63
  let a65 := a0.times a64
  let a66 := a65.times (Pack.const 2)
  let a67 := a44.plus a66
  Pack.pass b 12 a67

lemma form1_ok (rate : ℕ) : Proves 3 100000 (form1 rate) (fun u => 0 ≤ (u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5+u 1*(↑(rate)*0.00001*(1-u 2-u 1*0.5+0.95*u 0*u 1-u 1)-0.50002)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![6,2,1]
  let b := 84
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p0.mul p39
  have p46 := p9.scale 2
  have p47 := p46.lift 1
  have p48 := p45.lift 2
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p49.scale 1000000
  have p51 := p50.lift 0
  have p52 := p37.lift 2
  have p53 := p51.add p52 (by decide +kernel)
  have p54 := p0.scale 2000000
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p53.sub p56 (by decide +kernel)
  have p58 := p12.mul p57
  have p59 := Cert.atom (x:=t) (s:=s) (b:=b) 25001 50000 0.50002 (by norm_num)
  have p60 := p59.scale 400000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p58.sub p63 (by decide +kernel)
  have p65 := p0.mul p64
  have p66 := p65.scale 2
  have p67 := p44.add p66 (by decide +kernel)
  refine p67.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form2 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 141
  let a0 := Pack.aff b 3 (B 1).1 (B 1).2
  let a1 := Pack.aff b 15 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 15 1 1)
  let a3 := a1.times (Pack.aff b 3 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 15 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 3 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 3 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a44.times a21
  let a46 := a7.times (Pack.aff b 3 1 1)
  let a47 := a46.minus a0
  let a48 := a0.times a47
  let a49 := a0.times (Pack.const 100000)
  let a50 := a49.times (Pack.aff b 3 1 1)
  let a51 := a50.plus a48
  let a52 := a45.times a51
  let a53 := a26.times a51
  let a54 := Pack.const 11
  let a55 := a54.times a6
  let a56 := a55.times a0
  let a57 := a56.times a47
  let a58 := a57.times (Pack.const 20000)
  let a59 := a53.plus a58
  let a60 := a0.times a39
  let a61 := a9.times (Pack.const 2)
  let a62 := a61.times (Pack.aff b 3 1 1)
  let a63 := a60.times (Pack.aff b 1 1 1)
  let a64 := a62.minus a63
  let a65 := a64.times (Pack.const 1000000)
  let a66 := a65.times (Pack.aff b 15 1 1)
  let a67 := a37.times (Pack.aff b 1 1 1)
  let a68 := a66.plus a67
  let a69 := a0.times (Pack.const 2000000)
  let a70 := a69.times (Pack.aff b 15 1 1)
  let a71 := a70.times (Pack.aff b 1 1 1)
  let a72 := a68.minus a71
  let a73 := a59.times a72
  let a74 := a21.times a0
  let a75 := a74.times a47
  let a76 := a75.times (Pack.const 20000000000000000)
  let a77 := a76.times (Pack.aff b 15 1 1)
  let a78 := a77.times (Pack.aff b 3 1 1)
  let a79 := a78.times (Pack.aff b 1 1 1)
  let a80 := a73.minus a79
  let a81 := a0.times a80
  let a82 := a81.times (Pack.const 2)
  let a83 := a52.plus a82
  Pack.pass b 30 a83

lemma form2_ok (rate : ℕ) : Proves 3 100000 (form2 rate) (fun u => 0 ≤ ((u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5)*(0.16+u 2)*(u 1+u 1*(1-u 1))+u 1*(((↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(u 1+u 1*(1-u 1))+2.2*u 2*u 1*(1-u 1))*(1-u 2-u 1*0.5+0.95*u 0*u 1-u 1)-(0.16+u 2)*u 1*(1-u 1))) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![15,3,1]
  let b := 141
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p44.mul p21
  have p46 := p7.lift 1
  have p47 := p46.sub p0 (by decide +kernel)
  have p48 := p0.mul p47
  have p49 := p0.scale 100000
  have p50 := p49.lift 1
  have p51 := p50.add p48 (by decide +kernel)
  have p52 := p45.mul p51
  have p53 := p26.mul p51
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 11 5 2.2 (by norm_num)
  have p55 := p54.mul p6
  have p56 := p55.mul p0
  have p57 := p56.mul p47
  have p58 := p57.scale 20000
  have p59 := p53.add p58 (by decide +kernel)
  have p60 := p0.mul p39
  have p61 := p9.scale 2
  have p62 := p61.lift 1
  have p63 := p60.lift 2
  have p64 := p62.sub p63 (by decide +kernel)
  have p65 := p64.scale 1000000
  have p66 := p65.lift 0
  have p67 := p37.lift 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p0.scale 2000000
  have p70 := p69.lift 0
  have p71 := p70.lift 2
  have p72 := p68.sub p71 (by decide +kernel)
  have p73 := p59.mul p72
  have p74 := p21.mul p0
  have p75 := p74.mul p47
  have p76 := p75.scale 20000000000000000
  have p77 := p76.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p73.sub p79 (by decide +kernel)
  have p81 := p0.mul p80
  have p82 := p81.scale 2
  have p83 := p52.add p82 (by decide +kernel)
  refine p83.yes (m:=30) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form3 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 144
  let a0 := Pack.aff b 3 (B 1).1 (B 1).2
  let a1 := Pack.aff b 15 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 15 1 1)
  let a3 := a1.times (Pack.aff b 3 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 15 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 3 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 3 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a44.times a21
  let a46 := a7.times (Pack.aff b 15 1 1)
  let a47 := a46.plus a1
  let a48 := a47.times (Pack.aff b 3 1 1)
  let a49 := a48.minus a2
  let a50 := a46.times (Pack.aff b 3 1 1)
  let a51 := a50.minus a49
  let a52 := a0.times a51
  let a53 := a49.times (Pack.const 100000)
  let a54 := a53.times (Pack.aff b 3 1 1)
  let a55 := a54.plus a52
  let a56 := a45.times a55
  let a57 := a26.times a55
  let a58 := Pack.const 11
  let a59 := a58.times a6
  let a60 := a59.times a0
  let a61 := a60.times a51
  let a62 := a61.times (Pack.const 20000)
  let a63 := a57.plus a62
  let a64 := a0.times a39
  let a65 := a9.times (Pack.const 2)
  let a66 := a65.times (Pack.aff b 3 1 1)
  let a67 := a64.times (Pack.aff b 1 1 1)
  let a68 := a66.minus a67
  let a69 := a68.times (Pack.const 1000000)
  let a70 := a69.times (Pack.aff b 15 1 1)
  let a71 := a37.times (Pack.aff b 1 1 1)
  let a72 := a70.plus a71
  let a73 := a49.times (Pack.const 2000000)
  let a74 := a73.times (Pack.aff b 1 1 1)
  let a75 := a72.minus a74
  let a76 := a63.times a75
  let a77 := a21.times a0
  let a78 := a77.times a51
  let a79 := a78.times (Pack.const 20000000000000000)
  let a80 := a79.times (Pack.aff b 15 1 1)
  let a81 := a80.times (Pack.aff b 3 1 1)
  let a82 := a81.times (Pack.aff b 1 1 1)
  let a83 := a76.minus a82
  let a84 := a0.times a83
  let a85 := a84.times (Pack.const 2)
  let a86 := a56.plus a85
  Pack.pass b 45 a86

lemma form3_ok (rate : ℕ) : Proves 3 100000 (form3 rate) (fun u => 0 ≤ ((u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5)*(0.16+u 2)*(1+u 0-u 1+u 1*(1-(1+u 0-u 1)))+u 1*(((↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(1+u 0-u 1+u 1*(1-(1+u 0-u 1)))+2.2*u 2*u 1*(1-(1+u 0-u 1)))*(1-u 2-u 1*0.5+0.95*u 0*u 1-(1+u 0-u 1))-(0.16+u 2)*u 1*(1-(1+u 0-u 1)))) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![15,3,1]
  let b := 144
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p44.mul p21
  have p46 := p7.lift 0
  have p47 := p46.add p1 (by decide +kernel)
  have p48 := p47.lift 1
  have p49 := p48.sub p2 (by decide +kernel)
  have p50 := p46.lift 1
  have p51 := p50.sub p49 (by decide +kernel)
  have p52 := p0.mul p51
  have p53 := p49.scale 100000
  have p54 := p53.lift 1
  have p55 := p54.add p52 (by decide +kernel)
  have p56 := p45.mul p55
  have p57 := p26.mul p55
  have p58 := Cert.atom (x:=t) (s:=s) (b:=b) 11 5 2.2 (by norm_num)
  have p59 := p58.mul p6
  have p60 := p59.mul p0
  have p61 := p60.mul p51
  have p62 := p61.scale 20000
  have p63 := p57.add p62 (by decide +kernel)
  have p64 := p0.mul p39
  have p65 := p9.scale 2
  have p66 := p65.lift 1
  have p67 := p64.lift 2
  have p68 := p66.sub p67 (by decide +kernel)
  have p69 := p68.scale 1000000
  have p70 := p69.lift 0
  have p71 := p37.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p49.scale 2000000
  have p74 := p73.lift 2
  have p75 := p72.sub p74 (by decide +kernel)
  have p76 := p63.mul p75
  have p77 := p21.mul p0
  have p78 := p77.mul p51
  have p79 := p78.scale 20000000000000000
  have p80 := p79.lift 0
  have p81 := p80.lift 1
  have p82 := p81.lift 2
  have p83 := p76.sub p82 (by decide +kernel)
  have p84 := p0.mul p83
  have p85 := p84.scale 2
  have p86 := p56.add p85 (by decide +kernel)
  refine p86.yes (m:=45) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form4 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 58
  let a0 := Pack.const rate
  let a1 := Pack.const 1
  let a2 := a0.times a1
  let a3 := Pack.const 4
  let a4 := Pack.aff b 1 (B 2).1 (B 2).2
  let a5 := a3.times (Pack.const 4000)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.plus a4
  let a8 := a2.times a7
  let a9 := Pack.const 11
  let a10 := a9.times a4
  let a11 := a10.times (Pack.const 10000)
  let a12 := a8.minus a11
  let a13 := Pack.const 1
  let a14 := Pack.aff b 2 (B 1).1 (B 1).2
  let a15 := a13.times (Pack.const 100000)
  let a16 := a15.times (Pack.aff b 2 1 1)
  let a17 := a16.minus a14
  let a18 := a12.times a17
  let a19 := Pack.const 11
  let a20 := a19.times a4
  let a21 := a20.times a14
  let a22 := a21.times (Pack.const 20000)
  let a23 := a18.minus a22
  Pack.pass b 4 a23

lemma form4_ok (rate : ℕ) : Proves 3 100000 (form4 rate) (fun u => 0 ≤ (↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(1-u 1)-2.2*u 2*u 1) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![4,2,1]
  let b := 58
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p2 := p0.mul p1
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p4 := hr 2
  have p5 := p3.scale 4000
  have p6 := p5.lift 2
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := p2.mul p7
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p10 := p9.mul p4
  have p11 := p10.scale 10000
  have p12 := p8.sub p11 (by decide +kernel)
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p14 := hr 1
  have p15 := p13.scale 100000
  have p16 := p15.lift 1
  have p17 := p16.sub p14 (by decide +kernel)
  have p18 := p12.mul p17
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 11 5 2.2 (by norm_num)
  have p20 := p19.mul p4
  have p21 := p20.mul p14
  have p22 := p21.scale 20000
  have p23 := p18.sub p22 (by decide +kernel)
  refine p23.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def region : Block 3 := ![⟨7000,12490⟩,⟨22000,50000⟩,⟨625,2500⟩]

def ledger : Tree 3 :=
  (.fork 1 36000
    (.fork 1 29000 (.leaf 82700) (.leaf 71800))
    (.fork 1 43000
      (.fork 1 39500 (.leaf 64100) (.fork 1 41250 (.leaf 60900) (.fork 1 42125 (.leaf 59500) (.leaf 58300))))
      (.fork 1 46500
        (.fork 1 44750 (.fork 1 43875 (.leaf 57100) (.leaf 56000)) (.fork 1 45625 (.leaf 54900) (.leaf 53800)))
        (.leaf 50400))))
def check (B : Block 3) (i : ℕ) : Bool :=
  decide (0 < i) && form0 i B && form1 i B && form2 i B && form3 i B && form4 i B

theorem accept : ledger.run check region = true := by decide +kernel

theorem sound (u : Fin 3 → ℝ) (B : Block 3) (i : ℕ)
    (h : Inside 100000 B u) (q : check B i = true) :
    ∃ b, Pays (u 2) (u 0) (u 1) b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨⟨⟨⟨p,r⟩,s⟩,t⟩,v⟩,x⟩ := q
  refine ⟨↑i*0.00001,?_,?_,?_,?_,?_,?_⟩
  · positivity
  · exact sub_nonneg.mp (form4_ok i _ _ h x)
  all_goals
    simp only [score,base,rest,value,gift,slope,span,div_eq_mul_inv,
      show (2:ℝ)⁻¹ = 0.5 by norm_num]
  · exact form0_ok i _ _ h r
  · exact form1_ok i _ _ h s
  · exact form2_ok i _ _ h t
  · exact form3_ok i _ _ h v

theorem uniform {z k d : ℝ} (ld : 0.00625 ≤ d) (ud : d ≤ 0.025)
    (lz : 0.07 ≤ z) (uz : z ≤ 0.1249) (lk : 0.22 ≤ k) (uk : k ≤ 0.5) :
    ∃ b, Pays d z k b := by
  have h : Inside 100000 region ![z,k,d] := by
    intro i
    fin_cases i <;> norm_num [region] <;> constructor <;> linarith
  exact Tree.good sound ledger h accept

end Chord.Prune

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}

def mix (a b c d v z : ℝ) := (a+b*z)*(1-v)+(c+d*z)*v

def cost (z k L R g H s m M Y q p t x o j v n f E u : ℝ) :=
  let C := 1+z-k
  let G := 1-0.4*z
  let N := 1+2*Y+j
  let B := (k-z)*(1-s*C)-(2*Y+j)*(z-0.24999*k)-s*q*q*R*C-m*L-M*H
  let A := k*(s*x*(2*(C-R*f)-(1+(R-1)*k)*x)-(s*x*G-Y-m)*u+v*(1-k-f)
      -(1-p)*(0.75001-0.5*u+o*(0.24999-0.5*u)))+n*f*(1-k-z-f)
  (f*N+t*k*(1-f))*(B+A+E*(N+m-s*(G-g*k*(1-x))))-
    p*k*(t*k*(1-f)*(1-u)+N*E)

def Pointwise (z k L R g H s m M Y q f : ℝ) : Prop :=
  ∃ p t x o j v n : ℝ, 0 ≤ p ∧ p ≤ t ∧ 0 < t ∧ t ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ 0 ≤ j ∧ 0 ≤ v ∧ 0 ≤ n ∧ n ≤ M ∧
    0 ≤ (M-v)*k-n*f ∧ 0 ≤ 2*s*x*q*(2*s*x*q)-v*v*(1-k-f) ∧
    ∀ E u, 0 ≤ E → E ≤ L → E ≤ z-0.24999*k → 0 ≤ u → u ≤ 1 →
      0 ≤ cost z k L R g H s m M Y q p t x o j v n f E u

def Cover (z k L R g H : ℝ) : Prop :=
  ∃ s m M Y q, 0 ≤ s ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ q ∧ s ≤ 1+Y+m ∧
    ∀ f, 0 ≤ f → f ≤ 1 → Pointwise z k L R g H s m M Y q f

lemma choose_scale (nw : 0 ≤ w) (uw : w ≤ 1)
    (ne : 0 ≤ E) (ue : E ≤ L) (e' : E ≤ R) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ E = t*((1-w)*L+w*R) := by
  have b : E ≤ (1-w)*L+w*R := by
    linarith only [mul_le_mul_of_nonneg_left ue (sub_nonneg.mpr uw),
      mul_le_mul_of_nonneg_left e' nw]
  obtain ⟨t,⟨lo,hi⟩,e⟩ := Bits.affine_unit (And.intro ne b)
  exact ⟨t,lo,hi,by linarith⟩


def cv (x : ℕ) : ℝ := x*0.00001
def extend (B : Block 3) : Block 5 :=
  ![B 0,B 1,B 2,(0,100000),(0,100000)]

def check0 (offset toll testx al bl ar br slope award fee mult width surplus credit fine valx prize weight opt levy drive damp : ℕ) (B : Block 5) : Bool :=
  let b := 344
  let a0 := Pack.aff b 4 (B 2).1 (B 2).2
  let a1 := Pack.const 1
  let a2 := Pack.const 2
  let a3 := Pack.const offset
  let a4 := Pack.const 1
  let a5 := a3.times a4
  let a6 := a2.times a5
  let a7 := a1.times (Pack.const 100000)
  let a8 := a7.plus a6
  let a9 := Pack.const toll
  let a10 := a9.times a4
  let a11 := a8.plus a10
  let a12 := a0.times a11
  let a13 := Pack.const testx
  let a14 := a13.times a4
  let a15 := Pack.const al
  let a16 := a15.times a4
  let a17 := Pack.const bl
  let a18 := a17.times a4
  let a19 := Pack.aff b 16 (B 1).1 (B 1).2
  let a20 := a18.times a19
  let a21 := a16.times (Pack.const 100000)
  let a22 := a21.times (Pack.aff b 16 1 1)
  let a23 := a22.plus a20
  let a24 := Pack.aff b 80 (B 0).1 (B 0).2
  let a25 := a7.times (Pack.aff b 80 1 1)
  let a26 := a25.minus a24
  let a27 := a23.times a26
  let a28 := Pack.const ar
  let a29 := a28.times a4
  let a30 := Pack.const br
  let a31 := a30.times a4
  let a32 := a31.times a19
  let a33 := a29.times (Pack.const 100000)
  let a34 := a33.times (Pack.aff b 16 1 1)
  let a35 := a34.plus a32
  let a36 := a35.times a24
  let a37 := a27.plus a36
  let a38 := a14.times a37
  let a39 := a7.times (Pack.aff b 4 1 1)
  let a40 := a39.minus a0
  let a41 := a38.times a40
  let a42 := a12.times (Pack.const 1000000000000000)
  let a43 := a42.times (Pack.aff b 80 1 1)
  let a44 := a43.times (Pack.aff b 16 1 1)
  let a45 := a44.plus a41
  let a46 := a19.times (Pack.const 10000000000)
  let a47 := a46.times (Pack.aff b 80 1 1)
  let a48 := a37.minus a47
  let a49 := Pack.const slope
  let a50 := a49.times a4
  let a51 := a7.times (Pack.aff b 16 1 1)
  let a52 := a51.plus a19
  let a53 := a52.times (Pack.const 10000000000)
  let a54 := a53.times (Pack.aff b 80 1 1)
  let a55 := a54.minus a37
  let a56 := a50.times a55
  let a57 := a1.times (Pack.const 100000000000000000000)
  let a58 := a57.times (Pack.aff b 80 1 1)
  let a59 := a58.times (Pack.aff b 16 1 1)
  let a60 := a59.minus a56
  let a61 := a48.times a60
  let a62 := a6.plus a10
  let a63 := Pack.const 24999
  let a64 := a63.times a37
  let a65 := a19.times (Pack.const 1000000000000000)
  let a66 := a65.times (Pack.aff b 80 1 1)
  let a67 := a66.minus a64
  let a68 := a62.times a67
  let a69 := a68.times (Pack.const 10000000000)
  let a70 := a69.times (Pack.aff b 80 1 1)
  let a71 := a70.times (Pack.aff b 16 1 1)
  let a72 := a61.minus a71
  let a73 := Pack.const award
  let a74 := a73.times a4
  let a75 := a50.times a74
  let a76 := a75.times a74
  let a77 := Pack.const fee
  let a78 := a77.times a4
  let a79 := a76.times a78
  let a80 := a79.times a55
  let a81 := a80.times (Pack.aff b 80 1 1)
  let a82 := a81.times (Pack.aff b 16 1 1)
  let a83 := a72.minus a82
  let a84 := Pack.const mult
  let a85 := a84.times a4
  let a86 := Pack.const width
  let a87 := a86.times a4
  let a88 := Pack.const 19
  let a89 := a88.times a19
  let a90 := a89.times a19
  let a91 := a87.times (Pack.const 1000000)
  let a92 := a91.times (Pack.aff b 16 1 1)
  let a93 := a92.times (Pack.aff b 16 1 1)
  let a94 := a93.minus a90
  let a95 := a85.times a94
  let a96 := a95.times (Pack.const 10000000000000000000)
  let a97 := a96.times (Pack.aff b 80 1 1)
  let a98 := a97.times (Pack.aff b 80 1 1)
  let a99 := a83.minus a98
  let a100 := Pack.const surplus
  let a101 := a100.times a4
  let a102 := Pack.const credit
  let a103 := a102.times a4
  let a104 := Pack.const fine
  let a105 := a104.times a4
  let a106 := a105.times a19
  let a107 := a103.times (Pack.const 100000)
  let a108 := a107.times (Pack.aff b 16 1 1)
  let a109 := a108.minus a106
  let a110 := a101.times a109
  let a111 := a110.times (Pack.const 100000000000000000000)
  let a112 := a111.times (Pack.aff b 80 1 1)
  let a113 := a112.times (Pack.aff b 80 1 1)
  let a114 := a113.times (Pack.aff b 16 1 1)
  let a115 := a99.minus a114
  let a116 := Pack.const valx
  let a117 := a116.times a4
  let a118 := a50.times a117
  let a119 := a78.times a0
  let a120 := a55.times (Pack.aff b 4 1 1)
  let a121 := a119.times (Pack.const 100000)
  let a122 := a121.times (Pack.aff b 80 1 1)
  let a123 := a122.times (Pack.aff b 16 1 1)
  let a124 := a120.minus a123
  let a125 := a2.times a124
  let a126 := a78.minus a7
  let a127 := a126.times a37
  let a128 := a59.plus a127
  let a129 := a128.times a117
  let a130 := a125.times (Pack.const 10000000000)
  let a131 := a129.times (Pack.aff b 4 1 1)
  let a132 := a130.minus a131
  let a133 := a118.times a132
  let a134 := Pack.const 2
  let a135 := a134.times a19
  let a136 := a1.times (Pack.const 500000)
  let a137 := a136.times (Pack.aff b 16 1 1)
  let a138 := a137.minus a135
  let a139 := a118.times a138
  let a140 := a5.times (Pack.const 50000000000)
  let a141 := a140.times (Pack.aff b 16 1 1)
  let a142 := a139.minus a141
  let a143 := a85.times (Pack.const 50000000000)
  let a144 := a143.times (Pack.aff b 16 1 1)
  let a145 := a142.minus a144
  let a146 := Pack.aff b 1 (B 4).1 (B 4).2
  let a147 := a145.times a146
  let a148 := a133.times (Pack.aff b 1 1 1)
  let a149 := a147.times (Pack.const 200000000000000)
  let a150 := a149.times (Pack.aff b 80 1 1)
  let a151 := a150.times (Pack.aff b 4 1 1)
  let a152 := a148.minus a151
  let a153 := Pack.const prize
  let a154 := a153.times a4
  let a155 := a1.times (Pack.const 1000000000000000)
  let a156 := a155.times (Pack.aff b 80 1 1)
  let a157 := a156.times (Pack.aff b 16 1 1)
  let a158 := a157.minus a37
  let a159 := a158.times (Pack.aff b 4 1 1)
  let a160 := a0.times (Pack.const 10000000000)
  let a161 := a160.times (Pack.aff b 80 1 1)
  let a162 := a161.times (Pack.aff b 16 1 1)
  let a163 := a159.minus a162
  let a164 := a154.times a163
  let a165 := a164.times (Pack.const 1000000000000000)
  let a166 := a165.times (Pack.aff b 1 1 1)
  let a167 := a152.plus a166
  let a168 := Pack.const weight
  let a169 := a168.times a4
  let a170 := a7.minus a169
  let a171 := Pack.const 75001
  let a172 := Pack.const 1
  let a173 := a172.times a146
  let a174 := a171.times (Pack.const 2)
  let a175 := a174.times (Pack.aff b 1 1 1)
  let a176 := a175.minus a173
  let a177 := Pack.const opt
  let a178 := a177.times a4
  let a179 := a63.times (Pack.const 2)
  let a180 := a179.times (Pack.aff b 1 1 1)
  let a181 := a180.minus a173
  let a182 := a178.times a181
  let a183 := a176.times (Pack.const 100000)
  let a184 := a183.plus a182
  let a185 := a170.times a184
  let a186 := a185.times (Pack.const 50000000000000000000)
  let a187 := a186.times (Pack.aff b 80 1 1)
  let a188 := a187.times (Pack.aff b 16 1 1)
  let a189 := a188.times (Pack.aff b 4 1 1)
  let a190 := a167.minus a189
  let a191 := a37.times a190
  let a192 := Pack.const levy
  let a193 := a192.times a4
  let a194 := a193.times a0
  let a195 := a158.minus a47
  let a196 := a195.times (Pack.aff b 4 1 1)
  let a197 := a196.minus a162
  let a198 := a194.times a197
  let a199 := a191.times (Pack.aff b 4 1 1)
  let a200 := a198.times (Pack.const 10000000000000000000000000)
  let a201 := a200.times (Pack.aff b 80 1 1)
  let a202 := a201.times (Pack.aff b 16 1 1)
  let a203 := a202.times (Pack.aff b 1 1 1)
  let a204 := a199.plus a203
  let a205 := a115.times (Pack.const 1000000000000000)
  let a206 := a205.times (Pack.aff b 4 1 1)
  let a207 := a206.times (Pack.aff b 4 1 1)
  let a208 := a207.times (Pack.aff b 1 1 1)
  let a209 := a208.plus a204
  let a210 := Pack.aff b 2 (B 3).1 (B 3).2
  let a211 := Pack.const drive
  let a212 := a211.times a4
  let a213 := a7.minus a212
  let a214 := a213.times a94
  let a215 := a212.times a67
  let a216 := a214.times (Pack.const 1000000000)
  let a217 := a216.times (Pack.aff b 80 1 1)
  let a218 := a215.times (Pack.aff b 16 1 1)
  let a219 := a217.plus a218
  let a220 := a210.times a219
  let a221 := a11.plus a85
  let a222 := Pack.const damp
  let a223 := a222.times a4
  let a224 := a223.times a37
  let a225 := a7.minus a117
  let a226 := a224.times a225
  let a227 := a138.times (Pack.const 20000000000000000000)
  let a228 := a227.times (Pack.aff b 80 1 1)
  let a229 := a228.minus a226
  let a230 := a50.times a229
  let a231 := a221.times (Pack.const 10000000000000000000000000)
  let a232 := a231.times (Pack.aff b 80 1 1)
  let a233 := a232.times (Pack.aff b 16 1 1)
  let a234 := a233.minus a230
  let a235 := a220.times a234
  let a236 := a209.times (Pack.const 10000000000)
  let a237 := a236.times (Pack.aff b 16 1 1)
  let a238 := a237.times (Pack.aff b 2 1 1)
  let a239 := a235.times (Pack.aff b 4 1 1)
  let a240 := a239.times (Pack.aff b 4 1 1)
  let a241 := a240.times (Pack.aff b 1 1 1)
  let a242 := a238.plus a241
  let a243 := a45.times a242
  let a244 := a169.times a37
  let a245 := a7.times (Pack.aff b 1 1 1)
  let a246 := a245.minus a146
  let a247 := a41.times a246
  let a248 := a11.times a220
  let a249 := a247.times (Pack.const 100000)
  let a250 := a249.times (Pack.aff b 16 1 1)
  let a251 := a250.times (Pack.aff b 2 1 1)
  let a252 := a248.times (Pack.aff b 4 1 1)
  let a253 := a252.times (Pack.aff b 1 1 1)
  let a254 := a251.plus a253
  let a255 := a244.times a254
  let a256 := a255.times (Pack.const 1000000000000000000000000000000)
  let a257 := a256.times (Pack.aff b 80 1 1)
  let a258 := a257.times (Pack.aff b 16 1 1)
  let a259 := a258.times (Pack.aff b 4 1 1)
  let a260 := a259.times (Pack.aff b 4 1 1)
  let a261 := a243.minus a260
  Pack.pass b 320 a261

lemma check0_ok (offset toll testx al bl ar br slope award fee mult width surplus credit fine valx prize weight opt levy drive damp : ℕ) : Proves 5 100000 (check0 offset toll testx al bl ar br slope award fee mult width surplus credit fine valx prize weight opt levy drive damp) (fun u => 0 ≤ cost (u 1) (mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1)) (cv width-1.9*u 1*u 1) (cv fee) (cv damp) (cv credit-cv fine*u 1)
    (cv slope) (cv mult) (cv surplus) (cv offset) (cv award) (cv weight) (cv testx) (cv valx) (cv opt) (cv toll) (cv prize) (cv levy) (u 2)
    (u 3*((1-cv drive)*(cv width-1.9*u 1*u 1)+cv drive*(u 1-0.24999*(mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1))))) (u 4)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,16,4,2,1]
  let b := 344
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 2
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) offset 1 (↑offset) (by simp)
  have p4 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := p2.mul p5
  have p7 := p1.scale 100000
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) toll 1 (↑toll) (by simp)
  have p10 := p9.mul p4
  have p11 := p8.add p10 (by decide +kernel)
  have p12 := p0.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) testx 1 (↑testx) (by simp)
  have p14 := p13.mul p4
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) al 1 (↑al) (by simp)
  have p16 := p15.mul p4
  have p17 := Cert.atom (x:=t) (s:=s) (b:=b) bl 1 (↑bl) (by simp)
  have p18 := p17.mul p4
  have p19 := hr 1
  have p20 := p18.mul p19
  have p21 := p16.scale 100000
  have p22 := p21.lift 1
  have p23 := p22.add p20 (by decide +kernel)
  have p24 := hr 0
  have p25 := p7.lift 0
  have p26 := p25.sub p24 (by decide +kernel)
  have p27 := p23.mul p26
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) ar 1 (↑ar) (by simp)
  have p29 := p28.mul p4
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) br 1 (↑br) (by simp)
  have p31 := p30.mul p4
  have p32 := p31.mul p19
  have p33 := p29.scale 100000
  have p34 := p33.lift 1
  have p35 := p34.add p32 (by decide +kernel)
  have p36 := p35.mul p24
  have p37 := p27.add p36 (by decide +kernel)
  have p38 := p14.mul p37
  have p39 := p7.lift 2
  have p40 := p39.sub p0 (by decide +kernel)
  have p41 := p38.mul p40
  have p42 := p12.scale 1000000000000000
  have p43 := p42.lift 0
  have p44 := p43.lift 1
  have p45 := p44.add p41 (by decide +kernel)
  have p46 := p19.scale 10000000000
  have p47 := p46.lift 0
  have p48 := p37.sub p47 (by decide +kernel)
  have p49 := Cert.atom (x:=t) (s:=s) (b:=b) slope 1 (↑slope) (by simp)
  have p50 := p49.mul p4
  have p51 := p7.lift 1
  have p52 := p51.add p19 (by decide +kernel)
  have p53 := p52.scale 10000000000
  have p54 := p53.lift 0
  have p55 := p54.sub p37 (by decide +kernel)
  have p56 := p50.mul p55
  have p57 := p1.scale 100000000000000000000
  have p58 := p57.lift 0
  have p59 := p58.lift 1
  have p60 := p59.sub p56 (by decide +kernel)
  have p61 := p48.mul p60
  have p62 := p6.add p10 (by decide +kernel)
  have p63 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p64 := p63.mul p37
  have p65 := p19.scale 1000000000000000
  have p66 := p65.lift 0
  have p67 := p66.sub p64 (by decide +kernel)
  have p68 := p62.mul p67
  have p69 := p68.scale 10000000000
  have p70 := p69.lift 0
  have p71 := p70.lift 1
  have p72 := p61.sub p71 (by decide +kernel)
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) award 1 (↑award) (by simp)
  have p74 := p73.mul p4
  have p75 := p50.mul p74
  have p76 := p75.mul p74
  have p77 := Cert.atom (x:=t) (s:=s) (b:=b) fee 1 (↑fee) (by simp)
  have p78 := p77.mul p4
  have p79 := p76.mul p78
  have p80 := p79.mul p55
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p72.sub p82 (by decide +kernel)
  have p84 := Cert.atom (x:=t) (s:=s) (b:=b) mult 1 (↑mult) (by simp)
  have p85 := p84.mul p4
  have p86 := Cert.atom (x:=t) (s:=s) (b:=b) width 1 (↑width) (by simp)
  have p87 := p86.mul p4
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p89 := p88.mul p19
  have p90 := p89.mul p19
  have p91 := p87.scale 1000000
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.sub p90 (by decide +kernel)
  have p95 := p85.mul p94
  have p96 := p95.scale 10000000000000000000
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p83.sub p98 (by decide +kernel)
  have p100 := Cert.atom (x:=t) (s:=s) (b:=b) surplus 1 (↑surplus) (by simp)
  have p101 := p100.mul p4
  have p102 := Cert.atom (x:=t) (s:=s) (b:=b) credit 1 (↑credit) (by simp)
  have p103 := p102.mul p4
  have p104 := Cert.atom (x:=t) (s:=s) (b:=b) fine 1 (↑fine) (by simp)
  have p105 := p104.mul p4
  have p106 := p105.mul p19
  have p107 := p103.scale 100000
  have p108 := p107.lift 1
  have p109 := p108.sub p106 (by decide +kernel)
  have p110 := p101.mul p109
  have p111 := p110.scale 100000000000000000000
  have p112 := p111.lift 0
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p99.sub p114 (by decide +kernel)
  have p116 := Cert.atom (x:=t) (s:=s) (b:=b) valx 1 (↑valx) (by simp)
  have p117 := p116.mul p4
  have p118 := p50.mul p117
  have p119 := p78.mul p0
  have p120 := p55.lift 2
  have p121 := p119.scale 100000
  have p122 := p121.lift 0
  have p123 := p122.lift 1
  have p124 := p120.sub p123 (by decide +kernel)
  have p125 := p2.mul p124
  have p126 := p78.sub p7 (by decide +kernel)
  have p127 := p126.mul p37
  have p128 := p59.add p127 (by decide +kernel)
  have p129 := p128.mul p117
  have p130 := p125.scale 10000000000
  have p131 := p129.lift 2
  have p132 := p130.sub p131 (by decide +kernel)
  have p133 := p118.mul p132
  have p134 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p135 := p134.mul p19
  have p136 := p1.scale 500000
  have p137 := p136.lift 1
  have p138 := p137.sub p135 (by decide +kernel)
  have p139 := p118.mul p138
  have p140 := p5.scale 50000000000
  have p141 := p140.lift 1
  have p142 := p139.sub p141 (by decide +kernel)
  have p143 := p85.scale 50000000000
  have p144 := p143.lift 1
  have p145 := p142.sub p144 (by decide +kernel)
  have p146 := hr 4
  have p147 := p145.mul p146
  have p148 := p133.lift 4
  have p149 := p147.scale 200000000000000
  have p150 := p149.lift 0
  have p151 := p150.lift 2
  have p152 := p148.sub p151 (by decide +kernel)
  have p153 := Cert.atom (x:=t) (s:=s) (b:=b) prize 1 (↑prize) (by simp)
  have p154 := p153.mul p4
  have p155 := p1.scale 1000000000000000
  have p156 := p155.lift 0
  have p157 := p156.lift 1
  have p158 := p157.sub p37 (by decide +kernel)
  have p159 := p158.lift 2
  have p160 := p0.scale 10000000000
  have p161 := p160.lift 0
  have p162 := p161.lift 1
  have p163 := p159.sub p162 (by decide +kernel)
  have p164 := p154.mul p163
  have p165 := p164.scale 1000000000000000
  have p166 := p165.lift 4
  have p167 := p152.add p166 (by decide +kernel)
  have p168 := Cert.atom (x:=t) (s:=s) (b:=b) weight 1 (↑weight) (by simp)
  have p169 := p168.mul p4
  have p170 := p7.sub p169 (by decide +kernel)
  have p171 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p172 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p173 := p172.mul p146
  have p174 := p171.scale 2
  have p175 := p174.lift 4
  have p176 := p175.sub p173 (by decide +kernel)
  have p177 := Cert.atom (x:=t) (s:=s) (b:=b) opt 1 (↑opt) (by simp)
  have p178 := p177.mul p4
  have p179 := p63.scale 2
  have p180 := p179.lift 4
  have p181 := p180.sub p173 (by decide +kernel)
  have p182 := p178.mul p181
  have p183 := p176.scale 100000
  have p184 := p183.add p182 (by decide +kernel)
  have p185 := p170.mul p184
  have p186 := p185.scale 50000000000000000000
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p167.sub p189 (by decide +kernel)
  have p191 := p37.mul p190
  have p192 := Cert.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p193 := p192.mul p4
  have p194 := p193.mul p0
  have p195 := p158.sub p47 (by decide +kernel)
  have p196 := p195.lift 2
  have p197 := p196.sub p162 (by decide +kernel)
  have p198 := p194.mul p197
  have p199 := p191.lift 2
  have p200 := p198.scale 10000000000000000000000000
  have p201 := p200.lift 0
  have p202 := p201.lift 1
  have p203 := p202.lift 4
  have p204 := p199.add p203 (by decide +kernel)
  have p205 := p115.scale 1000000000000000
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 4
  have p209 := p208.add p204 (by decide +kernel)
  have p210 := hr 3
  have p211 := Cert.atom (x:=t) (s:=s) (b:=b) drive 1 (↑drive) (by simp)
  have p212 := p211.mul p4
  have p213 := p7.sub p212 (by decide +kernel)
  have p214 := p213.mul p94
  have p215 := p212.mul p67
  have p216 := p214.scale 1000000000
  have p217 := p216.lift 0
  have p218 := p215.lift 1
  have p219 := p217.add p218 (by decide +kernel)
  have p220 := p210.mul p219
  have p221 := p11.add p85 (by decide +kernel)
  have p222 := Cert.atom (x:=t) (s:=s) (b:=b) damp 1 (↑damp) (by simp)
  have p223 := p222.mul p4
  have p224 := p223.mul p37
  have p225 := p7.sub p117 (by decide +kernel)
  have p226 := p224.mul p225
  have p227 := p138.scale 20000000000000000000
  have p228 := p227.lift 0
  have p229 := p228.sub p226 (by decide +kernel)
  have p230 := p50.mul p229
  have p231 := p221.scale 10000000000000000000000000
  have p232 := p231.lift 0
  have p233 := p232.lift 1
  have p234 := p233.sub p230 (by decide +kernel)
  have p235 := p220.mul p234
  have p236 := p209.scale 10000000000
  have p237 := p236.lift 1
  have p238 := p237.lift 3
  have p239 := p235.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 4
  have p242 := p238.add p241 (by decide +kernel)
  have p243 := p45.mul p242
  have p244 := p169.mul p37
  have p245 := p7.lift 4
  have p246 := p245.sub p146 (by decide +kernel)
  have p247 := p41.mul p246
  have p248 := p11.mul p220
  have p249 := p247.scale 100000
  have p250 := p249.lift 1
  have p251 := p250.lift 3
  have p252 := p248.lift 2
  have p253 := p252.lift 4
  have p254 := p251.add p253 (by decide +kernel)
  have p255 := p244.mul p254
  have p256 := p255.scale 1000000000000000000000000000000
  have p257 := p256.lift 0
  have p258 := p257.lift 1
  have p259 := p258.lift 2
  have p260 := p259.lift 2
  have p261 := p243.sub p260 (by decide +kernel)
  refine p261.yes (m:=320) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check1 (surplus prize al bl ar br levy : ℕ) (B : Block 5) : Bool :=
  let b := 84
  let a0 := Pack.const surplus
  let a1 := Pack.const 1
  let a2 := a0.times a1
  let a3 := Pack.const prize
  let a4 := a3.times a1
  let a5 := a2.minus a4
  let a6 := Pack.const al
  let a7 := a6.times a1
  let a8 := Pack.const bl
  let a9 := a8.times a1
  let a10 := Pack.aff b 2 (B 1).1 (B 1).2
  let a11 := a9.times a10
  let a12 := a7.times (Pack.const 100000)
  let a13 := a12.times (Pack.aff b 2 1 1)
  let a14 := a13.plus a11
  let a15 := Pack.const 1
  let a16 := Pack.aff b 4 (B 0).1 (B 0).2
  let a17 := a15.times (Pack.const 100000)
  let a18 := a17.times (Pack.aff b 4 1 1)
  let a19 := a18.minus a16
  let a20 := a14.times a19
  let a21 := Pack.const ar
  let a22 := a21.times a1
  let a23 := Pack.const br
  let a24 := a23.times a1
  let a25 := a24.times a10
  let a26 := a22.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 2 1 1)
  let a28 := a27.plus a25
  let a29 := a28.times a16
  let a30 := a20.plus a29
  let a31 := a5.times a30
  let a32 := Pack.const levy
  let a33 := a32.times a1
  let a34 := Pack.aff b 1 (B 2).1 (B 2).2
  let a35 := a33.times a34
  let a36 := a31.times (Pack.aff b 1 1 1)
  let a37 := a35.times (Pack.const 10000000000)
  let a38 := a37.times (Pack.aff b 4 1 1)
  let a39 := a38.times (Pack.aff b 2 1 1)
  let a40 := a36.minus a39
  Pack.pass b 8 a40

lemma check1_ok (surplus prize al bl ar br levy : ℕ) : Proves 5 100000 (check1 surplus prize al bl ar br levy) (fun u => 0 ≤ (cv surplus-cv prize)*(mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1))-cv levy*u 2) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![4,2,1,1,1]
  let b := 84
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) surplus 1 (↑surplus) (by simp)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p2 := p0.mul p1
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) prize 1 (↑prize) (by simp)
  have p4 := p3.mul p1
  have p5 := p2.sub p4 (by decide +kernel)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) al 1 (↑al) (by simp)
  have p7 := p6.mul p1
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) bl 1 (↑bl) (by simp)
  have p9 := p8.mul p1
  have p10 := hr 1
  have p11 := p9.mul p10
  have p12 := p7.scale 100000
  have p13 := p12.lift 1
  have p14 := p13.add p11 (by decide +kernel)
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p16 := hr 0
  have p17 := p15.scale 100000
  have p18 := p17.lift 0
  have p19 := p18.sub p16 (by decide +kernel)
  have p20 := p14.mul p19
  have p21 := Cert.atom (x:=t) (s:=s) (b:=b) ar 1 (↑ar) (by simp)
  have p22 := p21.mul p1
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) br 1 (↑br) (by simp)
  have p24 := p23.mul p1
  have p25 := p24.mul p10
  have p26 := p22.scale 100000
  have p27 := p26.lift 1
  have p28 := p27.add p25 (by decide +kernel)
  have p29 := p28.mul p16
  have p30 := p20.add p29 (by decide +kernel)
  have p31 := p5.mul p30
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p33 := p32.mul p1
  have p34 := hr 2
  have p35 := p33.mul p34
  have p36 := p31.lift 2
  have p37 := p35.scale 10000000000
  have p38 := p37.lift 0
  have p39 := p38.lift 1
  have p40 := p36.sub p39 (by decide +kernel)
  refine p40.yes (m:=8) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check2 (slope valx award prize al bl ar br : ℕ) (B : Block 5) : Bool :=
  let b := 123
  let a0 := Pack.const 2
  let a1 := Pack.const slope
  let a2 := Pack.const 1
  let a3 := a1.times a2
  let a4 := a0.times a3
  let a5 := Pack.const valx
  let a6 := a5.times a2
  let a7 := a4.times a6
  let a8 := Pack.const award
  let a9 := a8.times a2
  let a10 := a7.times a9
  let a11 := a10.times a10
  let a12 := Pack.const prize
  let a13 := a12.times a2
  let a14 := a13.times a13
  let a15 := Pack.const 1
  let a16 := Pack.const al
  let a17 := a16.times a2
  let a18 := Pack.const bl
  let a19 := a18.times a2
  let a20 := Pack.aff b 2 (B 1).1 (B 1).2
  let a21 := a19.times a20
  let a22 := a17.times (Pack.const 100000)
  let a23 := a22.times (Pack.aff b 2 1 1)
  let a24 := a23.plus a21
  let a25 := Pack.aff b 4 (B 0).1 (B 0).2
  let a26 := a15.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 4 1 1)
  let a28 := a27.minus a25
  let a29 := a24.times a28
  let a30 := Pack.const ar
  let a31 := a30.times a2
  let a32 := Pack.const br
  let a33 := a32.times a2
  let a34 := a33.times a20
  let a35 := a31.times (Pack.const 100000)
  let a36 := a35.times (Pack.aff b 2 1 1)
  let a37 := a36.plus a34
  let a38 := a37.times a25
  let a39 := a29.plus a38
  let a40 := a15.times (Pack.const 1000000000000000)
  let a41 := a40.times (Pack.aff b 4 1 1)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a42.minus a39
  let a44 := Pack.aff b 1 (B 2).1 (B 2).2
  let a45 := a43.times (Pack.aff b 1 1 1)
  let a46 := a44.times (Pack.const 10000000000)
  let a47 := a46.times (Pack.aff b 4 1 1)
  let a48 := a47.times (Pack.aff b 2 1 1)
  let a49 := a45.minus a48
  let a50 := a14.times a49
  let a51 := a11.times (Pack.aff b 4 1 1)
  let a52 := a51.times (Pack.aff b 2 1 1)
  let a53 := a52.times (Pack.aff b 1 1 1)
  let a54 := a50.times (Pack.const 100000)
  let a55 := a53.minus a54
  Pack.pass b 8 a55

lemma check2_ok (slope valx award prize al bl ar br : ℕ) : Proves 5 100000 (check2 slope valx award prize al bl ar br) (fun u => 0 ≤ 2*cv slope*cv valx*cv award*(2*cv slope*cv valx*cv award)-cv prize*cv prize*(1-(mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1))-u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![4,2,1,1,1]
  let b := 123
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) slope 1 (↑slope) (by simp)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p3 := p1.mul p2
  have p4 := p0.mul p3
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) valx 1 (↑valx) (by simp)
  have p6 := p5.mul p2
  have p7 := p4.mul p6
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) award 1 (↑award) (by simp)
  have p9 := p8.mul p2
  have p10 := p7.mul p9
  have p11 := p10.mul p10
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) prize 1 (↑prize) (by simp)
  have p13 := p12.mul p2
  have p14 := p13.mul p13
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p16 := Cert.atom (x:=t) (s:=s) (b:=b) al 1 (↑al) (by simp)
  have p17 := p16.mul p2
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) bl 1 (↑bl) (by simp)
  have p19 := p18.mul p2
  have p20 := hr 1
  have p21 := p19.mul p20
  have p22 := p17.scale 100000
  have p23 := p22.lift 1
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := hr 0
  have p26 := p15.scale 100000
  have p27 := p26.lift 0
  have p28 := p27.sub p25 (by decide +kernel)
  have p29 := p24.mul p28
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) ar 1 (↑ar) (by simp)
  have p31 := p30.mul p2
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) br 1 (↑br) (by simp)
  have p33 := p32.mul p2
  have p34 := p33.mul p20
  have p35 := p31.scale 100000
  have p36 := p35.lift 1
  have p37 := p36.add p34 (by decide +kernel)
  have p38 := p37.mul p25
  have p39 := p29.add p38 (by decide +kernel)
  have p40 := p15.scale 1000000000000000
  have p41 := p40.lift 0
  have p42 := p41.lift 1
  have p43 := p42.sub p39 (by decide +kernel)
  have p44 := hr 2
  have p45 := p43.lift 2
  have p46 := p44.scale 10000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p45.sub p48 (by decide +kernel)
  have p50 := p14.mul p49
  have p51 := p11.lift 0
  have p52 := p51.lift 1
  have p53 := p52.lift 2
  have p54 := p50.scale 100000
  have p55 := p53.sub p54 (by decide +kernel)
  refine p55.yes (m:=8) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Range where
  al : ℕ
  bl : ℕ
  ar : ℕ
  br : ℕ
  fee : ℕ
  damp : ℕ
  width : ℕ
  credit : ℕ
  fine : ℕ
  slope : ℕ
  mult : ℕ
  surplus : ℕ
  offset : ℕ
  award : ℕ

structure Move where
  weight : ℕ
  testx : ℕ
  valx : ℕ
  opt : ℕ
  toll : ℕ
  drive : ℕ
  prize : ℕ
  levy : ℕ

def Range.ck0 (r : Range) (g : Move) (B : Block 3) :=
  check0 r.offset g.toll g.testx r.al r.bl r.ar r.br r.slope r.award r.fee r.mult r.width r.surplus r.credit r.fine g.valx g.prize g.weight g.opt g.levy g.drive r.damp (extend B)


def Range.ck1 (r : Range) (g : Move) (B : Block 3) :=
  check1 r.surplus g.prize r.al r.bl r.ar r.br g.levy (extend B)


def Range.ck2 (r : Range) (g : Move) (B : Block 3) :=
  check2 r.slope g.valx r.award g.prize r.al r.bl r.ar r.br (extend B)


lemma extend_in {B : Block 3} {y : Fin 3 → ℝ} (d : Inside 100000 B y)
    (ne : 0 ≤ E) (ue : E ≤ 1) (nu : 0 ≤ u) (uu : u ≤ 1) :
    Inside 100000 (extend B) ![y 0,y 1,y 2,E,u] := by
  intro i
  fin_cases i
  · exact d 0
  · exact d 1
  · exact d 2
  all_goals norm_num [extend] <;> constructor <;> linarith

def Range.accept (r : Range) (p : ℕ → Move) (B : Block 3) (i : ℕ) :=
  let g := p i
  decide (g.weight ≤ g.testx ∧ 0 < g.testx ∧ g.testx ≤ 100000 ∧ g.valx ≤ 100000 ∧
    g.opt ≤ 100000 ∧ g.drive ≤ 100000 ∧ g.levy ≤ r.surplus) &&
    r.ck0 g B && r.ck1 g B && r.ck2 g B

lemma cv_pos {a : ℕ} (h : 0 < a) : 0 < cv a := by unfold cv; positivity
lemma cv_n (a : ℕ) : 0 ≤ cv a := by unfold cv; positivity
lemma cv_m {a b : ℕ} (h : a ≤ b) : cv a ≤ cv b :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by norm_num)
lemma cv_u {a : ℕ} (h : a ≤ 100000) : cv a ≤ 1 :=
  (cv_m h).trans_eq (by norm_num [cv])

def Range.goal (r : Range) (v z f : ℝ) :=
  Pointwise z (mix (cv r.al) (cv r.bl) (cv r.ar) (cv r.br) v z)
    (cv r.width-1.9*z*z) (cv r.fee) (cv r.damp) (cv r.credit-cv r.fine*z)
    (cv r.slope) (cv r.mult) (cv r.surplus) (cv r.offset) (cv r.award) f

lemma Range.sound (r : Range) (p : ℕ → Move) (y : Fin 3 → ℝ) (B : Block 3) (i : ℕ)
    (h : Inside 100000 B y) (t : r.accept p B i = true) : r.goal (y 0) (y 1) (y 2) := by
  let g := p i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨w0,w1,w2,w3,w4,w5,w6⟩,h0⟩,h1⟩,h2⟩ := t
  have d := extend_in h le_rfl zero_le_one le_rfl zero_le_one
  refine ⟨cv g.weight,cv g.testx,cv g.valx,cv g.opt,cv g.toll,cv g.prize,cv g.levy,
    cv_n _,cv_m w0,cv_pos w1,cv_u w2,cv_n _,cv_u w3,cv_n _,cv_u w4,
    cv_n _,cv_n _,cv_n _,cv_m w6,?_,?_,?_⟩
  · simpa using check1_ok r.surplus g.prize r.al r.bl r.ar r.br g.levy _ _ d h1
  · simpa using check2_ok r.slope g.valx r.award g.prize r.al r.bl r.ar r.br _ _ d h2
  intro E u ne ue u' nu uu
  obtain ⟨b,nb,ub,e⟩ := choose_scale (cv_n g.drive) (cv_u w5) ne ue u'
  rw [e]
  simpa using check0_ok r.offset g.toll g.testx r.al r.bl r.ar r.br r.slope r.award
    r.fee r.mult r.width r.surplus r.credit r.fine g.valx g.prize g.weight g.opt g.levy
    g.drive r.damp _ _ (extend_in h nb ub nu uu) h0


def box (l h a b : ℕ) : Block 3 := ![(l,h),(a,b),(0,100000)]

lemma Range.covers (r : Range) (p : ℕ → Move) (t : Tree 3) (l h a b : ℕ)
    (m : r.slope ≤ 100000+r.offset+r.mult)
    (ok : t.run (r.accept p) (box l h a b) = true)
    (lv : cv l ≤ v) (hv : v ≤ cv h) (lz : cv a ≤ z) (hz : z ≤ cv b) :
    Cover z (mix (cv r.al) (cv r.bl) (cv r.ar) (cv r.br) v z)
      (cv r.width-1.9*z*z) (cv r.fee) (cv r.damp) (cv r.credit-cv r.fine*z) := by
  refine ⟨cv r.slope,cv r.mult,cv r.surplus,cv r.offset,cv r.award,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_,?_⟩
  · refine (cv_m m).trans ?_
    unfold cv
    push_cast
    linarith
  intro f nf uf
  have w : Inside 100000 (box l h a b) ![v,z,f] := by
    unfold cv at lv hv lz hz
    intro i
    fin_cases i <;> norm_num [box] <;> constructor <;> linarith
  simpa [Range.goal] using Tree.good (P:=fun y => r.goal (y 0) (y 1) (y 2)) (r.sound p) t w ok

end Cascade

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}

def lower1Rule : Range := ⟨0,135000,0,400100,101460,65000,2800,105000,0,84833,7093,0,0,0⟩

def lower1Choice : ℕ → Move
  | 0 => ⟨0,100000,73333,7747,0,0,0,0⟩
  | 1 => ⟨2696,2696,70000,4467,0,0,0,0⟩
  | 2 => ⟨6357,6357,66667,1631,0,0,0,0⟩
  | 3 => ⟨20000,20000,70000,1890,0,0,0,0⟩
  | 4 => ⟨24296,24296,66667,425,0,0,0,0⟩
  | 5 => ⟨40000,40000,66667,0,0,0,0,0⟩
  | 6 => ⟨60000,60000,66667,0,0,0,0,0⟩
  | 7 => ⟨87879,87879,56667,0,0,0,0,0⟩
  | 8 => ⟨100000,100000,30000,100000,0,0,0,0⟩
  | 9 => ⟨100000,100000,10000,0,0,0,0,0⟩
  | _ => ⟨100000,100000,5146,0,0,0,0,0⟩

def lower1Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.leaf 2))
            (.fork 2 4687 (.leaf 3) (.leaf 4)))
          (.fork 2 9375 (.leaf 5) (.leaf 6)))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))

theorem lower1Run : lower1Tree.run (lower1Rule.accept lower1Choice) (box 0 50000 5000 7000) = true := by
  decide +kernel

def lower2Rule : Range := ⟨0,135000,0,400100,101460,65000,2800,105000,0,91253,14249,0,9289,0⟩

def lower2Choice : ℕ → Move
  | 0 => ⟨0,100000,78374,0,0,0,0,0⟩
  | 1 => ⟨5171,5171,79982,0,20000,100000,0,0⟩
  | 2 => ⟨12192,12192,77993,0,20000,100000,0,0⟩
  | 3 => ⟨24387,24387,75615,0,20000,100000,0,0⟩
  | 4 => ⟨60000,60000,72459,0,60000,0,0,0⟩
  | 5 => ⟨100000,100000,60000,0,60000,0,0,0⟩
  | 6 => ⟨100000,100000,40000,100000,20000,0,0,0⟩
  | _ => ⟨100000,100000,12276,0,0,0,0,0⟩

def lower2Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125 (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3))
          (.leaf 4))
        (.leaf 5))
      (.leaf 6))
    (.leaf 7))

theorem lower2Run : lower2Tree.run (lower2Rule.accept lower2Choice) (box 50000 100000 5000 7000) = true := by
  decide +kernel

theorem lower (nv : 0 ≤ v) (uv : v ≤ 1) (lz : 0.05 ≤ z) (uz : z ≤ 0.07) :
    Cover z (mix 0 1.35 0 4.001 v z) (0.028-1.9*z*z) 1.0146 0.65 (1.05-0*z) := by
  rcases le_total v 0.5 with e0|e0
  · have ans := Range.covers (v:=v) (z:=z) lower1Rule lower1Choice lower1Tree 0 50000 5000 7000
      (by decide +kernel) lower1Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
    norm_num [lower1Rule,cv] at ans ⊢
    exact ans
  · have ans := Range.covers (v:=v) (z:=z) lower2Rule lower2Choice lower2Tree 50000 100000 5000 7000
      (by decide +kernel) lower2Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
    norm_num [lower2Rule,cv] at ans ⊢
    exact ans

def edge1Rule : Range := ⟨0,135000,22000,0,101460,65000,2800,105000,0,84347,11539,0,0,0⟩

def edge1Choice : ℕ → Move
  | 0 => ⟨0,100000,76667,730,0,0,0,0⟩
  | 1 => ⟨7292,7292,73333,0,0,0,0,0⟩
  | 2 => ⟨17193,17193,73333,462,0,0,0,0⟩
  | 3 => ⟨33777,33777,70000,0,0,0,0,0⟩
  | 4 => ⟨47287,47287,70000,0,0,0,0,0⟩
  | 5 => ⟨67553,67553,66667,0,0,0,0,0⟩
  | 6 => ⟨100000,100000,65012,0,0,0,0,0⟩
  | 7 => ⟨100000,100000,46667,0,0,0,0,0⟩
  | 8 => ⟨100000,100000,33333,100000,0,0,0,0⟩
  | 9 => ⟨100000,100000,16667,0,0,0,0,0⟩
  | _ => ⟨100000,100000,7229,0,0,0,0,0⟩

def edge1Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125 (.fork 2 1562 (.leaf 0) (.leaf 1)) (.leaf 2))
          (.fork 2 9375 (.leaf 3) (.leaf 4)))
        (.fork 2 18750 (.leaf 5) (.leaf 6)))
      (.fork 2 37500 (.leaf 7) (.leaf 8)))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))

theorem edge1Run : edge1Tree.run (edge1Rule.accept edge1Choice) (box 0 100000 7000 11500) = true := by
  decide +kernel

theorem edge (nv : 0 ≤ v) (uv : v ≤ 1) (lz : 0.07 ≤ z) (uz : z ≤ 0.115) :
    Cover z (mix 0 1.35 0.22 0 v z) (0.028-1.9*z*z) 1.0146 0.65 (1.05-0*z) := by
  have ans := Range.covers (v:=v) (z:=z) edge1Rule edge1Choice edge1Tree 0 100000 7000 11500
    (by decide +kernel) edge1Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
    (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
  norm_num [edge1Rule,cv] at ans ⊢
  exact ans

def peak1Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,94256,0,4047,19210,2354⟩

def peak1Choice : ℕ → Move
  | 0 => ⟨0,100000,75902,143,0,0,3813,4047⟩
  | 1 => ⟨3632,3632,75110,140,0,0,3792,3591⟩
  | 2 => ⟨6054,6054,74317,0,0,0,3772,2582⟩
  | 3 => ⟨9993,9993,74324,241,0,100000,3791,1802⟩
  | 4 => ⟨14277,14277,73135,167,0,100000,3750,1394⟩
  | 5 => ⟨23561,23561,72350,0,0,100000,3749,1048⟩
  | 6 => ⟨39677,39677,69172,0,20000,0,3623,994⟩
  | 7 => ⟨90000,90000,70001,0,60000,100000,3749,524⟩
  | 8 => ⟨100000,100000,53333,0,60000,0,2924,988⟩
  | 9 => ⟨100000,100000,33333,0,20000,0,2031,887⟩
  | 10 => ⟨100000,100000,22427,0,0,0,1880,762⟩
  | 11 => ⟨100000,100000,15344,0,0,0,0,0⟩
  | _ => ⟨100000,100000,10000,0,0,0,0,0⟩

def peak1Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.fork 2 2343 (.leaf 2) (.leaf 3)))
            (.fork 2 4687 (.leaf 4) (.leaf 5)))
          (.fork 2 9375 (.leaf 6) (.leaf 7)))
        (.leaf 8))
      (.leaf 9))
    (.fork 2 75000 (.fork 2 62500 (.leaf 10) (.leaf 11)) (.leaf 12)))

theorem peak1Run : peak1Tree.run (peak1Rule.accept peak1Choice) (box 0 50000 7000 7900) = true := by
  decide +kernel

def peak2Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,88450,5821,8593,12587,4382⟩

def peak2Choice : ℕ → Move
  | 0 => ⟨0,100000,80000,232,0,0,7021,8593⟩
  | 1 => ⟨711,711,79827,305,0,0,7015,8593⟩
  | 2 => ⟨1424,1424,79530,166,0,0,6997,8593⟩
  | 3 => ⟨2798,2798,79134,0,0,0,6980,8593⟩
  | 4 => ⟨4618,4618,78738,0,0,0,6963,8593⟩
  | 5 => ⟨6598,6598,78143,0,0,0,6928,8593⟩
  | 6 => ⟨9239,9239,78150,107,0,0,6964,8593⟩
  | 7 => ⟨11880,11880,77357,0,0,0,6929,8593⟩
  | 8 => ⟨14520,14520,76667,0,0,0,6904,7927⟩
  | 9 => ⟨17159,17159,76667,0,0,0,6940,6650⟩
  | 10 => ⟨30000,30000,76579,0,20000,0,6970,5712⟩
  | 11 => ⟨38918,38918,76190,0,20000,0,6972,4565⟩
  | 12 => ⟨47566,47566,75405,0,20000,0,6977,3792⟩
  | 13 => ⟨90000,90000,75427,0,60000,0,7058,2701⟩
  | 14 => ⟨100000,100000,58700,0,60000,0,5622,2614⟩
  | 15 => ⟨100000,100000,36667,0,20000,0,3904,2063⟩
  | 16 => ⟨100000,100000,23053,0,0,0,3377,1836⟩
  | 17 => ⟨100000,100000,18341,0,0,0,3611,0⟩
  | 18 => ⟨100000,100000,16667,0,0,0,0,0⟩
  | _ => ⟨100000,100000,10000,0,0,0,0,0⟩

def peak2Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781
                (.fork 2 390 (.fork 2 195 (.leaf 0) (.leaf 1)) (.leaf 2))
                (.fork 2 1171 (.leaf 3) (.leaf 4)))
              (.fork 2 2343 (.leaf 5) (.leaf 6)))
            (.fork 2 4687 (.fork 2 3906 (.leaf 7) (.leaf 8)) (.fork 2 5468 (.leaf 9) (.leaf 10))))
          (.fork 2 9375 (.fork 2 7812 (.leaf 11) (.leaf 12)) (.leaf 13)))
        (.leaf 14))
      (.leaf 15))
    (.fork 2 75000 (.fork 2 62500 (.leaf 16) (.fork 2 68750 (.leaf 17) (.leaf 18))) (.leaf 19)))

theorem peak2Run : peak2Tree.run (peak2Rule.accept peak2Choice) (box 0 25000 7900 8800) = true := by
  decide +kernel

def peak3Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,91913,1641,9261,20942,4649⟩

def peak3Choice : ℕ → Move
  | 0 => ⟨0,100000,81173,0,0,0,7978,9261⟩
  | 1 => ⟨719,719,80975,0,0,0,7969,9261⟩
  | 2 => ⟨1696,1696,80678,0,0,0,7950,9261⟩
  | 3 => ⟨3333,3333,80282,0,0,0,7932,9261⟩
  | 4 => ⟨4666,4666,80685,0,0,0,7992,9261⟩
  | 5 => ⟨6667,6667,80091,0,0,0,7954,9261⟩
  | 6 => ⟨10000,10000,79298,0,0,0,7917,9261⟩
  | 7 => ⟨14151,14151,77705,0,0,100000,7800,9127⟩
  | 8 => ⟨17295,17295,76913,0,0,100000,7763,7799⟩
  | 9 => ⟨20000,20000,76667,0,0,0,7780,6609⟩
  | 10 => ⟨30000,30000,76927,0,20000,0,7850,5508⟩
  | 11 => ⟨33361,33361,75738,0,20000,0,7772,4651⟩
  | 12 => ⟨66785,66785,76553,0,60000,0,7946,3422⟩
  | 13 => ⟨100000,100000,73375,0,130000,0,7705,3037⟩
  | 14 => ⟨100000,100000,61448,0,60000,0,6610,2587⟩
  | 15 => ⟨100000,100000,36667,0,20000,0,4405,2369⟩
  | 16 => ⟨100000,100000,21001,0,0,0,3547,2230⟩
  | 17 => ⟨100000,100000,16289,0,0,0,3846,0⟩
  | 18 => ⟨100000,100000,13947,0,0,0,0,0⟩
  | _ => ⟨100000,100000,7200,0,0,0,0,0⟩

def peak3Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781
                (.fork 2 390 (.fork 2 195 (.leaf 0) (.leaf 1)) (.leaf 2))
                (.fork 2 1171 (.leaf 3) (.leaf 4)))
              (.fork 2 2343 (.leaf 5) (.leaf 6)))
            (.fork 2 4687 (.fork 2 3906 (.leaf 7) (.leaf 8)) (.fork 2 5468 (.leaf 9) (.leaf 10))))
          (.fork 2 9375 (.fork 2 7812 (.leaf 11) (.leaf 12)) (.leaf 13)))
        (.leaf 14))
      (.leaf 15))
    (.fork 2 75000 (.fork 2 62500 (.leaf 16) (.fork 2 68750 (.leaf 17) (.leaf 18))) (.leaf 19)))

theorem peak3Run : peak3Tree.run (peak3Rule.accept peak3Choice) (box 25000 50000 7900 8800) = true := by
  decide +kernel

def peak4Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,101434,0,5228,26816,2464⟩

def peak4Choice : ℕ → Move
  | 0 => ⟨0,100000,77797,0,0,0,4490,5228⟩
  | 1 => ⟨2042,2042,77400,0,0,100000,4479,5228⟩
  | 2 => ⟨4817,4817,76667,0,0,100000,4448,5228⟩
  | 3 => ⟨11359,11359,76667,0,20000,100000,4472,5228⟩
  | 4 => ⟨20000,20000,74031,0,20000,100000,4365,4603⟩
  | 5 => ⟨80000,80000,74846,0,300000,0,4461,3068⟩
  | 6 => ⟨100000,100000,66083,0,300000,0,3983,2490⟩
  | 7 => ⟨100000,100000,53371,0,130000,0,3374,1854⟩
  | 8 => ⟨100000,100000,33333,0,60000,0,2356,1436⟩
  | 9 => ⟨100000,100000,18523,0,20000,0,1851,0⟩
  | 10 => ⟨100000,100000,13333,0,20000,0,0,0⟩
  | _ => ⟨100000,100000,5600,0,0,0,0,0⟩

def peak4Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562 (.fork 2 781 (.fork 2 390 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3))
            (.fork 2 4687 (.leaf 4) (.leaf 5)))
          (.leaf 6))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.fork 2 62500 (.leaf 9) (.leaf 10)) (.leaf 11)))

theorem peak4Run : peak4Tree.run (peak4Rule.accept peak4Choice) (box 50000 100000 7000 7900) = true := by
  decide +kernel

def peak5Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,95622,0,10236,23571,5050⟩

def peak5Choice : ℕ → Move
  | 0 => ⟨0,100000,76667,0,0,0,8654,10236⟩
  | 1 => ⟨1783,1783,76667,0,0,100000,8677,10236⟩
  | 2 => ⟨4130,4130,77603,0,0,100000,8807,10236⟩
  | 3 => ⟨6817,6817,78807,0,20000,100000,8968,10236⟩
  | 4 => ⟨8764,8764,77611,0,20000,100000,8856,10236⟩
  | 5 => ⟨10712,10712,76415,0,20000,100000,8743,10236⟩
  | 6 => ⟨13638,13638,75820,0,20000,100000,8699,10236⟩
  | 7 => ⟨17536,17536,74227,0,20000,100000,8563,10236⟩
  | 8 => ⟨21432,21432,71835,0,20000,100000,8334,10236⟩
  | 9 => ⟨35193,35193,76642,0,60000,0,8942,6343⟩
  | 10 => ⟨40610,40610,75849,0,60000,0,8901,5725⟩
  | 11 => ⟨70000,70000,71482,0,130000,0,8437,3857⟩
  | 12 => ⟨100000,100000,55570,0,130000,0,6888,3589⟩
  | 13 => ⟨100000,100000,32546,0,60000,0,4527,3060⟩
  | 14 => ⟨100000,100000,19122,0,20000,0,3834,0⟩
  | 15 => ⟨100000,100000,15240,0,20000,0,0,0⟩
  | _ => ⟨100000,100000,4800,0,0,0,0,0⟩

def peak5Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781 (.fork 2 390 (.leaf 0) (.leaf 1)) (.fork 2 1171 (.leaf 2) (.leaf 3)))
              (.fork 2 2343 (.fork 2 1952 (.leaf 4) (.leaf 5)) (.leaf 6)))
            (.fork 2 4687 (.fork 2 3906 (.leaf 7) (.leaf 8)) (.fork 2 5468 (.leaf 9) (.leaf 10))))
          (.leaf 11))
        (.leaf 12))
      (.leaf 13))
    (.fork 2 75000 (.fork 2 62500 (.leaf 14) (.leaf 15)) (.leaf 16)))

theorem peak5Run : peak5Tree.run (peak5Rule.accept peak5Choice) (box 50000 100000 7900 8800) = true := by
  decide +kernel

def peak6Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,86002,4822,10613,12727,5110⟩

def peak6Choice : ℕ → Move
  | 0 => ⟨0,100000,81700,483,0,0,8130,10613⟩
  | 1 => ⟨1504,1504,80504,0,0,0,8031,10613⟩
  | 2 => ⟨3547,3547,80709,0,0,0,8072,10613⟩
  | 3 => ⟨5912,5912,80000,0,0,0,8042,10613⟩
  | 4 => ⟨8279,8279,79124,0,0,0,7995,10613⟩
  | 5 => ⟨12548,12548,80000,0,0,0,8126,10613⟩
  | 6 => ⟨15336,15336,79138,0,0,0,8080,10613⟩
  | 7 => ⟨18124,18124,77546,0,0,0,7960,10613⟩
  | 8 => ⟨28089,28089,77751,0,20000,0,8024,9721⟩
  | 9 => ⟨30000,30000,76555,0,20000,0,7922,9472⟩
  | 10 => ⟨31966,31966,75358,0,20000,0,7819,9257⟩
  | 11 => ⟨33902,33902,74162,0,20000,0,7716,9064⟩
  | 12 => ⟨35839,35839,72966,0,20000,0,7612,8896⟩
  | 13 => ⟨37776,37776,71770,0,20000,0,7508,8744⟩
  | 14 => ⟨39713,39713,71374,0,20000,0,7488,8382⟩
  | 15 => ⟨40000,40000,70977,0,20000,0,7467,8054⟩
  | 16 => ⟨40000,40000,71182,0,20000,0,7509,7284⟩
  | 17 => ⟨41089,41089,71189,0,20000,0,7553,6628⟩
  | 18 => ⟨50000,50000,69597,0,20000,0,7426,6410⟩
  | 19 => ⟨50000,50000,68408,0,20000,0,7342,5756⟩
  | 20 => ⟨100000,100000,66844,0,60000,0,7259,3935⟩
  | 21 => ⟨100000,100000,60503,0,20000,0,6908,3260⟩
  | 22 => ⟨100000,100000,36667,0,20000,0,4426,2722⟩
  | 23 => ⟨100000,100000,24826,0,0,0,4123,0⟩
  | 24 => ⟨100000,100000,21700,0,0,0,4844,0⟩
  | 25 => ⟨100000,100000,18529,0,0,0,0,0⟩
  | 26 => ⟨100000,100000,16973,0,0,0,0,0⟩
  | _ => ⟨100000,100000,10000,0,0,0,0,0⟩

def peak6Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781 (.fork 2 390 (.leaf 0) (.leaf 1)) (.leaf 2))
              (.fork 2 2343 (.leaf 3) (.leaf 4)))
            (.fork 2 4687
              (.fork 2 3906 (.leaf 5) (.leaf 6))
              (.fork 2 5468 (.leaf 7) (.fork 2 5859 (.leaf 8) (.leaf 9)))))
          (.fork 2 9375
            (.fork 2 7812
              (.fork 2 7031 (.fork 2 6640 (.leaf 10) (.leaf 11)) (.fork 2 7421 (.leaf 12) (.leaf 13)))
              (.fork 2 8593 (.fork 2 8202 (.leaf 14) (.leaf 15)) (.leaf 16)))
            (.fork 2 10937 (.fork 2 10156 (.leaf 17) (.leaf 18)) (.leaf 19))))
        (.fork 2 18750 (.leaf 20) (.leaf 21)))
      (.leaf 22))
    (.fork 2 75000
      (.fork 2 62500 (.leaf 23) (.fork 2 68750 (.fork 2 65625 (.leaf 24) (.leaf 25)) (.leaf 26)))
      (.leaf 27)))

theorem peak6Run : peak6Tree.run (peak6Rule.accept peak6Choice) (box 0 50000 8800 10600) = true := by
  decide +kernel

def peak7Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,85036,397,20964,18519,10857⟩

def peak7Choice : ℕ → Move
  | 0 => ⟨0,100000,81097,0,0,0,17721,20964⟩
  | 1 => ⟨3458,3458,80000,0,0,100000,17578,20964⟩
  | 2 => ⟨8155,8155,79115,0,0,100000,17481,20964⟩
  | 3 => ⟨19228,19228,76667,0,20000,0,17133,17533⟩
  | 4 => ⟨62986,62986,73333,0,130000,0,16776,9583⟩
  | 5 => ⟨100000,100000,59269,100000,130000,0,14260,7670⟩
  | 6 => ⟨100000,100000,35445,0,60000,0,9608,0⟩
  | 7 => ⟨100000,100000,26667,0,20000,0,10645,0⟩
  | 8 => ⟨100000,100000,23333,0,20000,0,0,0⟩
  | 9 => ⟨100000,100000,16667,0,20000,0,0,0⟩
  | _ => ⟨100000,100000,4000,0,0,0,0,0⟩

def peak7Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125 (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3))
          (.leaf 4))
        (.leaf 5))
      (.leaf 6))
    (.fork 2 75000 (.fork 2 62500 (.fork 2 56250 (.leaf 7) (.leaf 8)) (.leaf 9)) (.leaf 10)))

theorem peak7Run : peak7Tree.run (peak7Rule.accept peak7Choice) (box 50000 100000 8800 10600) = true := by
  decide +kernel

theorem peak (nv : 0 ≤ v) (uv : v ≤ 1) (lz : 0.07 ≤ z) (uz : z ≤ 0.106) :
    Cover z (mix 0.22 0 0 4.001 v z) (0.028-1.9*z*z) 1.0146 0.65 (0.64-6.04*z) := by
  rcases le_total z 0.088 with e0|e0
  · rcases le_total v 0.5 with e1|e1
    · rcases le_total z 0.079 with e2|e2
      · have ans := Range.covers (v:=v) (z:=z) peak1Rule peak1Choice peak1Tree 0 50000 7000 7900
          (by decide +kernel) peak1Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        norm_num [peak1Rule,cv] at ans ⊢
        exact ans
      · rcases le_total v 0.25 with e3|e3
        · have ans := Range.covers (v:=v) (z:=z) peak2Rule peak2Choice peak2Tree 0 25000 7900 8800
            (by decide +kernel) peak2Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
            (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          norm_num [peak2Rule,cv] at ans ⊢
          exact ans
        · have ans := Range.covers (v:=v) (z:=z) peak3Rule peak3Choice peak3Tree 25000 50000 7900 8800
            (by decide +kernel) peak3Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
            (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          norm_num [peak3Rule,cv] at ans ⊢
          exact ans
    · rcases le_total z 0.079 with e2|e2
      · have ans := Range.covers (v:=v) (z:=z) peak4Rule peak4Choice peak4Tree 50000 100000 7000 7900
          (by decide +kernel) peak4Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        norm_num [peak4Rule,cv] at ans ⊢
        exact ans
      · have ans := Range.covers (v:=v) (z:=z) peak5Rule peak5Choice peak5Tree 50000 100000 7900 8800
          (by decide +kernel) peak5Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        norm_num [peak5Rule,cv] at ans ⊢
        exact ans
  · rcases le_total v 0.5 with e1|e1
    · have ans := Range.covers (v:=v) (z:=z) peak6Rule peak6Choice peak6Tree 0 50000 8800 10600
        (by decide +kernel) peak6Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      norm_num [peak6Rule,cv] at ans ⊢
      exact ans
    · have ans := Range.covers (v:=v) (z:=z) peak7Rule peak7Choice peak7Tree 50000 100000 8800 10600
        (by decide +kernel) peak7Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      norm_num [peak7Rule,cv] at ans ⊢
      exact ans

end Cascade

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}
open Strong Sample Infer Bits.Lamp

lemma root_credit {A D : ℝ}
    (nv : 0 ≤ v) (na : 0 ≤ A) (nh : 0 ≤ h) (cr : 0 ≤ A*A-v*v*D) :
    v*(D-h) ≤ A*Real.sqrt (max 0 (D-h)) := by
  rcases le_total (D-h) 0 with t|t
  · exact (mul_nonpos_of_nonneg_of_nonpos nv t).trans
      (mul_nonneg na (Real.sqrt_nonneg _))
  rw [max_eq_right t]
  let a := Real.sqrt (D-h)
  have an : 0 ≤ a := Real.sqrt_nonneg _
  have eq : a*a = D-h := Real.mul_self_sqrt t
  have cap : v*a ≤ A := by
    apply le_of_sq_le_sq _ na
    rw [mul_pow,pow_two a,eq]
    nlinarith only [cr,mul_nonneg (sq_nonneg v) nh]
  rw [← eq]
  change v*(a*a) ≤ A*Real.sqrt (a*a)
  rw [Real.sqrt_mul_self an,← mul_assoc]
  exact mul_le_mul_of_nonneg_right cap an

lemma split_credit (nv : 0 ≤ v) (nn : 0 ≤ n) (nm : n ≤ M)
    (px : 0 ≤ x) (ns : 0 ≤ s) (nq : 0 ≤ q) (pk : 0 ≤ k)
    (nJ : 0 ≤ J) (nh : 0 ≤ h) (common : f*(1-k-z-f-h) ≤ J)
    (fee : 0 ≤ (M-v)*k-n*f)
    (cr : 0 ≤ 2*s*x*q*(2*s*x*q)-v*v*(1-k-f)) :
    k*(v*(1-k-f)) + n*f*(1-k-z-f) ≤
      M*(J+k*h)+2*s*x*k*(q*Real.sqrt (max 0 (1-k-f-h))) := by
  have bound := root_credit nv (by positivity) nh cr
  linarith only [mul_le_mul_of_nonneg_left bound pk,mul_nonneg fee nh,
    mul_le_mul_of_nonneg_left common nn,mul_le_mul_of_nonneg_right nm nJ]


def fund (z k L R g H s m M Y q x j v n f E u : ℝ) :=
  let C := 1+z-k
  let G := 1-0.4*z
  (k-z)*(1-s*C)-(2*Y+j)*(z-0.24999*k)-s*q*q*R*C-m*L-M*H +
    (k*(s*x*(2*(C-R*f)-(1+(R-1)*k)*x)-(s*x*G-Y-m)*u+v*(1-k-f))
    +n*f*(1-k-z-f))+E*(1+2*Y+j+m-s*(G-g*k*(1-x)))

lemma clear (pk : 0 < k) (nf : 0 ≤ f) (uf : f ≤ 1) (ny : 0 ≤ Y)
    (nj : 0 ≤ j) (pt : 0 < t)
    (d : 0 ≤ cost z k L R g H s m M Y q p t x o j v n f E u) :
    k*blend 1 (Y+j/2) p t k f u o + E*share 1 (Y+j/2) p t k f ≤
      fund z k L R g H s m M Y q x j v n f E u := by
  let W := f*(1+2*Y+j)+t*k*(1-f)
  have pw : 0 < W := by
    have nu : 0 ≤ 1-f := sub_nonneg.mpr uf
    unfold W
    rcases nf.eq_or_lt with e|a
    · subst f
      simp
      positivity
    positivity
  have h : W*(fund z k L R g H s m M Y q x j v n f E u -
       (k*blend 1 (Y+j/2) p t k f u o + E*share 1 (Y+j/2) p t k f)) =
      cost z k L R g H s m M Y q p t x o j v n f E u := by
    unfold blend share bar
    rw [show (1+2*(Y+j/2))*1*f+t*k*(1-f) = W by unfold W; ring]
    have w : W*((t*k*(1-f))/W) = t*k*(1-f) := mul_div_cancel₀ _ pw.ne'
    have w' : W*(p*(1+2*(Y+j/2))*k*1/W) = p*(1+2*(Y+j/2))*k*1 := mul_div_cancel₀ _ pw.ne'
    generalize t*k*(1-f)/W = A at w ⊢
    generalize p*(1+2*(Y+j/2))*k*1/W = B at w' ⊢
    unfold cost fund
    dsimp only
    rw [show f*(1+2*Y+j)+t*k*(1-f) = W from rfl]
    linarith only [congrArg (k*p*(1-u)*·) w,congrArg (E*·) w']
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.symm ▸ d) pw)

def account (z c k L R g H s m M Y q x f E u P J h v : ℝ) :=
  (k-z)*(1-s*c)-2*Y*(z-0.24999*k)-s*q*q*R*c-m*L-M*H +
    k*(s*x*(2*(c-R*f+v)-(1+(R-1)*k)*x)-(s*x*(1-0.4*z)-Y-m)*u)
    +M*(J+k*h)+E*(1+2*Y+m-s*(1-0.4*z-g*k*(1-x)))+(1+2*Y)*P

lemma settle (edge : c+k=1+z) (pk : 0 < k) (nz : 0 ≤ z) (nj : 0 ≤ j)
    (ns : 0 ≤ s) (nx : 0 ≤ x) (ux : x ≤ 1) (top : s ≤ 1+Y+m)
    (cut : 0.24999*k+P+E ≤ z)
    (funds : k*(r+(u-min 1 u)) ≤
      fund z k L R g H s m M Y q x j v n f E (min 1 u)+(1+2*(Y+j/2))*P)
    (reward : k*(v*(1-k-f))+n*f*(1-k-z-f) ≤ M*(J+k*h)+2*s*x*k*a) :
    k*r ≤ account z c k L R g H s m M Y q x f E u P J h a := by
  have small : s*x*(1-0.4*z)-Y-m ≤ 1 := by
    linarith only [top,mul_le_of_le_one_right ns ux,mul_nonneg (mul_nonneg ns nx) nz]
  have t := mul_le_mul_of_nonneg_right small
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 u)))
  unfold account
  unfold fund at funds
  dsimp only at funds
  rw [show 1+z-k=c by linarith only [edge]] at funds
  linarith only [t,funds,reward,mul_le_mul_of_nonneg_left cut nj]

def rate (s m M Y q δ γ : ℝ) : Rates :=
  {S:=s/(1-δ),Q:=q^2,L:=m*γ,H:=M,Y:=Y}


lemma compare {A : ℝ} (pd : 0 ≤ δ) (ud : δ < 1) (nk : 0 ≤ k) (nc : 0 ≤ c)
    (ns : 0 ≤ s) (nm : 0 ≤ m) (nM : 0 ≤ M) (nf : 0 ≤ f)
    (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E) (nv : 0 ≤ v)
    (edge : c+k=1+z) (lp : γ*T ≤ L) (capH : A ≤ H)
    (m1 : 1 ≤ (1-δ)*R)
    (m2 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m3 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z-g*k*(1-x)))
    (bank : k*r ≤ account z c k L R g H s m M Y q x f (γ*E) (γ*u) P J h v) :
    let pay := rate s m M Y q δ γ
    k*(r-bill pay δ γ c k T E u h f x 0 v 0)+
      priceCap pay δ z γ c k T E P (γ*E) J F A ≤ 0+(k-z)+P+γ*E := by
  intro pay
  have d := sub_pos.mpr ud
  have eq : (1-δ)*(s/(1-δ))=s := mul_div_cancel₀ _ d.ne'
  have n := div_nonneg ns d.le
  simp only [bill,priceCap,pay,rate,sqFee,zero_mul,add_zero]
  unfold account at bank
  generalize s/(1-δ)=b at n eq ⊢
  rw [← eq] at bank
  have a₁ := mul_le_mul_of_nonneg_left m1
    (show 0 ≤ b*(2*k*x*f+k*k*x*x+q^2*c) by positivity)
  have a₂ := mul_le_mul_of_nonneg_left m2
    (show 0 ≤ b*k*x*u by positivity)
  have a₃ := mul_le_mul_of_nonneg_left m3 (mul_nonneg n ne)
  have a₄ : 0 ≤ δ*b*k*x*v := by positivity
  have a₅ := congrArg ((1-δ)*b*c*·) (show 1-c=k-z by linarith only [edge])
  linarith only [a₁,a₂,a₃,a₄,a₅,bank,mul_le_mul_of_nonneg_left lp nm,
    mul_le_mul_of_nonneg_left capH nM]


lemma covered {A : ℝ} (h : Fold.Frame δ z γ c k a T E P F)
    (nc : 0 ≤ c) (uc : c ≤ 1) (nJ : 0 ≤ J)
    (budget : 0.24999*k+P+γ*E ≤ z)
    (lp : γ*T ≤ L) (capH : A ≤ H)
    (m1 : 1 ≤ (1-δ)*R) (m2 : (1-δ)*γ*g ≤ 2*δ)
    (cov : Cover z k L R g H) :
    ∃ pay, Claim pay δ z γ 0 0 c k 0 T E P (γ*E) J F A 0 := by
  obtain ⟨s,m,M,Y,q,ns,nm,nM,ny,nq,top,pay⟩ := cov
  refine ⟨rate s m M Y q δ γ,⟨div_nonneg ns h.den.le,le_rfl,sq_nonneg _,le_rfl,
    mul_nonneg nm h.pg.le,nM,ny,le_rfl⟩,?_⟩
  intro u a f r pt
  have nf := pt.zero
  have uf := pt.full.trans uc
  obtain ⟨p,t,x,o,j,v,n,np,up,pt',ut,nx,ux,no,uo,nj,nv,nn,un,fee,cr,w⟩ := pay f nf uf
  have nu := mul_nonneg h.pg.le pt.length
  have nb := mul_nonneg h.pg.le h.ne
  have c₁ : c ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using le_max_right (1:ℝ) c
  have t₁ : 1-δ+F ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using h.deal.trans (le_max_left ..)
  have b := Bright.mixed (b:=1) (Y:=Y+j/2) pt nu nb h.np le_rfl c₁ t₁ le_rfl nf uf
    (by rw [max_eq_left uc,one_mul]) h.pk (by linarith only [h.uk])
    (by positivity) np up pt' ut no uo
  have y := clear h.pk nf uf ny nj pt'
    (w (γ*E) (min 1 (γ*u)) nb
      ((mul_le_mul_of_nonneg_left h.et h.pg.le).trans lp) (by linarith only [budget,h.np])
      (le_min zero_le_one nu) (min_le_left ..))
  let prize := q*Real.sqrt (max 0 (1-k-f-a))
  have rp : 0 ≤ prize := by unfold prize; positivity
  refine ⟨x,0,prize,0,nx,ux,le_rfl,zero_le_one,?_,by simp [rate],?_⟩
  · simp only [rate,prize,mul_pow,Real.sq_sqrt (le_max_left ..)]
    rw [show c-z+0=1-k by linarith only [h.edge]]
  have m₃ : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z-g*k*(1-x)) := by
    linarith only [h.len,mul_le_mul_of_nonneg_right m2 (mul_nonneg h.pk.le (sub_nonneg.mpr ux))]
  have common : f*(1-k-z-f-a) ≤ J := by
    rw [show 1-k-z=c+2*0-2*z by linarith only [h.edge]]
    exact pt.common
  have reward := split_credit nv nn un nx ns nq h.pk.le nJ pt.extra common fee cr
  apply compare h.pd.le h.sd h.pk.le nc ns nm nM nf nx pt.length h.ne rp h.edge
    lp capH m1 h.len m₃
  apply settle h.edge h.pk h.pz.le nj ns nx ux top budget _ reward
  linarith only [b,y]

end Cascade

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Coast
open Bits
variable {δ A H m T z d R r b t s D v : ℝ}

def pay (B : Block 1) : Bool :=
  let b := 130
  let a0 := Pack.const 49
  let a1 := Pack.const 76
  let a2 := Pack.aff b 1 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := a3.times a2
  let a5 := a0.times (Pack.const 400000000)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.times (Pack.aff b 1 1 1)
  let a8 := a7.minus a4
  let a9 := Pack.const 39
  let a10 := a8.times a9
  let a11 := Pack.const 1
  let a12 := Pack.const 2
  let a13 := a12.times a2
  let a14 := a11.times (Pack.const 500000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a10.times a16
  let a18 := Pack.const 13
  let a19 := Pack.const 231
  let a20 := a19.times a2
  let a21 := a18.times (Pack.const 1250000)
  let a22 := a21.times (Pack.aff b 1 1 1)
  let a23 := a22.minus a20
  let a24 := a17.times a23
  let a25 := a24.times a23
  let a26 := Pack.const 2
  let a27 := a26.times a23
  let a28 := Pack.const 21
  let a29 := a28.times (Pack.const 5000)
  let a30 := a29.times (Pack.aff b 1 1 1)
  let a31 := a30.minus a2
  let a32 := Pack.const 40
  let a33 := a32.times a2
  let a34 := a33.times a2
  let a35 := a31.times (Pack.const 100000)
  let a36 := a35.times (Pack.aff b 1 1 1)
  let a37 := a36.minus a34
  let a38 := a27.times (Pack.const 1000)
  let a39 := a38.times (Pack.aff b 1 1 1)
  let a40 := a39.plus a37
  let a41 := a11.times (Pack.const 100000)
  let a42 := a41.times (Pack.aff b 1 1 1)
  let a43 := a42.plus a2
  let a44 := a40.times a43
  let a45 := a44.times a37
  let a46 := a45.times (Pack.const 2000000)
  let a47 := a25.minus a46
  let a48 := Pack.const 1
  let a49 := a48.times (Pack.const 200000000000000000000000000000)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.times (Pack.aff b 1 1 1)
  let a52 := a51.times (Pack.aff b 1 1 1)
  let a53 := a52.times (Pack.aff b 1 1 1)
  let a54 := a53.times (Pack.aff b 1 1 1)
  let a55 := a47.minus a54
  Pack.pass b 6 a55

lemma pay_ok : Proves 1 100000 pay (fun u => 0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 130
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 49 25 1.96 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 76 1 76 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := p3.mul p2
  have p5 := p0.scale 400000000
  have p6 := p5.lift 0
  have p7 := p6.lift 0
  have p8 := p7.sub p4 (by decide +kernel)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 39 40 0.975 (by norm_num)
  have p10 := p8.mul p9
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p2
  have p14 := p11.scale 500000
  have p15 := p14.lift 0
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p10.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p20 := p19.mul p2
  have p21 := p18.scale 1250000
  have p22 := p21.lift 0
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := p17.mul p23
  have p25 := p24.mul p23
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p27 := p26.mul p23
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 21 20 1.05 (by norm_num)
  have p29 := p28.scale 5000
  have p30 := p29.lift 0
  have p31 := p30.sub p2 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 40 1 40 (by norm_num)
  have p33 := p32.mul p2
  have p34 := p33.mul p2
  have p35 := p31.scale 100000
  have p36 := p35.lift 0
  have p37 := p36.sub p34 (by decide +kernel)
  have p38 := p27.scale 1000
  have p39 := p38.lift 0
  have p40 := p39.add p37 (by decide +kernel)
  have p41 := p11.scale 100000
  have p42 := p41.lift 0
  have p43 := p42.add p2 (by decide +kernel)
  have p44 := p40.mul p43
  have p45 := p44.mul p37
  have p46 := p45.scale 2000000
  have p47 := p25.sub p46 (by decide +kernel)
  have p48 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100 0.01 (by norm_num)
  have p49 := p48.scale 200000000000000000000000000000
  have p50 := p49.lift 0
  have p51 := p50.lift 0
  have p52 := p51.lift 0
  have p53 := p52.lift 0
  have p54 := p53.lift 0
  have p55 := p47.sub p54 (by decide +kernel)
  refine p55.yes (m:=6) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

lemma pay_test : Tree.run (fun b _ => pay b) ((.fork 0 8500 (.leaf 0) (.leaf 0)) : Tree 1) ![(2000,15000)] = true := by decide +kernel

lemma pay_all (u : Fin 1 → ℝ) (hu : Inside 100000 ![(2000,15000)] u) :
    0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01 := by
  exact Tree.good (D:=100000) (f:=(fun b _ => pay b)) (P:=fun u => 0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01) (fun x b _ => pay_ok x b)
    _ hu pay_test

lemma pay_range (lo : 0.02 ≤ z) (hi : z ≤ 0.15) :
    0 ≤ (1.96-76*z*z)*0.975*(1-0.4*z)*(1.625-2.31*z)*(1.625-2.31*z)-(2*(1.625-2.31*z)+(1.05-z-40*z*z))*(1+z)*(1.05-z-40*z*z)-0.01 := by
  refine pay_all (fun _ => z) ?_
  intro i
  fin_cases i
  norm_num
  constructor <;> linarith

def peak (B : Block 1) : Bool :=
  let b := 85
  let a0 := Pack.const 70
  let a1 := Pack.const 5143
  let a2 := Pack.const 13
  let a3 := Pack.const 8
  let a4 := Pack.const 2
  let a5 := Pack.aff b 1 (B 0).1 (B 0).2
  let a6 := a4.times a5
  let a7 := a3.times (Pack.const 4000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := a2.times a9
  let a11 := a1.times (Pack.const 160)
  let a12 := a11.times (Pack.aff b 1 1 1)
  let a13 := a12.minus a10
  let a14 := a0.times a13
  let a15 := a14.times a5
  let a16 := a15.times a5
  let a17 := Pack.const 16
  let a18 := Pack.const 151
  let a19 := a18.times a5
  let a20 := a17.times (Pack.const 100000)
  let a21 := a20.times (Pack.aff b 1 1 1)
  let a22 := a21.minus a19
  let a23 := a13.times (Pack.const 25)
  let a24 := a22.times (Pack.const 8)
  let a25 := a23.minus a24
  let a26 := a25.times a5
  let a27 := a26.times (Pack.const 4000)
  let a28 := a27.times (Pack.aff b 1 1 1)
  let a29 := a16.plus a28
  let a30 := a9.times a5
  let a31 := a25.times (Pack.const 500)
  let a32 := a31.times (Pack.aff b 1 1 1)
  let a33 := a32.plus a30
  let a34 := a33.times a33
  let a35 := a29.times (Pack.const 12500)
  let a36 := a35.times (Pack.aff b 1 1 1)
  let a37 := a36.minus a34
  Pack.pass b 5 a37

lemma peak_ok : Proves 1 100000 peak (fun u => 0 ≤ 70*(1.0286-1.625*(0.32-2*u 0))*u 0*u 0+(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0))*u 0-(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)*(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 85
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 70 1 70 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 5143 5000 1.0286 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p4 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p5 := hr 0
  have p6 := p4.mul p5
  have p7 := p3.scale 4000
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := p2.mul p9
  have p11 := p1.scale 160
  have p12 := p11.lift 0
  have p13 := p12.sub p10 (by decide +kernel)
  have p14 := p0.mul p13
  have p15 := p14.mul p5
  have p16 := p15.mul p5
  have p17 := Cert.atom (x:=t) (s:=s) (b:=b) 16 25 0.64 (by norm_num)
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 151 25 6.04 (by norm_num)
  have p19 := p18.mul p5
  have p20 := p17.scale 100000
  have p21 := p20.lift 0
  have p22 := p21.sub p19 (by decide +kernel)
  have p23 := p13.scale 25
  have p24 := p22.scale 8
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := p25.mul p5
  have p27 := p26.scale 4000
  have p28 := p27.lift 0
  have p29 := p16.add p28 (by decide +kernel)
  have p30 := p9.mul p5
  have p31 := p25.scale 500
  have p32 := p31.lift 0
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p33.mul p33
  have p35 := p29.scale 12500
  have p36 := p35.lift 0
  have p37 := p36.sub p34 (by decide +kernel)
  refine p37.yes (m:=5) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

lemma peak_test : Tree.run (fun b _ => peak b) ((.fork 0 9250 (.leaf 0) (.leaf 0)) : Tree 1) ![(7000,11500)] = true := by decide +kernel

lemma peak_all (u : Fin 1 → ℝ) (hu : Inside 100000 ![(7000,11500)] u) :
    0 ≤ 70*(1.0286-1.625*(0.32-2*u 0))*u 0*u 0+(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0))*u 0-(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)*(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0) := by
  exact Tree.good (D:=100000) (f:=(fun b _ => peak b)) (P:=fun u => 0 ≤ 70*(1.0286-1.625*(0.32-2*u 0))*u 0*u 0+(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0))*u 0-(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)*(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)) (fun x b _ => peak_ok x b)
    _ hu peak_test

lemma peak_range (lo : 0.07 ≤ z) (hi : z ≤ 0.115) :
    0 ≤ 70*(1.0286-1.625*(0.32-2*z))*z*z+(1.0286-1.625*(0.32-2*z)-(0.64-6.04*z))*z-(1.0286-1.625*(0.32-2*z)-(0.64-6.04*z)+(0.32-2*z)*z)*(1.0286-1.625*(0.32-2*z)-(0.64-6.04*z)+(0.32-2*z)*z) := by
  refine peak_all (fun _ => z) ?_
  intro i
  fin_cases i
  norm_num
  constructor <;> linarith

structure Zone (δ A H m T z : ℝ) : Prop where
  pd : 0.00625 ≤ δ
  ud : δ ≤ 0.025
  bm : 2 ≤ m
  nt : 0 ≤ T
  na : 0 ≤ A
  safe : A+1.625*T ≤ 1
  pz : 0 < z
  nh : 0 ≤ H
  av : H+m*z ≤ A+2*δ
  pal : H+m*z ≤ δ*((m+T)^2-m)


namespace Zone
variable (h : Zone δ A H m T z)
include h
lemma nd : 0 < δ := by linarith only [h.pd]
lemma pm : 0 < m := by linarith only [h.bm]
lemma ut : T ≤ 0.62 := by linarith only [h.safe,h.na]
lemma broad : z ≤ 0.525 := by
  linarith only [h.nh,h.av,h.ud,h.safe,h.nt,mul_le_mul_of_nonneg_right h.bm h.pz.le]

lemma small : z ≤ δ*(m-1+2.31*T) := by
  have aux : T*T ≤ 0.31*m*T :=
    mul_le_mul_of_nonneg_right (by linarith only [h.ut,h.bm]) h.nt
  apply le_of_mul_le_mul_left _ h.pm
  linarith only [h.nh,h.pal,mul_le_mul_of_nonneg_left aux h.nd.le]

lemma curve : z*z ≤ δ*(A+2*δ+(-1+2.31*T)*z) := by
  linarith only [mul_le_mul_of_nonneg_left (show m*z ≤ A+2*δ by linarith only [h.nh,h.av])
    h.nd.le,mul_le_mul_of_nonneg_right h.small h.pz.le]

lemma weak : z*z ≤ δ*(1+2*δ-z-(1.625-2.31*z)*T) := by
  linarith only [h.curve,mul_le_mul_of_nonneg_left h.safe h.nd.le]

lemma range : z ≤ 0.15 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.broad]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,h.ud] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.90) h.nd.le, h.ud,
    mul_lt_mul_of_pos_left x h.pz,x]

lemma sharp (d : 70*δ ≤ 1) : z ≤ 0.115 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.range]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,d] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.914) h.nd.le, d,
    mul_lt_mul_of_pos_left x h.pz,x]

lemma uniform : H ≤ 1.05 := by
  linarith only [h.av,h.ud,h.safe,h.nt,mul_nonneg h.pm.le h.pz.le]

end Zone

lemma chord {a c e : ℝ} (pa : 0 < a) (pc : 0 ≤ c) (pd : 0 < D)
    (ht : D*T ≤ R) (nt : 0 ≤ T)
    (right : 0 < a*D*D+e*D*R-c*R*R) : 0 < a+e*T-c*T*T := by
  rcases le_total 0 (e-c*T) with l|l
  · linarith only [pa,mul_nonneg l nt]
  have p := mul_nonneg pd.le nt
  have d := sub_nonneg.mpr ht
  have r : 0 ≤ R := p.trans ht
  apply pos_of_mul_pos_right _ (mul_nonneg pd.le pd.le)
  linarith only [right,mul_nonneg (mul_nonneg (neg_nonneg.mpr l) pd.le) d,
    mul_nonneg (mul_nonneg pc r) d]

lemma bound (lz : 0.02 ≤ z) (uz : z ≤ 0.15) (nt : 0 ≤ T)
    (ut : (1.625-2.31*z)*T ≤ 1.05-z-40*z*z) :
    (2+T)*(1+z)*T <
    (1.96-1.9*(1.05-z-(1.625-2.31*z)*T))*0.975*(1-0.4*z) := by
  have p := pay_range lz uz
  have u : 0 < 1-0.4*z := by linarith
  have r := chord (a:=(1.96-1.9*(1.05-z))*0.975*(1-0.4*z))
    (c:=1+z) (e:=1.9*(1.625-2.31*z)*0.975*(1-0.4*z)-2*(1+z))
    (mul_pos (mul_pos (by linarith) (by norm_num)) u) (by linarith) (by linarith)
    ut nt (by linarith only [p])
  linarith only [r]


namespace Zone
variable (h : Zone δ A H m T z)
include h

lemma room : Fold.ask δ z T*T+1.9*z*z < 1.96*δ := by
  have d : 0 < 1-δ := by linarith only [h.ud]
  have g : 0 < 1-0.4*z := by linarith only [h.range]
  unfold Fold.ask
  rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt,div_lt_iff₀ (mul_pos d g)]
  have B : δ*(2+T)*(1+z)*T < (1.96*δ-1.9*z*z)*(0.975*(1-0.4*z)) := by
    rcases le_total z 0.02 with l|l
    · have e : (2+T)*(1+z)*T ≤ 2.62*1.02*0.62 :=
        mul_le_mul (mul_le_mul (by linarith only [h.ut]) (by linarith only [l])
          (by linarith only [h.pz]) (by norm_num)) h.ut h.nt (by norm_num)
      have v : 1.83*δ ≤ 1.96*δ-1.9*z*z := by
        linarith only [mul_le_mul l l h.pz.le (by norm_num),h.pd]
      linarith only [mul_le_mul v (show 0.975*0.992 ≤ 0.975*(1-0.4*z) by linarith only [l])
        (by norm_num) (by linarith only [v,h.nd]),mul_le_mul_of_nonneg_left e h.nd.le,h.nd]
    have j : z*z ≤ δ*(1.05-z-(1.625-2.31*z)*T) := by
      linarith only [h.weak,mul_le_mul_of_nonneg_left h.ud h.nd.le]
    have i : (1.625-2.31*z)*T ≤ 1.05-z-40*z*z := by
      apply le_of_mul_le_mul_left _ h.nd
      linarith only [j,mul_le_mul_of_nonneg_right h.ud (mul_nonneg h.pz.le h.pz.le)]
    have q := mul_lt_mul_of_pos_left (bound l h.range h.nt i) h.nd
    linarith only [q,mul_le_mul_of_nonneg_right j g.le]
  have u : 0 ≤ 1.96*δ-1.9*z*z := by
    have j : 0 ≤ δ*(2+T)*(1+z)*T := by
      have := h.nd
      have := h.pz
      have := h.nt
      positivity
    exact nonneg_of_mul_nonneg_left (j.trans B.le) (by positivity)
  linarith only [B,mul_le_mul_of_nonneg_right h.ud (mul_nonneg u g.le)]

end Zone

lemma middle {x : ℝ} (lz : 0.07 ≤ z) (uz : z ≤ 0.115)
    (ep : x*z=1.0286-1.625*(0.32-2*z)-(0.64-6.04*z)) :
    6+18*z ≤ x ∧ (x+(0.32-2*z))^2-x ≤ 70*(x*z+(0.64-6.04*z)) := by
  have p : 0 < z := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [lz,uz,ep,mul_nonneg (sub_nonneg.mpr lz) (sub_nonneg.mpr uz)]
  apply le_of_mul_le_mul_right _ (mul_pos p p)
  linarith only [peak_range lz uz,
    congrArg (fun y => y*z) ep,
    congrArg (fun y => y*z*z) ep,
    congrArg (fun y => (y+(0.32-2*z)*z)^2) ep]

lemma separation {x : ℝ} (lz : 0.07 ≤ z) (uz : z ≤ 0.115) (bm : 2 ≤ m)
    (lx : 6+18*z ≤ x) (lt : 0.32-2*z ≤ T) (step : m*z+1.625*T ≤ x*z+1.625*(0.32-2*z)) :
    (m+T)^2-m-70*m*z ≤ (x+(0.32-2*z))^2-x-70*x*z := by
  have e : m ≤ x := by
    apply le_of_mul_le_mul_right _ (show 0 < z by linarith)
    linarith
  have a : 0.929*(x-m) ≤ x+(0.32-2*z)-(m+T) := by
    linarith only [step,mul_le_mul_of_nonneg_right uz (sub_nonneg.mpr e),e]
  have b : 1+70*z ≤ 0.929*(x+(0.32-2*z)+(m+T)) := by
    linarith only [lx,bm,lt,uz]
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ x+(0.32-2*z)+(m+T) by linarith only [b,lz]),
    mul_le_mul_of_nonneg_right b (sub_nonneg.mpr e)]

lemma Zone.peak (h : Zone δ A H m T z) (d : 70*δ ≤ 1) (lz : 0.07 ≤ z)
    (lt : 2*(0.16-z) ≤ T) : H ≤ 0.64-6.04*z := by
  by_contra! l
  have uz := h.sharp d
  let x := (1.0286-1.625*(0.32-2*z)-(0.64-6.04*z))/z
  have e : x*z=1.0286-1.625*(0.32-2*z)-(0.64-6.04*z) := div_mul_cancel₀ _ h.pz.ne'
  obtain ⟨lx,up⟩ := middle lz uz e
  have se := separation lz uz h.bm lx (by linarith only [lt] : 0.32-2*z ≤ T)
    (by linarith only [h.av,h.safe,l,d,e])
  have nn : 0 ≤ (m+T)^2-m := by
    exact nonneg_of_mul_nonneg_right
      ((add_nonneg h.nh (mul_nonneg h.pm.le h.pz.le)).trans h.pal) h.nd
  linarith only [up,se,h.pal,mul_le_mul_of_nonneg_right d nn,l]

end Coast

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

namespace Coast
open Arcs Track Soft Infer Strong Fold Cascade
variable {z γ c d e T J H P K Q k A m : ℝ}

lemma ask_high (nd : 0 ≤ δ) (ud : δ < 1) (nt : 0 ≤ T) (nz : 0 ≤ z)
    (uz : z ≤ 0.15) : δ*(2+T) ≤ (1-δ)*ask δ z T := by
  have h : 0 < 1-0.4*z := by linarith
  have r := mul_pos (sub_pos.mpr ud) h
  rw [ask,← mul_div_assoc,le_div_iff₀ r]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ud.le) nd)
    (by linarith : 0 ≤ 2+T)) nz]

lemma core_price (f : Frame δ z γ c k e T K P Q)
    (s : 0.07 ≤ z) : 2.2*δ ≤ γ := by
  apply le_of_mul_le_mul_right _ f.shrink
  apply le_of_mul_le_mul_left _ f.den
  rw [← mul_assoc (1-δ) γ,f.ultra]
  have j : 2.2*(1-0.4*z) ≤ (2+T)*(1+z) := by
    linarith only [s,f.nt,mul_nonneg f.nt f.pz.le]
  linarith only [mul_le_mul_of_nonneg_left j f.pd.le,mul_nonneg (sq_nonneg δ) f.shrink.le]

lemma damp (f : Frame δ z γ c k e T K P Q) (uz : z ≤ 0.115) :
    (1-δ)*γ*0.65 ≤ 2*δ := by
  apply le_of_mul_le_mul_right _ f.shrink
  linarith only [f.ultra,mul_le_mul_of_nonneg_left
    (mul_le_mul (show 2+T ≤ 2.62 by linarith only [f.ut])
      (show 1+z ≤ 1.115 by linarith) (by linarith only [f.pz]) (by norm_num)) f.pd.le,
    mul_le_mul_of_nonneg_left uz f.pd.le,f.pd]


lemma regions (v : Zone δ A H m T z) (d : 70*δ ≤ 1)
    (lz : 0.05 ≤ z) (lk : 1.35*z ≤ k) (uk : k ≤ 4.001*z) :
    (∃ h, H ≤ h ∧ Cover z k (0.028-1.9*z*z) 1.0146 0.65 h) ∨
    (0.07 ≤ z ∧ 0.22 ≤ k ∧ T ≤ 2*(0.16-z)) := by
  rcases le_total z 0.07 with lo|hi
  · obtain ⟨x,⟨p,q⟩,e⟩ := Bits.affine_unit (And.intro lk uk)
    refine Or.inl ⟨1.05,v.uniform,?_⟩
    have h := lower p q lz lo
    rw [show mix 0 1.35 0 4.001 x z=k by simpa [mix] using e,zero_mul,sub_zero] at h
    exact h
  rcases le_total k 0.22 with sm|lg
  · obtain ⟨x,⟨p,q⟩,e⟩ := Bits.affine_unit (And.intro lk sm)
    refine Or.inl ⟨1.05,v.uniform,?_⟩
    have h := edge p q hi (v.sharp d)
    rw [show mix 0 1.35 0.22 0 x z=k by simpa [mix] using e,zero_mul,sub_zero] at h
    exact h
  rcases le_total T (2*(0.16-z)) with lt|gt
  · exact Or.inr ⟨hi,lg,lt⟩
  obtain ⟨x,⟨p,q⟩,e⟩ := Bits.affine_unit (And.intro lg uk)
  have up := v.peak d hi gt
  refine Or.inl ⟨_,up,?_⟩
  have h := Cascade.peak p q hi (by linarith only [up,v.nh])
  rw [show mix 0.22 0 0 4.001 x z=k by simpa [mix] using e] at h
  exact h


theorem quote (v : Zone δ A H m T z) (d : 70*δ ≤ 1) (cp : Cap G X a)
    (am : (a:ℝ) ≤ m) (r : Plan G X Y w l t g δ z γ 0 0 c k 0 T K P J H D)
    (var : variance Y w t ≤ δ) (req : γ = ask δ z T) :
    k ≤ 1.35*z ∧ z ≤ D.total+γ*D.defect Y w l+loss δ z T γ := by
  have sd : δ < 1 := by linarith only [v.ud]
  have pk := r.powerful (req.symm ▸ ask_high v.nd.le sd v.nt v.pz.le v.range) sd
  have frame : Frame δ z γ c k (k/z) T K P (variance Y w t) :=
    ⟨v.pd,v.ud,v.pz,v.range,r.edge,pk,div_mul_cancel₀ _ v.pz.ne',v.nt,v.ut,req,
      r.nE,r.et,r.nP,req.symm ▸ v.room,by linarith only [var],
      by linarith only [r.budget,r.nP]⟩
  rcases le_total (k/z) 1.35 with lo|hi
  · obtain ⟨a',x⟩ := frame.low (e:=0) (H:=H) lo (le_refl 0) (le_refl 0) r.nJ
    have j := r.apply_claim pk x
    rw [paid_eq] at j
    exact ⟨(div_le_iff₀ v.pz).mp lo,by simpa using j⟩
  exfalso
  rcases le_total z 0.05 with small|large
  · obtain ⟨a',x⟩ := frame.near (e:=0) (H:=H) hi small (le_refl 0) (le_refl 0) r.nJ
    linarith only [r.bad,r.apply_claim pk x]
  have lk := (le_div_iff₀ v.pz).mp hi
  have uk := (div_le_iff₀ v.pz).mp frame.ua
  have nc : c ≤ 1 := by linarith only [lk,v.pz,r.edge]
  rcases regions v d large lk uk with ⟨h,uh,u⟩|⟨lz,lk,lt⟩
  · obtain ⟨pay,p⟩ := covered frame r.nc nc r.nJ
      (by linarith only [r.budget]) (by linarith only [frame.room,d]) uh
      (by linarith only [d]) (damp frame (v.sharp d)) u
    have y := r.apply_claim pk (a:=pay) (R:=0) (by simpa using p)
    linarith only [r.bad,y]
  have cap : k ≤ 1/2 := by linarith only [uk,v.sharp d]
  have t : Chord.Range δ z γ k c T m :=
    ⟨v.nd,v.pz.le,pk,cap,r.edge,nc,by unfold Chord.slope; linarith only [v.ud,lk],
      core_price frame lz,by linarith only [v.av,v.nh,v.safe,v.nt,v.ud],lt⟩
  obtain ⟨b,u⟩ := Chord.Prune.uniform v.pd v.ud lz
    (by linarith only [v.sharp d]) lk (by linarith only [cap])
  have s := t.offer u (e:=0) (H:=H) frame.deal r.nP r.nE (le_refl 0) (le_refl 0) r.nJ
  linarith only [r.bad,Boost.apply_charge r cp am pk s]


lemma tight {q j n b S u : ℝ} (h : Savings.Gain.Data z q j n b S u)
    (sz : b+4*n ≤ 1.35*z) :
    1.94*q^2 + 0.84*(z^2-q^2) ≤ z^2+u := by
  have hi : q+3*n ≤ 1.35*z := by linarith only [h.cover,sz,h.size]
  rcases h.dichotomy with t|t
  · linarith only [t,mul_le_mul_of_nonneg_right hi h.nq,
      mul_nonneg h.nq (sub_nonneg.mpr h.row),congrArg (·*n) h.size,
      sq_nonneg q,sq_nonneg n,sq_nonneg (z-q)]
  have d : 4*j^2*n/S ≤ j*n := by
    apply (div_le_iff₀ (by linarith only [h.sig] : 0 < S)).mpr
    linarith only [mul_le_mul_of_nonneg_right (show 4*j ≤ S by
        linarith only [h.size,h.nn,h.sig,h.cap,h.row]) (mul_nonneg h.nj h.nn)]
  linarith only [t (1/2),d,congrArg (·*n) h.size,mul_le_mul_of_nonneg_right sz h.nn,
    sq_nonneg (1.35*z-q-6*n),sq_nonneg z,sq_nonneg q,mul_nonneg h.nq (sub_nonneg.mpr h.row)]

def speed (d z q : ℝ) := (2-(2.5-0.44*d)*q)*q+(1-0.16*d)*(z^2-q^2)

structure Offer (D : Arcs V W) (G : Web V) (Y : Finset V) (w l : V → ℝ)
    (δ z T d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : speed d z D.total ≤ 2*D.total-4*D.total^2+
    (z^2+D.returned G Y+gone G Y (w-D.pay))
  cost : z ≤ D.total+ask δ z T*D.defect Y w l+d*loss δ z T (ask δ z T)

lemma cheap [Fintype V] (v : D.Pattern G Y C w δ) (q : D.total ≤ z)
    (paid : z ≤ D.total+ask δ z T*D.defect Y w l) : Offer D G Y w l δ z T 0 := by
  refine ⟨v.toValid,Or.inl rfl,q,?_,by simpa using paid⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  unfold speed
  linarith only [a,Savings.half v]


lemma finish [Fintype V] (h : WeightSys G X w l δ a) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+0))
    (v : Zone δ A (∑ i ∈ X,w i*surplus G X w z i) m T z) (bound : 70*δ ≤ 1) (am : (a:ℝ) ≤ m)
    (r : Chart G Y w (price G X Y w l z (ask δ z T) 0 0 t) t g δ 0.49998 P D)
    (s : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Offer D' G Y w l δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have nd := v.nd.le
  have pz := v.pz
  have uz := v.range
  let γ := ask δ z T
  have ng : 0 ≤ γ := nonneg_of_mul_nonneg_right
    ((show 0 ≤ δ*(2+T) by have := v.nt; positivity).trans
      (ask_high nd sd v.nt pz.le uz)) (sub_pos.mpr sd)
  have pw := h.pos.mono sub
  rcases le_total z D.total with m|m
  · obtain ⟨E,b,q,_⟩ := r.pat.thin sd.le pz m
    exact ⟨E,0,cheap b q.le (q.symm.le.trans (le_add_of_nonneg_right
      (mul_nonneg ng (b.defect_nn fun i hi => h.len _ (sub hi)))))⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ 0 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,cheap r.pat m (by simpa using ok)⟩
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  have y : Survey G X Y w l t δ c k (1+0) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,nd,sd.le⟩
  have pr : Plan G X Y w l t g δ z γ 0 0 c k 0 T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,s,pz.le,ng,le_rfl,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  obtain ⟨sm,paid⟩ := quote v bound h.cap am pr var rfl
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,m,?_,by simpa only [one_mul] using paid⟩
  have u := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat s (by linarith : δ ≤ 0.06) m (by linarith : z ≤ 0.224)
    (by linarith only [u,pz])
  have en := tight sav (by linarith only [u])
  unfold speed
  linarith only [en,sq_nonneg D.total]


theorem arrange [Fintype W] (h : WeightSys G X w l δ (a+1)) (sub : Y ⊆ X)
    (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (v : Offer D G Y w l δ z T d) :
    ∃ R, Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        speed d z D.total ≤ energy G X w (a+1) := by
  obtain ⟨R,e,s⟩ := v.valid.save_order
  have t : 0 ≤ D.margin Y w (surplus G X w z) :=
    v.valid.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  refine ⟨R,e,?_⟩
  linarith only [v.valid.ordered_drop sub h.pos.nn a mass (R:=R) s,t,v.gain]


def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.625*lengthCost X w l ≤ 1

lemma from_system (h : WeightSys G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ld : 0.00625 ≤ δ) (ud : δ ≤ 0.025) (ba : 2 ≤ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2*δ)
    (range : Safe G X w l a) (pz : 0 < z) :
    Zone δ (energy G X w a) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z := by
  have e : (∑ i ∈ X,w i*surplus G X w z i) = sq G X w-(∑ i ∈ X,w i)*(1+z) := by
    unfold sq surplus
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rect_load]
  refine ⟨ld,ud,(show (2 : ℝ) ≤ a by exact_mod_cast ba).trans ge,
    len_nonneg h.pos.nn h.len,h.energy_nn (by omega),range,pz,?_,?_,?_⟩
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · unfold energy
    linarith only [up,e]
  · linarith only [e,h.test]


section
open Multiply
variable [Fintype V] {n : ℕ} [NeZero n]

end
end Coast
end
end Packet617
end Bounty
