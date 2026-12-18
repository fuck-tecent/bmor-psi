import Mathlib
import Conjectures.Erdos.P617.Part024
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
namespace Almond
open Gem Quartz
lemma test55z5 : Trial 55 5 16 (rate 55 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe41,0),(0xe7b8,0),(0xd2c0,0),(0xbf4b,0),(0xad4a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc15,0),(0xe5e8,0),(0xd149,0),(0xbe29,0),(0xac7d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xefeb,0),(0xdab4,0),(0xc702,0),(0xb4c7,0),(0xa3f7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe469,0),(0xd021,0),(0xbd56,0),(0xabfb,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd988,0),(0xc62b,0),(0xb443,0),(0xa3c4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf48,0),(0xbcd0,0),(0xabc6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd8ac,0),(0xc5a3,0),(0xb40c,0),(0xa3dc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcebd,0),(0xbc97,0),(0xabdd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc568,0),(0xb422,0),(0xa440,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xce80,0),(0xbcab,0),(0xac40,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc57b,0),(0xb484,0),(0xa4ef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd0c,0),(0xacef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb532,0),(0xa5ea,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xade9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb62c,0),(0xa730,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaf2f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa8c1,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xaa9e,0)]],?_⟩
  decide +kernel

lemma test55z6 : Trial 55 6 33 (rate 55 6) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100f1,0x11b38),(0xec33,0),(0xd8f9,0),(0xc739,0),(0xb6e5,0),(0xa7f2,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe4a,0x11c4d),(0xe9e8,0),(0xd709,0),(0xc59f,0),(0xb5a0,0),(0xa700,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf2ca,0),(0xdf59,0),(0xcd62,0),(0xbcd9,0),(0xadb4,0),(0x9fe8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe7ef,0),(0xd568,0),(0xc455,0),(0xb4a9,0),(0xa65a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xddb4,0),(0xcc14,0),(0xbbdf,0),(0xad0c,0),(0x9f90,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd417,0),(0xc358,0),(0xb3ff,0),(0xa600,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb15,0),(0xbb33,0),(0xacb1,0),(0x9f83,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc2aa,0),(0xb3a2,0),(0xa5f2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xca64,0),(0xbad4,0),(0xaca2,0),(0x9fc2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd262,0),(0xc249,0),(0xb391,0),(0xa630,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xca01,0),(0xbac3,0),(0xacdf,0),(0xa04c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc236,0),(0xb3cd,0),(0xa6ba,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbafe,0),(0xad68,0),(0xa121,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb456,0),(0xa78f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbb85,0),(0xae3d,0),(0xa242,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb52a,0),(0xa8b0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xaf5d,0),(0xa3ae,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb64b,0),(0xaa1c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb0ca,0),(0xa565,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xabd4,0)],
    [(0x14438,0),(0x14438,0),(0xb283,0),(0xa767,0)],
    [(0x14438,0),(0x14438,0),(0xadd8,0)],
    [(0x14438,0),(0x14438,0),(0xa9b6,0)],
    [(0x14438,0),(0xb027,0)],
    [(0x14438,0),(0xac50,0)],
    [(0xae21,0)],
    [(0xae20,0)]],?_⟩
  decide +kernel
end Almond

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

namespace Gem
open Local617 Arcs Quartz

variable {N : SimpleGraph V} {Z H T : ℕ} {pay : Gate}

structure Pivot (N : SimpleGraph V) (X : Finset V) (r Z H a : ℕ) (δ : ℝ) (pay : Gate) : Prop where
  core : Core N r X a
  nz : 1 ≤ Z
  pd : 0 < δ
  ud : δ ≤ 1
  rate : (r:ℝ)*δ=1
  mi : ∀ i ∈ X,r+Z ≤ deg N X i+1
  few : Few N X r H
  stop : ∀ x ∈ X, (block N X x).card=r+Z →
    Stop (fromGraph N) (block N X x) (excess N X r Z) δ Z pay

structure Cluster (N : SimpleGraph V) (X C : Finset V) (r Z : ℕ) : Prop where
  sub : C ⊆ X
  cl : Full (fromGraph N) C
  size : C.card+1=r
  witness : ∃ x ∈ C,(block N X x).card=r+Z

theorem cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (ok : Trial r Z H pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z := by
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
      (fun A s => P.few A (s.trans sub)) P.nz (P.stop x hx ny) ok large).elim
  exact ⟨low D Y,(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩

def mastGate (r Z : ℕ) : Gate := fun A E => Torch.price r Z A 400000 E

lemma first [Fintype V] (M : Core N r X (a+1)) (pa : 0 < a)
    (p : Bay.Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (mastGate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.2
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine Torch.launch h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) pa p rate en L size hx count rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 400000=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus


def holes (N : SimpleGraph V) (C : Finset V) (i : V) :=
  (Pool.holes (fromGraph N) C i).card

structure Orbit (N : SimpleGraph V) (X C Y F : Finset V) (r Z H : ℕ) : Prop where
  sub : Y ⊆ X
  cl : Full (fromGraph N) C
  size : C.card+1=r
  sides : Disjoint F C
  whole : F∪C=Y
  count : F.card=Z+1
  small : ∀ i ∈ F,H ≤ holes N C i
  large : ∀ i ∈ F,holes N C i < C.card
  pair : ∀ i ∈ F,∀ j ∈ F,i ≠ j → C.card ≤ holes N C i+holes N C j+1
  amount : 2*(r-1)*Z ≤ 2*(∑ i ∈ F,holes N C i)+Z*(Z+1)

theorem orbit (P : Pivot N X r Z H a δ pay)
    (cl : Cluster N X C r Z) (hx : x ∈ C) (ny : (block N X x).card=r+Z) :
    Orbit N X C (block N X x) (block N X x \ C) r Z H := by
  let Y := block N X x
  let F := Y\C
  have sx := cl.sub hx
  have s : Y ⊆ X := block_subset N sx
  have c : C ⊆ Y := by
    unfold Y
    rw [← fromGraph_row N sx]
    exact fun i hi => mem_filter.mpr ⟨cl.sub hi,cl.cl _ hx _ hi⟩
  have whole : F∪C=Y := sdiff_union_of_subset c
  have k := cl.size
  have f := card_sdiff_add_card_eq_card c
  change Y.card=r+Z at ny
  have z : F.card=Z+1 := by unfold F; omega
  have l : ∀ i ∈ F, i ∉ C := fun _ hi => (mem_sdiff.mp hi).2
  have dj : Disjoint F C := disjoint_left.mpr l
  have e : C.card=r-1 := by omega
  have p := P.core.pal
  have fin (i : V) : holes N C i=deg Nᶜ C i := Pool.card_holes _ _ _
  refine ⟨s,cl.cl,k,dj,whole,z,?_,?_,?_,?_⟩
  · intro i hi
    have t := P.few (insert i C) (insert_subset_iff.mpr ⟨s (mem_sdiff.mp hi).1,cl.sub⟩)
      ((card_insert_of_notMem (l _ hi)).trans k)
    rw [mass_insert _ (l _ hi),Launch.complement cl.cl] at t
    rw [fin]
    omega
  · intro i hi
    have a : (fromGraph N).link x i := by
      have j := (mem_sdiff.mp hi).1
      rw [← fromGraph_row N sx] at j
      exact (mem_filter.mp j).2
    apply card_lt_card
    refine ⟨filter_subset ..,?_⟩
    exact fun h => (mem_filter.mp (h hx)).2 ((fromGraph N).sym a)
  · intro i hi j hj ne
    have ni := l i hi
    have nj := l j hj
    have w : i ∉ insert j C := by simp [ni,ne]
    have o := p.small_mass (insert i (insert j C))
    rw [mass_insert _ w,mass_insert _ nj,Launch.complement cl.cl,card_insert_of_notMem w,
      card_insert_of_notMem nj,k] at o
    rw [fin,fin]
    have d : deg Nᶜ (insert j C) i ≤ deg Nᶜ C i+1 := by
      unfold deg; rw [filter_insert]; split
      · exact card_insert_le ..
      omega
    linarith only [o,d,e]
  have b := p.small_mass Y
  rw [ny,← whole,union_comm,mass_union _ dj.symm,Launch.complement cl.cl] at b
  have h := mass_upper Nᶜ F
  rw [z] at h
  change 2*(r-1)*Z ≤ 2*(∑ i ∈ F,holes N C i)+Z*(Z+1)
  simp only [fin]
  unfold cnt at b
  linarith only [b,h]

namespace Orbit
variable (c : Orbit N X C Y F r Z H)
include c

lemma sf : F ⊆ Y := by rw [← c.whole]; exact subset_union_left

lemma sc : C ⊆ Y := by rw [← c.whole]; exact subset_union_right

lemma add (w : V → ℝ) :
    ∑ i ∈ Y,w i = (∑ i ∈ F,w i)+(∑ i ∈ C,w i) := by
  rw [← c.whole,sum_union c.sides]

end Orbit
end Gem

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Sprig
open Arcs Quartz Gem Local617
variable {N : SimpleGraph V} {Z H : ℕ} {p c e B : ℝ} {i j : V} {pay : Gate}

structure Scatter (D : Arcs V W) (F C : Finset V) (c : ℝ) : Prop where
  front : ∀ e ∈ D.E,D.fst e ∈ F
  back : ∀ e ∈ D.E,D.snd e ∈ C
  top : ∀ j ∈ C,D.pay j ≤ c

lemma exchange (D : Arcs V W) (u v : ℝ) : (D.scale u).scale v=(D.scale v).scale u := by
  have e : (fun i => v*(u*D.wt i)) = (fun i => u*(v*D.wt i)) := funext fun _ => mul_left_comm ..
  simp only [scale,e]

lemma scaled_one (D : Arcs V W) : D.scale 1=D := by simp [scale]

lemma ready (pd : 0 < δ) (v : (D.scale δ).Valid G Y (fun _ => δ) δ) :
    D.Ready G Y := by
  refine ⟨?_,v.left,v.right,v.gap⟩
  exact fun i hi => pos_of_mul_pos_right (v.pos i hi) pd.le

lemma cap (pd : 0 < δ) (v : (D.scale δ).Valid G Y (fun _ => δ) δ) (hi : i ∈ Y) :
    D.pay i ≤ 1 := by
  have a := v.le i hi
  rw [scale_pay] at a
  exact le_of_mul_le_mul_left (by rwa [mul_one]) pd

namespace Scatter
variable (q : Scatter D F C c)
include q

lemma cut (n : D.Ready G Y) (s : ℝ) (us : s ≤ 1) :
    Scatter (D.scale s) F C c := by
  refine ⟨q.front,q.back,fun i hi => ?_⟩
  rw [scale_pay]
  exact (mul_le_of_le_one_left (n.pay_nn _) us).trans (q.top _ hi)

lemma front_sum (dj : Disjoint F C) :
    (∑ i ∈ F,D.pay i)=D.total := by
  have w (i) (hi : i ∈ F) : D.pay i=gather D.E D.fst D.wt i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.snd) (i:=i)
      (fun e he h => disjoint_left.mp dj hi (h ▸ q.back _ he)),add_zero]
  rw [sum_congr rfl w,gather_total q.front]
  rfl

lemma back_sum (dj : Disjoint F C) :
    (∑ i ∈ C,D.pay i)=D.total := by
  have w (i) (hi : i ∈ C) : D.pay i=gather D.E D.snd D.wt i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.fst) (i:=i)
      (fun e he h => disjoint_right.mp dj hi (h ▸ q.front _ he)),zero_add]
  rw [sum_congr rfl w,gather_total q.back]
  rfl

lemma rebate (n : D.Ready G Y) (cl : Full G C) (sc : C ⊆ Y) (dj : Disjoint F C) :
    D.total^2 ≤ D.returned G Y := by
  rw [returned,rect_load,gather_sum n.right,pow_two]
  conv_lhs => lhs; rw [Arcs.total]
  rw [sum_mul]
  refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (n.pos.nn _ he)
  have x : load G C D.pay (D.snd e)=D.total := by
    rw [← q.back_sum dj]
    exact sum_congr rfl fun i hi => by rw [G.on (cl _ (q.back _ he) _ hi),mul_one]
  exact x.ge.trans (sum_le_sum_of_subset_of_nonneg sc fun i _ _ =>
    mul_nonneg (n.pay_nn _) (G.nn _ _))

end Scatter


def missing (G : Web V) (F C : Finset V) (v : V → ℝ) :=
  ∑ i ∈ F,∑ j ∈ C,v i*v j*(1-G.hit i j)

lemma flip (G : Web V) (F C : Finset V) (v : V → ℝ) :
    missing G F C v=missing G C F v := by
  unfold missing
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.flip j i,mul_comm (v j)]

lemma missing_nn (nf : Nonneg F v) (nc : Nonneg C v) : 0 ≤ missing G F C v :=
  sum_nonneg fun _ hi => sum_nonneg fun _ hj =>
    mul_nonneg (mul_nonneg (nf _ hi) (nc _ hj)) (sub_nonneg.mpr (G.ub ..))

lemma two (A : Orbit N X C Y F r Z H) (n : Nonneg Y v) :
    2*missing G F C v ≤ gone G Y v := by
  have z : gone G Y v =
      missing G F F v+missing G F C v+(missing G C F v+missing G C C v) := by
    rw [gone_rows,← A.whole]
    simp only [missing,sum_union A.sides,sum_add_distrib]
  rw [z,flip G C F]
  linarith only [missing_nn (G:=G) (n.mono A.sf) (n.mono A.sf),
    missing_nn (G:=G) (n.mono A.sc) (n.mono A.sc)]

lemma owed (G : Web V) (n : D.Ready G Y) (dj' : (∑ i ∈ C,D.pay i)=D.total)
    (i : V) :
    ((Pool.holes G C i).card:ℝ) ≤ (∑ j ∈ C,(1-D.pay j)*(1-G.hit i j)) + D.total := by
  rw [← dj',← sum_add_distrib,← mul_one ((Pool.holes G C i).card:ℝ),
     ← nsmul_eq_mul,← sum_const,Pool.holes,sum_filter]
  exact sum_le_sum fun j _ => by
    by_cases a : G.link i j
    · simpa [a,G.on a] using n.pay_nn j
    simp only [ite_eq_left a,G.off a]
    linarith

namespace Scatter
variable (q : Scatter D F C c)
include q

lemma saving (A : Orbit N X C Y F r Z H)
    (n : D.Ready (fromGraph N) Y) (cap : ∀ i ∈ Y,D.pay i ≤ 1)
    (w : V → ℝ) (nw : Nonneg Y w) (ph : 0 < H)
    (flux : (F.card:ℝ)-D.total ≤ 1-c)
    (pairwise : ∀ i ∈ F, ∀ j ∈ C, ¬(fromGraph N).link i j →
      (r:ℝ)-2*Z ≤ w i + w j + (Gem.holes N C i:ℝ))
    (fund : e ≤ ∑ j ∈ C,w j) :
    ((F.card:ℝ)-D.total)*((r:ℝ)-2*Z-D.total) +
      (1-c-((F.card:ℝ)-D.total))*e ≤
      missing (fromGraph N) F C (fun i => 1-D.pay i) + ∑ i ∈ Y,(1-D.pay i)*w i := by
  let R := (r:ℝ)-2*Z-D.total
  let m := ∑ j ∈ C,w j
  let v i := ∑ j ∈ C,(1-D.pay j)*(1-(fromGraph N).hit i j)
  let u i := 1-D.pay i
  have c₀ : ∑ i ∈ F,u i=(F.card:ℝ)-D.total := by
    simp only [u,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,q.front_sum A.sides]
  have t (i : V) (hi : i ∈ F) : R-m ≤ v i+w i := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Pool.holes (fromGraph N) C i).card from ph.trans_le (A.small _ hi))
    obtain ⟨u,k⟩ := mem_filter.mp hj
    have l : w j ≤ m := single_le_sum (nw.mono A.sc) u
    have a : (Gem.holes N C i:ℝ) ≤ v i+D.total := owed _ n (q.back_sum A.sides) _
    unfold R
    linarith only [l,a,pairwise i hi j u k]
  have x := sum_le_sum (s:=F) fun i hi =>
    mul_le_mul_of_nonneg_left (t i hi) (sub_nonneg.mpr (cap _ (A.sf hi)))
  change (∑ i ∈ F,u i*(R-m)) ≤ ∑ i ∈ F,u i*(v i+w i) at x
  rw [← sum_mul,c₀] at x
  simp only [mul_add,sum_add_distrib] at x
  have g : (∑ i ∈ F,u i*v i) = missing (fromGraph N) F C u := by
    simp only [missing,u,v,mul_sum,mul_assoc]
  rw [g] at x
  have y : (1-c)*m ≤ ∑ j ∈ C,u j*w j := by
    unfold m
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (sub_le_sub_left (q.top _ hj) _) (nw j (A.sc hj))
  rw [A.add]
  change ((F.card:ℝ)-D.total)*R+(1-c-((F.card:ℝ)-D.total))*e ≤
    missing (fromGraph N) F C u + ((∑ i ∈ F,u i*w i)+(∑ i ∈ C,u i*w i))
  change e ≤ m at fund
  linarith only [x,y,mul_le_mul_of_nonneg_left fund (sub_nonneg.mpr flux)]


def credit (r Z : ℕ) (p c e : ℝ) :=
  p^2+2*(((Z:ℝ)+1-p)*((r:ℝ)-2*Z-p)+(1-c-((Z:ℝ)+1-p))*e)

theorem exact_prize [Fintype W] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (eq : D.total=p) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (credit r Z p c e) := by
  have n := ready P.pd v
  have w := (excess_nn P.mi).mono A.sub
  have ub (i) (hi : i ∈ Y) := cap P.pd v hi
  have f : (F.card:ℝ)-D.total ≤ 1-c := by rw [A.count,Nat.cast_add,Nat.cast_one,eq]; exact ok
  have s := q.saving A n ub _ w ph f (by
    intro i hi j hj ne
    have r₁ := Quartz.pair (Z:=Z) P.core (A.sc.trans A.sub) (A.sub (A.sf hi))
      (A.sub (A.sc hj)) (disjoint_left.mp A.sides hi) ne (A.cl _ hj)
    have d := A.size
    rify at d
    unfold Gem.holes
    linarith only [r₁,d]) fund
  have b := two (G:=fromGraph N) A (v:=fun i => 1-D.pay i) (fun i hi => sub_nonneg.mpr (ub i hi))
  have y := q.rebate n A.cl A.sc A.sides
  have z := scaled_total n w ub P.pd (le_refl (1:ℝ))
  dsimp only at z
  rw [scaled_one,one_pow] at z
  refine ⟨_,inferInstance,_,v,?_,le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) z⟩
  · rw [scale_total,eq]
  rw [A.count,Nat.cast_add,Nat.cast_one] at s
  unfold credit windfall
  rw [← eq]
  linarith only [s,b,y]

theorem prize [Fintype W] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (pp : 0 < p) (enough : p ≤ D.total) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (credit r Z p c e) := by
  let s := p/D.total
  have t := pp.trans_le enough
  have u : s ≤ 1 := (div_le_one t).mpr enough
  apply (q.cut (ready P.pd v) s u).exact_prize P A ph _ _ ok fund
  · rw [exchange]
    exact v.scale_of P.ud (div_pos pp t) u
  rw [scale_total]
  exact div_mul_cancel₀ _ t.ne'

end Scatter

open Pool

def Bunch (G : Web V) (Y F C : Finset V) (δ c p : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C c ∧
    (D.scale δ).Valid G Y (fun _ => δ) δ ∧ p ≤ D.total

lemma Bunch.prize (b : Bunch (fromGraph N) Y F C δ c p)
    (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (pp : 0 < p) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (Scatter.credit r Z p c e) := by
  obtain ⟨_,_,D,q,v,l⟩ := b
  exact q.prize P A ph v pp l ok fund

lemma Bunch.fuse {I J : Finset V} {a b : ℝ}
    (x : Bunch G Y F C δ c a) (y : Bunch G Y I J δ c b)
    (sep : Disjoint (F∪C) (I∪J)) (lp : p ≤ a+b) :
    Bunch G Y (F∪I) (C∪J) δ c p := by
  obtain ⟨W,_,D,d,vD,d₀⟩ := x
  obtain ⟨U,_,E,u,vE,e₀⟩ := y
  have wd : Within D (F∪C) := fun e he =>
    ⟨mem_union_left _ (d.front _ he),mem_union_right _ (d.back _ he)⟩
  have we : Within E (I∪J) := fun e he =>
    ⟨mem_union_left _ (u.front _ he),mem_union_right _ (u.back _ he)⟩
  have g : join (D.scale δ) (E.scale δ)=(join D E).scale δ := by
    have z : Sum.elim (fun e => δ*D.wt e) (fun e => δ*E.wt e) =
        fun e => δ*Sum.elim D.wt E.wt e := by ext e; cases e <;> rfl
    simp only [scale,join,z]
  refine ⟨_,inferInstance,join D E,⟨?_,?_,?_⟩,?_,?_⟩
  · rintro (i|i) hi
    · exact mem_union_left _ (d.front i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.front i (inr_mem_disjSum.mp hi))
  · rintro (i|i) hi
    · exact mem_union_left _ (d.back i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.back i (inr_mem_disjSum.mp hi))
  · intro j hj
    rw [Arcs.pay,join_load,Pi.add_apply]
    rcases mem_union.mp hj with h|h
    · rw [we.outside _ (disjoint_left.mp sep (mem_union_right _ h)),add_zero]
      exact d.top j h
    rw [wd.outside _ (disjoint_right.mp sep (mem_union_right _ h)),zero_add]
    exact u.top j h
  · rw [← g]
    exact join_valid vD vE wd we sep
  rw [join_total]
  exact lp.trans (add_le_add d₀ e₀)

def star (h B f : ℝ) := h*f/(h+(1-h/B)*f)

lemma fixed [Fintype V] (m : Batch G Y F C δ B) {f : ℝ} (pf : 0 < f)
    (lo : ∀ i ∈ F,f ≤ ((Pool.holes G C i).card:ℝ))
    (good : (F.card:ℝ) ≤ c*f) :
    Bunch G Y F C δ c (star F.card B f) := by
  let D := outer G F C 1 B
  have h : D.scale δ = outer G F C δ B := by
    simp only [D,outer,scale,mul_one_div]
  refine ⟨_,inferInstance,D,⟨fun _ he => (edges_mem he).1,fun _ he => (edges_mem he).2.1,?_⟩,
    h.symm ▸ m.valid,?_⟩
  · intro j hj
    rw [Arcs.pay,both,Pi.add_apply]
    simp only [D,outer,Pool.left,Pool.right,ite_eq_left hj,ite_eq_right (disjoint_right.mp m.dis hj),zero_add]
    have u : ∑ _i ∈ F,(1:ℝ)/f ≤ c := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact (div_le_iff₀ pf).mpr good
    refine le_trans (sum_le_sum fun i hi => ?_) u
    unfold Pool.val
    split
    · positivity
    exact div_le_div_of_nonneg_left zero_le_one pf ((lo i hi).trans (m.cost i))
  have l := m.mass f lo pf.le
  rw [← h,scale_total] at l
  exact le_of_mul_le_mul_left l m.pd


lemma portion (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    {S T : Finset V} (s : S ⊆ F) (t : T ⊆ C) (l : 0 < S.card)
    (u : S.card ≤ C.card) :
    Batch (fromGraph N) Y S T δ C.card := by
  have d := A.size
  rify at d
  refine ⟨fun i hi j hj => A.cl i (t hi) j (t hj),s.trans A.sf,t.trans A.sc,
    A.sides.mono s t,P.pd,?_,by exact_mod_cast l,by exact_mod_cast u,by exact_mod_cast card_le_card t⟩
  linarith only [P.rate,congrArg (·*δ) d]

theorem split [Fintype V] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (hi : i ∈ F) {d l : ℕ} (di : Gem.holes N C i=d) (pd : 0 < d)
    (pl : 0 < l) (z : Z ≤ C.card)
    (others : ∀ j ∈ F,j ≠ i → l+d ≤ Gem.holes N C j)
    (pc : 1 ≤ c*d) (uc : (Z:ℝ) ≤ c*l)
    (pr : p ≤ star 1 C.card d + star Z C.card l) :
    Bunch (fromGraph N) Y F C δ c p := by
  let S := Pool.holes (fromGraph N) C i
  let T := C\S
  let I := F.erase i
  have d₀ : S.card=d := di
  have sc : S ⊆ C := filter_subset _ _
  have sne : 0 < S.card := by omega
  have n : I.card=Z := by
    have x := card_erase_add_one hi
    rw [A.count] at x
    exact Nat.succ.inj x
  have nz := P.nz
  have u := portion P A (singleton_subset_iff.mpr hi) sc (by simp) (by rw [card_singleton]; omega)
  have v := portion P A (S:=I) (T:=T) (erase_subset _ _) sdiff_subset (by omega) (by omega)
  have b := fixed u (Nat.cast_pos.mpr pd) (c:=c) (by
    intro t ht
    rw [mem_singleton] at ht
    have l : Pool.holes (fromGraph N) S i = S :=
      filter_eq_self.mpr fun _ h => (mem_filter.mp h).2
    rw [ht,l,d₀]) (by simpa using pc)
  have f (j) (hj : j ∈ I) : l ≤ (Pool.holes (fromGraph N) T j).card := by
    have g := others j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    have s : Pool.holes (fromGraph N) C j ⊆ Pool.holes (fromGraph N) T j ∪ S := by
      intro x hx
      obtain ⟨k,no⟩ := mem_filter.mp hx
      by_cases h : x ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,h⟩,no⟩)
    have w := (card_le_card s).trans (card_union_le _ _)
    unfold Gem.holes at g
    omega
  have a := fixed v (Nat.cast_pos.mpr pl) (c:=c)
    (fun _ h => Nat.cast_le.mpr (f _ h)) (by rw [n]; exact uc)
  have sep : Disjoint ({i}∪S) (I∪T) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,A.sides.mono (singleton_subset_iff.mpr hi) sdiff_subset⟩,
      A.sides.symm.mono sc (erase_subset _ _),?_⟩
    · exact disjoint_singleton_left.mpr (notMem_erase _ _)
    exact disjoint_sdiff_self_right
  rw [n] at a
  rw [card_singleton,Nat.cast_one] at b
  have w := b.fuse a sep pr
  rw [show {i} ∪ I = F by simp [I,hi],show S∪T=C by exact union_sdiff_of_subset sc] at w
  exact w
end Sprig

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

namespace Flower
open Pool Arcs

variable {B c L p : ℝ} {N : SimpleGraph V} {i j : V} {u : V → ℝ}

lemma avg (a : Positive F u) (b : (∑ i ∈ F,u i) ≤ 1) (v : V → ℝ) :
    (∑ i ∈ F,v i)^2 ≤ ∑ i ∈ F,(v i)^2/u i := by
  let s := ∑ i ∈ F,v i
  have h : 2*s*(∑ i ∈ F,v i) - s^2*(∑ i ∈ F,u i) ≤ ∑ i ∈ F,(v i)^2/u i := by
    rw [mul_sum (a:=2*s),mul_sum (a:=s^2),← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [le_div_iff₀ (a i hi)]
    linarith only [sq_nonneg (v i-s*u i)]
  change s^2 ≤ _
  change 2*s*s-s^2*(∑ i ∈ F,u i) ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left b (sq_nonneg s)]

lemma compare (a : Positive F u) (b : (∑ i ∈ F,u i) ≤ 1)
    (C : Finset V) (v : V → V → ℝ) :
    let B := (C.card:ℝ)
    B*(∑ j ∈ C,(∑ i ∈ F,v i j)^2) ≤
      (∑ i ∈ F, (B*(∑ j ∈ C,(v i j)^2)-(∑ j ∈ C,v i j)^2)/u i)
        +(∑ i ∈ F,∑ j ∈ C,v i j)^2 := by
  intro B
  have g : (∑ j ∈ C,∑ k ∈ C,((∑ i ∈ F,v i j)-(∑ i ∈ F,v i k))^2) ≤
      ∑ i ∈ F,(∑ j ∈ C,∑ k ∈ C,(v i j-v i k)^2)/u i := by
    simp only [sum_div,← sum_sub_distrib]
    rw [sum_comm (s:=F) (t:=C)]
    refine sum_le_sum fun j hj => ?_
    rw [sum_comm (s:=F) (t:=C)]
    exact sum_le_sum fun k hk => avg a b (fun i => v i j-v i k)
  rw [pair_diff,sum_comm (s:=C) (t:=F)] at g
  have h : (∑ i ∈ F,(∑ j ∈ C,∑ k ∈ C,(v i j-v i k)^2)/u i) =
      2*(∑ i ∈ F,(B*(∑ j ∈ C,(v i j)^2)-(∑ j ∈ C,v i j)^2)/u i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pair_diff]; unfold B; ring
  rw [h] at g
  dsimp only [B] at *
  linarith only [g]


open Sprig

def fee (B f y : ℝ) := y/(1+(y-1/B)*f)

def batch (G : Web V) (F C : Finset V) (u : V → ℝ) : Arcs V (V × V) :=
  ⟨edges G F C,Prod.fst,Prod.snd,fun e => fee C.card (Pool.holes G C e.1).card (u e.1)⟩

lemma tall {f y : ℝ} (pb : 0 < B) (nf : 0 ≤ f) (ub : f ≤ B) (l : 1/B ≤ y) :
    f*fee B f y ≤ 1 := by
  have w := sub_nonneg.mpr l
  rw [fee,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have q : 1/B*f ≤ 1 := by rw [one_div,inv_mul_le_iff₀ pb]; simpa
  linarith only [q]

lemma row_bill {S : Finset V} {y : ℝ} (pb : 0 < B) (pd : 0 < δ)
    (rate : 1-δ=δ*B) (l : 1/B ≤ y)
    (t : V → ℝ) :
    B*(∑ j ∈ S,t j)^2 + (B*(∑ j ∈ S,(t j)^2)-(∑ j ∈ S,t j)^2)/y ≤
      (1-δ)*(∑ j ∈ S,(t j)^2/(δ*fee B S.card y)) := by
  have py := (one_div_pos.mpr pb).trans_le l
  have nn := sub_nonneg.mpr l
  have a : 0 < 1+(y-1/B)*(S.card:ℝ) := by positivity
  have b : 0 ≤ B-1/y := sub_nonneg.mpr ((div_le_iff₀ py).mpr
    (by linarith only [(div_le_iff₀ pb).mp l]))
  have k := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s:=S) (f:=t)) b
  have h : (1-δ)*(∑ j ∈ S,(t j)^2/(δ*fee B S.card y)) =
      (B/y+(B-1/y)*S.card)*(∑ j ∈ S,(t j)^2) := by
    rw [← sum_div,rate,fee]
    field_simp
  rw [h]
  simp only [div_eq_mul_inv] at *
  linarith only [k]

structure Weights (G : Web V) (Y F C : Finset V) (δ : ℝ) (u : V → ℝ) : Prop where
  group : Batch G Y F C δ C.card
  price : ∀ i ∈ F,1/(C.card:ℝ) ≤ u i
  paid : ∑ i ∈ F,u i ≤ 1

namespace Weights
variable (m : Weights G Y F C δ u)
include m

lemma pos : Positive F u :=
  fun _ hi => (one_div_pos.mpr m.group.pos).trans_le (m.price _ hi)

lemma pay_high (hi : i ∈ F) :
    (batch G F C u).pay i = (Pool.holes G C i).card * fee C.card (Pool.holes G C i).card (u i) := by
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,ite_eq_left hi,
    ite_eq_right (disjoint_left.mp m.group.dis hi),sum_const,nsmul_eq_mul,add_zero]

lemma le_high (hi : i ∈ F) : (batch G F C u).pay i ≤ 1 := by
  rw [m.pay_high hi]
  exact tall m.group.pos (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (m.price _ hi)

lemma le_low (ni : i ∉ F) : (batch G F C u).pay i ≤ 1 := by
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,ite_eq_right ni,zero_add]
  split
  · apply le_trans _ m.paid
    refine sum_le_sum fun j hj => ?_
    unfold Pool.val
    split
    · exact m.pos.nn j hj
    have w := sub_nonneg.mpr (m.price j hj)
    exact div_le_self (m.pos.nn j hj) (le_add_of_nonneg_right (by dsimp; positivity))
  exact zero_le_one

lemma valid : ((batch G F C u).scale δ).Valid G Y (fun _ => δ) δ := by
  refine ⟨⟨?_,m.group.ready.left,m.group.ready.right,m.group.ready.gap⟩,?_,?_⟩
  · intro e he
    have h : e.1 ∈ F := (edges_mem he).1
    have w := sub_nonneg.mpr (m.price e.1 h)
    exact mul_pos m.group.pd (div_pos (m.pos _ h) (by positivity))
  · intro i _
    rw [scale_pay]
    apply mul_le_of_le_one_right m.group.pd.le
    by_cases hi : i ∈ F
    · exact m.le_high hi
    exact m.le_low hi
  intro v nv
  rw [normCost,← sum_div,m.group.rate,show ∀ x, δ*C.card*(x/δ)=C.card*x by
    intro x; have := m.group.pd; field_simp]
  change (C.card:ℝ)*(∑ i ∈ Y, ((outer G F C δ C.card).both v i)^2) ≤ _
  rw [m.group.norm]
  have f : (C.card:ℝ)*(∑ i ∈ F,(∑ j ∈ C,Pool.val G v i j)^2) +
      (∑ i ∈ F,(C.card*(∑ j ∈ C,(Pool.val G v i j)^2)-(∑ j ∈ C,Pool.val G v i j)^2)/u i) ≤
      (1-δ)*normCost ((batch G F C u).scale δ).E ((batch G F C u).scale δ).wt v := by
    simp only [normCost,scale,batch]
    rw [edges_sum,mul_sum,← sum_add_distrib,mul_sum (a:=1-δ)]
    refine sum_le_sum fun i hi => ?_
    rw [val_sum,val_sq]
    exact row_bill m.group.pos m.group.pd m.group.rate (m.price _ hi) _
  rw [m.group.rate] at f
  change _ ≤ _+sq G Y (gather (edges G F C) Prod.snd v)
  have a := compare m.pos m.paid C (Pool.val G v)
  dsimp only at a
  linarith only [a,m.group.form v nv,f]


lemma scatter (pl : 0 < L) (l : ∀ i ∈ F, L ≤ ((Pool.holes G C i).card:ℝ))
    (uc : (F.card:ℝ) ≤ c*L) : Scatter (batch G F C u) F C c := by
  refine ⟨fun _ h => (edges_mem h).1,fun _ h => (edges_mem h).2.1,?_⟩
  intro j hj
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,ite_eq_left hj,ite_eq_right (disjoint_right.mp m.group.dis hj),zero_add]
  have a : (∑ _i ∈ F, (1:ℝ)/L) ≤ c := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ pl).mpr uc
  refine (sum_le_sum fun i hi => ?_).trans a
  unfold Pool.val
  split
  · positivity
  have k := m.le_high hi
  rw [m.pay_high hi] at k
  have d := sub_nonneg.mpr (m.price i hi)
  rw [le_div_iff₀' pl]
  exact (mul_le_mul_of_nonneg_right (l i hi) (div_nonneg (m.pos.nn _ hi)
    (by positivity))).trans k

lemma bunch [Fintype V] (pl : 0 < L) (l : ∀ i ∈ F, L ≤ ((Pool.holes G C i).card:ℝ))
    (uc : (F.card:ℝ) ≤ c*L)
    (v : V → ℝ) (t : p ≤ ∑ i ∈ F,v i)
    (g : ∀ i ∈ F,v i ≤ (Pool.holes G C i).card *
       fee C.card (Pool.holes G C i).card (u i)) : Bunch G Y F C δ c p := by
  have s := m.scatter pl l uc
  refine ⟨_,inferInstance,_,s,m.valid,?_⟩
  rw [← s.front_sum m.group.dis]
  exact t.trans (sum_le_sum fun i hi => (g i hi).trans_eq (m.pay_high hi).symm)

end Weights

open Gem Wall
variable {L f A b h Z M H d U T y m n : ℕ}

def coverLine (b h M A m n f : ℕ) : Bool :=
  let x := 100000*h
  let y := 100000 + m*M-m*(h*f)
  let z := b*x+(b*y-x)*f
  decide (m*(h*f) ≤ 100000+m*M ∧ x ≤ b*y ∧
    (A+n*(h*f))*z ≤ x*b*f*y+n*M*z)

def lineFee (h M m f : ℕ) : ℝ :=
  (100000+(m:ℝ)*(M-(h:ℝ)*f))/(100000*h)
def lineRate (h M A n f : ℕ) : ℝ :=
  ((A:ℝ)+n*((h:ℝ)*f-M))/(100000*h)

lemma covered (pb : 0 < (b:ℝ)) (ph : 0 < (h:ℝ)) (ok : coverLine b h M A m n f) :
    1/(b:ℝ) ≤ lineFee h M m f ∧
    lineRate h M A n f ≤ (f:ℝ)*fee b f (lineFee h M m f) := by
  unfold coverLine at ok
  obtain ⟨l,k,a⟩ := of_decide_eq_true ok
  rify [l,k] at a
  rify [l] at k
  have u : 1/(b:ℝ) ≤ lineFee h M m f := by
    rw [lineFee,div_le_div_iff₀ pb (by positivity)]
    linarith only [k]
  refine ⟨u,?_⟩
  have t := mul_nonneg (sub_nonneg.mpr u) (Nat.cast_nonneg (α:=ℝ) f)
  rw [fee,← mul_div_assoc,le_div_iff₀ (by linarith only [t])]
  unfold lineRate lineFee
  field_simp
  linarith only [a]

def table (b h L M A m n : ℕ) : Bool :=
  decide (0 < L ∧ 4*h ≤ 3*L) && (List.range b).all
    (fun f => decide (f < L) || coverLine b h M A m n f)

lemma ticket [Fintype V] (group : Batch G Y F C δ C.card)
    (size : F.card=h) (cc : C.card=b)
    (lo : ∀ i ∈ F,L ≤ (Pool.holes G C i).card)
    (up : ∀ i ∈ F,(Pool.holes G C i).card < b)
    (quota : M ≤ ∑ i ∈ F,(Pool.holes G C i).card)
    (ok : table b h L M A m n) :
    Bunch G Y F C δ 0.75 (unit A) := by
  rw [table,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  let w i := (Pool.holes G C i).card
  let y i := lineFee h M m (w i)
  let r i := lineRate h M A n (w i)
  have pb : 0 < (C.card:ℝ) := group.pos
  have ph : 0 < (h:ℝ) := by rw [← size]; exact group.nz
  have e (i) (hi : i ∈ F) :
      1/(C.card:ℝ) ≤ y i ∧ r i ≤ (w i:ℝ)*fee C.card (w i) (y i) := by
    have g := ok.2 _ (List.mem_range.mpr (up i hi))
    rw [Bool.or_eq_true,decide_eq_true_eq] at g
    exact covered pb ph (by rw [cc]; exact g.resolve_left (lo i hi).not_gt)
  have k : (M:ℝ) ≤ ∑ i ∈ F,(w i:ℝ) := by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr quota
  have gate : Weights G Y F C δ y := by
    refine ⟨group,fun i hi => (e i hi).1,?_⟩
    simp only [y,lineFee,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (m:ℝ)*h by positivity)]
  apply gate.bunch (Nat.cast_pos.mpr ok.1.1)
    (fun i hi => Nat.cast_le.mpr (lo _ hi)) _ r _ (fun i hi => (e i hi).2)
  · rw [size]
    have u := ok.1.2
    rify at u
    linarith only [u]
  simp only [r,lineRate,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
  rw [le_div_iff₀ (by positivity),unit]
  linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)*h by positivity)]
end Flower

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

namespace Orchid
open Gem Local617 Quartz Sprig Wall
variable {N : SimpleGraph V} {Z H L M A m n d l B T : ℕ} {pay : Gate}

def doubled (b Z T d : ℕ) : Bool :=
  let l := b-(2*d+1)
  let a := b+(b-1)*d
  let c := Z*b+(b-Z)*l
  decide (4 ≤ 3*d ∧ 4*Z ≤ 3*l ∧
    T*a*c ≤ 100000*(b*d*c+Z*b*l*a))

lemma one_star (p : 0 < Z) (u : Z ≤ B) :
    star Z B l=(Z:ℝ)*B*l/((Z:ℝ)*B+(B-Z:ℝ)*l) := by
  have pb : 0 < (B:ℝ) := by exact_mod_cast lt_of_lt_of_le p u
  unfold Sprig.star
  rw [show (Z:ℝ)+(1-(Z:ℝ)/B)*l=((Z:ℝ)*B+(B-Z:ℝ)*l)/B by field_simp,
    div_div_eq_mul_div]
  ring

lemma doubleStar (p : 0 < Z) (u : Z ≤ B) (f : doubled B Z T d)
    (e : l=B-(2*d+1)) : 0 < d ∧ 0 < l ∧ 1 ≤ (0.75:ℝ)*d ∧ (Z:ℝ) ≤ 0.75*l ∧
      unit T ≤ star 1 B d+star Z B l := by
  unfold doubled at f
  obtain ⟨i,j,g⟩ := of_decide_eq_true f
  rw [← e] at j g
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rify at i; linarith
  · rify at j; linarith
  have w : 1 ≤ B := by omega
  rify [u,w] at g
  have z : 0 < (Z:ℝ) := by exact_mod_cast p
  have k : (Z:ℝ) ≤ B := by exact_mod_cast u
  have m : (1:ℝ) ≤ B := by exact_mod_cast w
  have pb : 0 < (B:ℝ) := z.trans_le k
  have b := sub_nonneg.mpr k
  have h := sub_nonneg.mpr m
  have eq := one_star (Z:=1) (l:=d) (by decide) w
  norm_num at eq
  rw [one_star p u,eq,div_add_div,unit,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [g]
  all_goals positivity


def scheme (r Z H L T m n : ℕ) : Bool :=
  (List.range L).all (fun d => decide (d < H) || doubled (r-1) Z T d) &&
  Flower.table (r-1) (Z+1) L (need r Z 0 (Z+1)) T m n

theorem apply_scheme [Fintype V] (P : Pivot N X r Z H a δ pay)
    (O : Orbit N X C Y F r Z H) (sz : Z+2 ≤ r)
    (ok : scheme r Z H L T m n) :
    Bunch (fromGraph N) Y F C δ 0.75 (unit T) := by
  have b := O.size
  have nz := P.nz
  have u : C.card=r-1 := by omega
  rw [scheme,Bool.and_eq_true,List.all_eq_true] at ok
  by_cases lo : ∀ i ∈ F,L ≤ Gem.holes N C i
  · have k := O.count
    have g := portion P O (Subset.rfl) (Subset.rfl) (by omega) (by omega)
    refine Flower.ticket g k u lo (fun i hi => u ▸ O.large i hi) ?_ ok.2
    unfold need
    change _ ≤ ∑ i ∈ F,Gem.holes N C i
    have t : 2*(r-1)*Z+(0+(Z+1))+1 ≤
        2*(∑ i ∈ F,Gem.holes N C i)+1+(0+(Z+1))^2 := by
      linarith only [O.amount]
    omega
  push Not at lo
  obtain ⟨i,hi,sm⟩ := lo
  have s := ok.1 _ (List.mem_range.mpr sm)
  rw [Bool.or_eq_true,decide_eq_true_eq,← u] at s
  obtain ⟨pd,pl,v,w,q⟩ := doubleStar nz (by omega) (s.resolve_left (O.small _ hi).not_gt) rfl
  apply Sprig.split P O hi rfl pd pl (by omega) _ v w q
  intro j hj ne
  have x := O.pair _ hj _ hi ne
  omega


lemma enough (u : 3*Z+1 ≤ r) (t : A ≤ 100000) (pn : 0 < 100000*Z+A) :
    unit (strictBonus r Z 0 (Z+1) A A) ≤
      Scatter.credit r Z (unit (100000*Z+A)) 0.75 0 := by
  apply (Gem.strict pn).trans
  rify at u t
  unfold floorBonus Scatter.credit
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_div,sub_zero,
    zero_mul,add_zero,mul_one,mul_zero]
  rw [max_eq_right (show (0:ℝ) ≤ Z+1-unit (100000*Z+A) by
    unfold unit;push_cast;linarith),max_eq_right (by unfold unit; push_cast;linarith)]
  exact le_of_eq (by ring)

def solve (r Z H L A m n : ℕ) (pay : Gate) : Bool :=
  decide (0 < H ∧ 3*Z+1 ≤ r ∧ 75000 ≤ A ∧ A ≤ 100000) &&
    scheme r Z H L (100000*Z+A) m n && pay A (strictBonus r Z 0 (Z+1) A A)

lemma closed [Fintype V] (P : Pivot N X r Z H a δ pay)
    (O : Orbit N X C Y F r Z H)
    (st : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : solve r Z H L A m n pay) : False := by
  rw [solve,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ph,sz,u,t⟩,s⟩,g⟩ := ok
  have z := P.nz
  have pn : 0 < 100000*Z+A := by omega
  have po : 0 < unit (100000*Z+A) := div_pos (Nat.cast_pos.mpr pn) (by norm_num)
  have y : (Z:ℝ)+1-unit (100000*Z+A) ≤ 1-0.75 := by
    unfold unit;push_cast;rify at u;linarith
  have e : 0 ≤ ∑ j ∈ C,excess N X r Z j :=
    sum_nonneg fun i hi => excess_nn P.mi _ (O.sub (O.sc hi))
  exact st _ _ g (((apply_scheme P O (by omega) s).prize P O ph po y e).weaken (enough sz t pn))

def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H L A m n : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Trial r Z H pay ∧ solve r Z H L A m n pay

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,L,A,m,n,f,v,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h⟩ := cluster P v hx ny
  obtain ⟨i,hi,j⟩ := h.witness
  exact closed P (orbit P h hi j) (P.stop _ (h.sub hi) j) c


lemma plan46 (p : 1 ≤ Z) (q : Z*(Z+3) < 46) : Plan 46 Z (mastGate 46 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2160,460,Or.inl ?_,Almond.test46z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,2063,400,Or.inr ?_,Almond.test46z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1938,321,Or.inr ?_,Almond.test46z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1777,232,Or.inr ?_,Almond.test46z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1479,222,Or.inr ?_,Almond.test46z5,?_⟩ <;> decide +kernel

lemma plan47 (p : 1 ≤ Z) (q : Z*(Z+3) < 47) : Plan 47 Z (mastGate 47 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2121,446,Or.inl ?_,Almond.test47z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,2030,387,Or.inr ?_,Almond.test47z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1902,315,Or.inr ?_,Almond.test47z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1747,228,Or.inr ?_,Almond.test47z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1541,197,Or.inr ?_,Almond.test47z5,?_⟩ <;> decide +kernel

lemma plan48 (p : 1 ≤ Z) (q : Z*(Z+3) < 48) : Plan 48 Z (mastGate 48 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2081,434,Or.inl ?_,Almond.test48z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1991,378,Or.inr ?_,Almond.test48z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1867,308,Or.inr ?_,Almond.test48z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1718,224,Or.inr ?_,Almond.test48z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1557,183,Or.inr ?_,Almond.test48z5,?_⟩ <;> decide +kernel

lemma plan49 (p : 1 ≤ Z) (q : Z*(Z+3) < 49) : Plan 49 Z (mastGate 49 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2039,424,Or.inl ?_,Almond.test49z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1953,369,Or.inr ?_,Almond.test49z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1833,302,Or.inr ?_,Almond.test49z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1690,220,Or.inr ?_,Almond.test49z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1535,180,Or.inr ?_,Almond.test49z5,?_⟩ <;> decide +kernel

lemma plan50 (p : 1 ≤ Z) (q : Z*(Z+3) < 50) : Plan 50 Z (mastGate 50 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1998,415,Or.inl ?_,Almond.test50z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1915,362,Or.inr ?_,Almond.test50z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1800,296,Or.inr ?_,Almond.test50z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1662,217,Or.inr ?_,Almond.test50z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1513,177,Or.inr ?_,Almond.test50z5,?_⟩ <;> decide +kernel

lemma plan51 (p : 1 ≤ Z) (q : Z*(Z+3) < 51) : Plan 51 Z (mastGate 51 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1959,407,Or.inl ?_,Almond.test51z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1880,355,Or.inr ?_,Almond.test51z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1769,291,Or.inr ?_,Almond.test51z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1636,213,Or.inr ?_,Almond.test51z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1491,175,Or.inr ?_,Almond.test51z5,?_⟩ <;> decide +kernel

lemma plan52 (p : 1 ≤ Z) (q : Z*(Z+3) < 52) : Plan 52 Z (mastGate 52 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1921,398,Or.inl ?_,Almond.test52z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1845,348,Or.inr ?_,Almond.test52z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1738,286,Or.inr ?_,Almond.test52z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1610,210,Or.inr ?_,Almond.test52z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1470,173,Or.inr ?_,Almond.test52z5,?_⟩ <;> decide +kernel

lemma plan53 (p : 1 ≤ Z) (q : Z*(Z+3) < 53) : Plan 53 Z (mastGate 53 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1885,391,Or.inl ?_,Almond.test53z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1812,342,Or.inr ?_,Almond.test53z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1709,280,Or.inr ?_,Almond.test53z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1585,206,Or.inr ?_,Almond.test53z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1450,170,Or.inr ?_,Almond.test53z5,?_⟩ <;> decide +kernel

lemma plan54 (p : 1 ≤ Z) (q : Z*(Z+3) < 54) : Plan 54 Z (mastGate 54 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1850,383,Or.inl ?_,Almond.test54z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1779,336,Or.inr ?_,Almond.test54z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1680,276,Or.inr ?_,Almond.test54z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1561,202,Or.inr ?_,Almond.test54z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1430,168,Or.inr ?_,Almond.test54z5,?_⟩ <;> decide +kernel

lemma plan55 (p : 1 ≤ Z) (q : Z*(Z+3) < 55) : Plan 55 Z (mastGate 55 Z) := by
  have u : Z ≤ 6 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1816,376,Or.inl ?_,Almond.test55z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1748,329,Or.inr ?_,Almond.test55z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1653,271,Or.inr ?_,Almond.test55z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1537,200,Or.inr ?_,Almond.test55z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1410,166,Or.inr ?_,Almond.test55z5,?_⟩ <;> decide +kernel
  · refine ⟨33,33,75760,1279,100,Or.inr ?_,Almond.test55z6,?_⟩ <;> decide +kernel

lemma checked (hr : 46 ≤ r) (ur : r < 56) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (mastGate r Z) := by
  interval_cases r
  · exact plan46 p q
  · exact plan47 p q
  · exact plan48 p q
  · exact plan49 p q
  · exact plan50 p q
  · exact plan51 p q
  · exact plan52 p q
  · exact plan53 p q
  · exact plan54 p q
  · exact plan55 p q

theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 46 ≤ r) (ur : r < 56) : False := by
  have lo := M.lo
  have rp : (46:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.01428 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤56 by exact_mod_cast ur.le])
  have ud : 46*δ ≤ 1 := by unfold δ; field_simp; linarith
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Gem.first M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)

theorem fortySix (r : ℕ) (hr : 46 ≤ r) (ur : r < 56) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr ur

end Orchid

end
end Packet617

end Bounty
