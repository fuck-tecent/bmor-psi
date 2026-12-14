import Mathlib
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part020
import Conjectures.Erdos.P52.Part027

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def headerCols : Columns s S.Row B.A.Key where
  row := S.mux (fun a => postAt a.1.1 1) (fun _ => 0) (fun _ => 0)
  ext _ := 0
  threshold _ := true

def chainCols : Columns s S.Row (Bool × B.Place) := equal s
  (S.mux (fun a => B.start a.1) (fun a => B.step a.1) (fun _ => 0))
  (S.mux (fun _ => 0) (fun a => {a.1}) (fun _ => 0))

variable (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) (x : s.Input)

set_option maxHeartbeats 4000000 in
lemma header_check : S.headerCols.holds (S.rows h l t) x ↔ B.HeadersOk h := by
  rw [HeadersOk,nodup_iff_count_le_one]
  unfold holds headerCols
  rw [S.row_sum]
  have e : (h.map (fun a => postAt a.1.1 1)).sum =
      ((h.map (fun a => a.1.1)).map (postAt · 1)).sum := by rw [map_map]; rfl
  simp [e]
  apply forall_congr'
  intro c
  erw [First.units_count]
  omega

set_option maxHeartbeats 4000000 in
lemma chain_check : S.chainCols.holds (S.rows h l t) x ↔
    B.Chained (h.map Prod.fst) (l.map Prod.fst) := by
  rw [chainCols,equal_iff,Slots.total_apply,Slots.total_apply,S.row_sum,S.row_sum]
  have g : (l.map fun r => ({r.1} : Multiset B.Place)).sum = l.map Prod.fst := by
    simpa only [map_map,Function.comp_def] using sum_map_singleton (l.map Prod.fst)
  simp only [g,sum_map_zero,add_zero,zero_add,Chained,calls,asks,Slots.total_apply,map_map]
  rfl

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def hit (r : S.Tile) : Multiset B.Stamp := if S.initial r then {S.tag r} else 0

def rootCols : Columns s S.Row (Bool × B.Stamp) := equal s
  (S.mux (fun _ => 0) (fun _ => 0) S.hit)
  (S.mux (fun a => {a.1}) (fun _ => 0) (fun _ => 0))

def bitCols : Columns s S.Row (Bool × B.Message) := equal s
  (S.mux (fun _ => 0) (fun _ => 0) S.offer)
  (S.mux (fun a => tab (B.headBit a)) (fun a => tab (B.lineBit a)) (fun _ => 0))

def colorCols : Columns s S.Row (Socket S.Color) := plain s
  (S.mux (fun _ => 0) (fun _ => 0) (First.portCharge S.ports))

variable (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) (x : s.Input)

set_option maxHeartbeats 4000000 in
lemma hits : (t.map S.hit).sum = S.roots t := by
  unfold roots
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    rw [map_cons,sum_cons,hit,filter_cons,map_add,ih]
    split <;> simp

set_option maxHeartbeats 4000000 in
lemma root_check : S.rootCols.holds (S.rows h l t) x ↔ S.roots t = h.map Prod.fst := by
  rw [rootCols,equal_iff,Slots.total_apply,Slots.total_apply,S.row_sum,S.row_sum]
  have g : (h.map fun r => ({r.1} : Multiset B.Stamp)).sum = h.map Prod.fst := by
    simpa only [map_map,Function.comp_def] using sum_map_singleton (h.map Prod.fst)
  simp only [g,S.hits,sum_map_zero,add_zero,zero_add]

set_option maxHeartbeats 4000000 in
lemma bit_check : S.bitCols.holds (S.rows h l t) x ↔ S.replies t = B.wants h l := by
  rw [bitCols,equal_iff,Slots.total_apply,Slots.total_apply,S.row_sum,S.row_sum]
  simp only [sum_map_zero,add_zero,zero_add]
  rfl

set_option maxHeartbeats 4000000 in
lemma color_check : S.colorCols.holds (S.rows h l t) x ↔ Bal S.ports t := by
  rw [colorCols,plain_iff,S.row_sum]
  simp only [sum_map_zero,zero_add]
  exact First.ports_iff _ _

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

abbrev Interior := B.A.Key ⊕ ((Bool × B.Place) ⊕ ((Bool × B.Stamp) ⊕
  ((Bool × B.Message) ⊕ Socket S.Color)))

def inside : Columns s S.Row S.Interior :=
  S.headerCols.plus (S.chainCols.plus (S.rootCols.plus (S.bitCols.plus S.colorCols)))

set_option maxHeartbeats 4000000 in
lemma inside_iff (h l t) (x : s.Input) :
    S.inside.holds (S.rows h l t) x ↔ B.PageChecks h l ∧ S.Local h l t := by
  simp only [inside,Columns.both,S.header_check,S.chain_check,S.root_check,S.bit_check,S.color_check]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b⟩,e,c,d⟩,fun ⟨⟨a,b⟩,e,c,d⟩ => ⟨a,b,c,d,e⟩⟩

def packet {p : B.Profile} (a : S.Pack p) := S.rows p.headers p.lines (S.tiles a)
set_option maxHeartbeats 4000000 in
lemma packet_ok {p : B.Profile} (a : S.Pack p) (x : s.Input) :
    S.inside.holds (S.packet a) x :=
  (S.inside_iff ..).mpr ⟨p.check_pages,S.tiles_good a⟩

set_option maxHeartbeats 4000000 in
lemma read_packet (m : Multiset S.Row) (x : s.Input) (g : S.inside.holds m x) :
    ∃ p : B.Profile, ∃ a : S.Pack p, S.packet a = m := by
  obtain ⟨h,l,t,rfl⟩ := S.split_three m
  obtain ⟨u,v⟩ := (S.inside_iff ..).mp g
  obtain ⟨p,rfl,rfl⟩ := B.recover_pages u
  obtain ⟨a,rfl⟩ := S.restore v
  exact ⟨p,a,rfl⟩

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

open Multiset
set_option maxHeartbeats 4000000 in
lemma pages_count : p.headers.card + p.lines.card = p.volume := by
  have a := p.pages_card
  rw [p.pages_eq,card_add,card_map,card_map] at a
  exact a

set_option maxHeartbeats 4000000 in
lemma sum_head {Y : Type} [AddCommMonoid Y] (f : B.Mark → Y) :
    (p.headers.map f).sum = ∑ i, f (B.mark (p.key i) (p.item i)) := by
  rw [headers,map_tab,sum_tab]

set_option maxHeartbeats 4000000 in
lemma len_sum : (p.headers.map fun r => ((1:ℤ) + r.1.2.val)).sum = p.volume := by
  rw [p.sum_head,volume,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Nat.cast_add,Nat.cast_one]; rfl

set_option maxHeartbeats 4000000 in
lemma card_sum : (p.headers.map fun r => (r.2.1.val : ℤ)).sum = p.mass := by
  rw [p.sum_head,mass,Nat.cast_sum]
  rfl

set_option maxHeartbeats 4000000 in
lemma header_exp : (p.headers.map fun r => r.2.2.val).sum = p.shift :=
  p.sum_head _

set_option maxHeartbeats 4000000 in
lemma packet_sum :
    (p.lines.map fun r => postAt r.2.1 r.2.2.val).sum = p.totals := by
  rw [lines,First.Library.map_pile,Multiset.sum_sum,totals]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_tab,sum_tab]
  rfl

end SumProductProof.Second.Book.Profile

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Columns

open Multiset
variable {s : Scale} {R C E : Type}

def bound (s : Scale) (f : R → C → ℤ) (limit : C → ℤ) : Columns s R C where
  row := f
  ext u c := if u.1 = s.zeroID then -limit c else 0
  threshold _ := false

set_option maxHeartbeats 4000000 in
lemma bound_iff (f : R → C → ℤ) (limit : C → ℤ) (m : Multiset R) (x : s.Input) :
    (bound s f limit).holds m x ↔ ∀ c, (m.map f).sum c ≤ limit c := by
  simp [holds,bound,← sub_eq_add_neg]

def cap (s : Scale) (f : R → ℤ) (k : ℤ) : Columns s R Unit :=
  bound s (fun a _ => f a) (fun _ => k)

set_option maxHeartbeats 4000000 in
lemma cap_iff (f : R → ℤ) (k : ℤ) (m : Multiset R) (x : s.Input) :
    (cap s f k).holds m x ↔ (m.map f).sum ≤ k := by
  rw [cap,bound_iff]
  have h (c : Unit) : (m.map (fun a (_ : Unit) => f a)).sum c = (m.map f).sum := by
    rw [Pi.multiset_sum_apply,map_map]
    rfl
  simp only [h,forall_const]

end SumProductProof.Second.Columns

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def old : Columns s S.Row B.A.Coord where
  row := S.mux (fun _ => 0) (fun r => postAt r.2.1 r.2.2.val) (fun _ => 0)
  ext u := B.A.extCharge u.1 u.2
  threshold := B.A.threshold

def onHeaders (f : B.Mark → ℤ) := S.mux f (fun _ => 0) (fun _ => 0)
def lengthCol := cap s (S.onHeaders (fun r => 1+(r.1.2.val:ℤ))) (allowance s)
def countCol := cap s (S.onHeaders (fun r => (r.2.1.val:ℤ))) B.A.cap
def minCol := cap s (S.onHeaders (fun r => -r.2.2.val)) s.D
def maxCol := cap s (S.onHeaders (fun r => r.2.2.val)) 0
def previous :=
  S.lengthCol.plus (S.countCol.plus (S.minCol.plus (S.maxCol.plus S.old)))

variable {p : B.Profile} (a : S.Pack p)

set_option maxHeartbeats 4000000 in
lemma headers_total (f : B.Mark → ℤ) :
    ((S.packet a).map (S.onHeaders f)).sum = (p.headers.map f).sum := by
  rw [packet,onHeaders,S.row_sum,sum_map_zero,sum_map_zero,add_zero,add_zero]

set_option maxHeartbeats 4000000 in
lemma previous_iff (x : s.Input) : S.previous.holds (S.packet a) x ↔ p.Allowed x := by
  have old_eq : S.old.holds (S.packet a) x ↔
      ∀ c, p.totals c + ∑ z, B.A.extCharge z (x z) c ≤ (B.A.threshold c).toNat := by
    unfold holds old packet
    rw [S.row_sum,sum_map_zero,sum_map_zero,zero_add,add_zero,p.packet_sum]
  simp only [previous,Columns.both,lengthCol,countCol,minCol,maxCol,cap_iff,S.headers_total,
    old_eq,p.len_sum,p.card_sum,sum_map_neg,p.header_exp,Int.ofNat_le,neg_le]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.size,h.card,h.lo,h.hi,h.charge⟩⟩

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open First.Library
def charge (r : S.Tile) := (S.lib (S.tag r)).charge r.2.2
def tariff (r : S.Tile) := (S.lib (S.tag r)).wt r.2.2

variable {p : B.Profile} (a : S.Pack p)

def costs := ∑ i, (S.lib (p.stamp i)).cost (a i).rows
def factor := ∏ i, (S.lib (p.stamp i)).weight (a i).rows
def accepts := S.u.costGate.Accept p.shift (S.costs a)
def power := S.u.costGate.exponent p.shift (S.costs a)

set_option maxHeartbeats 4000000 in
lemma rate : ((S.tiles a).map S.charge).sum = S.costs a := by
  rw [tiles,map_pile,Multiset.sum_sum,costs]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_map]; rfl

set_option maxHeartbeats 4000000 in
lemma rate_at (d : S.u.D) :
    ((S.tiles a).map (fun r => S.charge r d)).sum = S.costs a d := by
  rw [← S.rate a,Pi.multiset_sum_apply,map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma product : ((S.tiles a).map S.tariff).prod = S.factor a := by
  rw [tiles,map_pile,Multiset.prod_sum,factor]
  exact Finset.prod_congr rfl fun _ _ => by rw [map_map]; rfl

set_option maxHeartbeats 4000000 in
lemma records_card : (S.tiles a).card = ∑ i, (a i).rows.card := by
  simp only [tiles,Multiset.card_sum,Multiset.card_map]

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def prices (r : B.Mark) (d : S.u.D) := S.u.costGate.slope d * r.2.2.val
def bill : Columns s S.Row S.u.D :=
  bound s (S.mux S.prices (fun _ => 0) S.charge) S.u.costGate.limit

variable {p : B.Profile} (a : S.Pack p)

set_option maxHeartbeats 4000000 in
lemma sum_prices (d : S.u.D) :
    (p.headers.map S.prices).sum d = S.u.costGate.slope d * p.shift := by
  rw [Pi.multiset_sum_apply,Multiset.map_map,p.sum_head,Profile.shift,Finset.mul_sum]
  rfl

set_option maxHeartbeats 4000000 in
lemma bill_iff (x : s.Input) : S.bill.holds (S.packet a) x ↔ S.accepts a := by
  rw [bill,bound_iff,packet,S.row_sum,sum_map_zero,add_zero,S.rate]
  unfold accepts CostGate.Accept
  refine forall_congr' fun d => ?_
  rw [Pi.add_apply,S.sum_prices,add_comm]

def exponent := S.mux (fun r => r.2.2.val) (fun _ => 0)
  (fun r => S.charge r S.u.costGate.τ)

def weight := S.mux (fun _ => (1:ℤ)) (fun _ => 1) S.tariff

set_option maxHeartbeats 4000000 in
lemma wlimit (r : S.Row) : |S.weight r| ≤ 1 := by
  rcases r with (h|l)|t
  · exact (abs_one : |(1:ℤ)| = 1).le
  · exact (abs_one : |(1:ℤ)| = 1).le
  · exact (S.lib (S.tag t)).cheap _

set_option maxHeartbeats 4000000 in
lemma exponent_eq : ((S.packet a).map S.exponent).sum = S.power a := by
  rw [packet,exponent,S.row_sum,sum_map_zero,add_zero,p.header_exp,S.rate_at]
  rfl

set_option maxHeartbeats 4000000 in
lemma weight_eq : ((S.packet a).map S.weight).prod = S.factor a := by
  have r : ((S.packet a).map S.weight).prod =
      (p.headers.map fun _ => (1:ℤ)).prod * (p.lines.map fun _ => (1:ℤ)).prod *
        ((S.tiles a).map S.tariff).prod :=
    by
      rw [packet,rows,map_add,map_map,map_map,map_add,map_map,map_map,prod_add,prod_add]
      rfl
  rw [r,S.product]
  simp

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

abbrev Prior (B : Book s) := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ B.A.Coord
abbrev Coord := S.Interior ⊕ Prior B ⊕ S.u.D

def tests : Columns s S.Row S.Coord := S.inside.plus (S.previous.plus S.bill)

abbrev output : Soup s where
  Row := S.Row
  Coord := S.Coord
  coord_ne := ⟨.inr (.inr S.u.costGate.τ)⟩
  Key := Unit
  charge := S.tests.row
  extCharge p b := S.tests.ext (p,b)
  threshold := S.tests.threshold
  weight := S.weight
  weight_bound := S.wlimit
  exp := S.exponent
  key _ := ()
  cap := sizeCap s

set_option maxHeartbeats 4000000 in
lemma small : S.output.SmallB := le_rfl

variable {p : B.Profile} (a : S.Pack p)

set_option maxHeartbeats 4000000 in
lemma packet_card : (S.packet a).card = p.volume + ∑ i, (a i).rows.card := by
  rw [packet,rows,card_add,card_map,card_add,card_map,card_map,p.pages_count,card_map,S.records_card]

set_option maxHeartbeats 4000000 in
lemma checks (x : s.Input) :
    S.tests.holds (S.packet a) x ↔ p.Allowed x ∧ S.accepts a := by
  rw [tests,Columns.both,Columns.both,S.previous_iff,S.bill_iff]
  exact and_iff_right (S.packet_ok a x)

set_option maxHeartbeats 4000000 in
lemma term : S.output.term (S.packet a) = (2:ℝ)^S.power a * S.factor a := by
  change (2:ℝ)^((S.packet a).map S.exponent).sum * (((S.packet a).map S.weight).prod : ℤ) = _
  rw [S.exponent_eq,S.weight_eq]

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

variable {p : B.Profile} {x : s.Input} (a : S.Pack p) [s.Ample]
set_option maxHeartbeats 4000000 in
lemma valid_iff : S.output.Valid x (S.packet a) ↔ p.Allowed x ∧ S.accepts a := by
  refine ⟨fun e => (S.checks a x).mp e.charges,fun e => ?_⟩
  obtain ⟨cnt,lo,hi⟩ := S.u.bounds p.len (B.ports (x:=x) ⟨p,e.1⟩) p.bits p.shift e.1.hi a e.2
  have r : S.output.exponent (S.packet a) = S.power a := S.exponent_eq a
  refine ⟨?_,by rw [r]; exact lo,by rw [r]; exact hi,(S.checks a x).mpr e⟩
  rw [S.packet_card]
  exact (Nat.add_le_add e.1.size cnt).trans (size_room s)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma profile_identified {q : B.Profile} (b : S.Pack q) (e : S.packet a = S.packet b) : p = q := by
  have eq : p.pages.map (@Sum.inl B.Page S.Tile) + (S.tiles a).map Sum.inr =
      q.pages.map Sum.inl + (S.tiles b).map Sum.inr := by
    rw [p.pages_eq,q.pages_eq]
    exact e
  exact Profile.pages_inj (unique_two eq).1

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma packet_inj : Function.Injective (S.packet (p:=p)) :=
  fun _ _ h => S.tiles_inj (unique_two h).2

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

abbrev Run (x : s.Input) := Σ p : B.Selected x, S.Pack p.val
variable [s.Ample] {x : s.Input}

def admitRun (z : S.Run x) := S.accepts z.2

def realize (z : {u : S.Run x // S.admitRun u}) : S.output.Config x :=
  ⟨S.packet z.val.2,(S.valid_iff z.val.2).mpr ⟨z.val.1.property,z.property⟩⟩

set_option maxHeartbeats 4000000 in
lemma reversible (x : s.Input) : Function.Bijective (S.realize (x:=x)) := by
  constructor
  · rintro ⟨⟨p,a⟩,e⟩ ⟨⟨q,b⟩,g⟩ h
    have f : S.packet a = S.packet b := congrArg Subtype.val h
    have d : p = q := Subtype.ext (S.profile_identified a b f)
    subst q
    have eq := S.packet_inj f
    subst b
    rfl
  intro m
  have g : S.tests.holds m.val x := m.property.charges
  rw [tests,Columns.both] at g
  obtain ⟨p,a,r⟩ := S.read_packet _ _ g.1
  have h := (S.valid_iff (x:=x) a).mp (by rw [r]; exact m.property)
  exact ⟨⟨⟨⟨p,h.1⟩,a⟩,h.2⟩,Subtype.ext r⟩

set_option maxHeartbeats 4000000 in
lemma identity (x : s.Input) : S.output.val x = S.result x := by
  let := Fintype.ofFinite (B.Selected x)
  let g (z : S.Run x) := (2:ℝ)^S.power z.2 * S.factor z.2
  have e := First.accepted_sum (S.output.configs x).1
    S.admitRun S.realize g (fun m => S.output.term m.val) (S.reversible x) (fun u => S.term _)
  let f (z : S.Run x) := if S.admitRun z then g z else 0
  refine e.trans ((Fintype.sum_sigma f).trans ?_)
  rw [result,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact First.LabelData.vary_sum (fun a => if_congr Iff.rfl rfl rfl)

set_option maxHeartbeats 4000000 in
lemma near (x : s.Input) : Near (1/4) (B.A.val x) (S.output.val x) := by
  rw [S.identity]
  exact S.approximate x

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

abbrev room (s : Scale) (n : ℕ) := s.B (400000+n)
abbrev fee (s : Scale) (n : ℕ) := s.B (1200000+n)
abbrev amplitude (s : Scale) := 2^(s.B 500000)

def give (a : Option C) (z : ℤ) := a.elim (0 : C → ℤ) (fun i => postAt i z)

structure Channels (s : Scale) (x : Codec X) (c : Codec C) (n : ℕ) where
  I : Type
  [fin : Fintype I]
  count : Nat.card I ≤ room s n
  dest : I → X → Option C
  value : I → X → ℤ
  access : ∀ i, c.option.Easy (fan s) x.src (fee s n) (dest i)
  digits : ∀ i, Digits (fan s) x.src (fee s n) (value i)
  bound : ∀ i r, (value i r).natAbs ≤ amplitude s
instance instP52Channelsfin : (fun {α : Sort _} (_ : α) => α) (@Channels.fin) := @Channels.fin

def Channels.net (u : Channels s x c n) (r : X) := ∑ i, give (u.dest i r) (u.value i r)

def Emit (s : Scale) (x : Codec X) (c : Codec C) (n : ℕ) (f : X → C → ℤ) :=
  ∃ u : Channels s x c n, ∀ r, f r = u.net r

set_option maxHeartbeats 4000000 in
lemma fee_le {a b : ℕ} (s : Scale) (h : a ≤ b) : fee s a ≤ fee s b :=
  s.B_mono (Nat.add_le_add_left h _)
set_option maxHeartbeats 4000000 in
lemma room_le {a b : ℕ} (s : Scale) (h : a ≤ b) : room s a ≤ room s b :=
  s.B_mono (Nat.add_le_add_left h _)
set_option maxHeartbeats 4000000 in
lemma fee_succ (s : Scale) (n) : fee s n+1 ≤ fee s (n+1) := by
  have h : 1 ≤ fee s n := s.B_pos _
  simpa only [fee,max_self,add_assoc] using Scale.Bsum (s:=s)
    (i:=1200000+n) (j:=1200000+n) le_rfl h
set_option maxHeartbeats 4000000 in
lemma room_sum (s : Scale) (n m) :
    room s n + room s m ≤ room s (max n m+1) := by
  refine (Scale.Bsum (s:=s) (i:=400000+n) (j:=400000+m) le_rfl le_rfl).trans ?_
  exact s.B_mono (by omega)

set_option maxHeartbeats 4000000 in
lemma Emit.mono {f : X → C → ℤ} (h : Emit s x c n f) (e : n ≤ m) : Emit s x c m f := by
  obtain ⟨u,h⟩ := h
  exact ⟨⟨u.I,u.count.trans (room_le s e),u.dest,u.value,
    fun i => (u.access i).mono (fee_le s e),fun i => (u.digits i).mono (fee_le s e),u.bound⟩,h⟩

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Channels
variable [Nonempty C] (v : Channels s x c 11)

def realDst (i : v.I) (r : X) := (v.dest i r).getD (Classical.arbitrary C)
def realAmt (i : v.I) (r : X) := if (v.dest i r).isSome then v.value i r else 0

set_option maxHeartbeats 4000000 in
lemma real_net (r : X) : v.net r = ∑ i, postAt (v.realDst i r) (v.realAmt i r) := by
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold realDst realAmt give
  cases v.dest i r <;> simp

omit [Nonempty C] in
set_option maxHeartbeats 4000000 in
lemma real_small (i : v.I) (r : X) : (v.realAmt i r).natAbs ≤ 2^(fields s) := by
  unfold realAmt
  split
  · exact (v.bound i r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  exact Nat.zero_le _

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma real_easy (i : v.I) :
    c.Easy (fan s) x.src (s.B 2000000) (v.realDst i) := by
  intro j
  have a := v.access i
  refine ((Bit.ite a.isSome.test (a (.inr j))
    (Bit.const (k:=0) (c.val (Classical.arbitrary C) j))).mono ?_).congr ?_
  · unfold fee
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  intro r
  unfold realDst
  cases v.dest i r <;> rfl

omit [Nonempty C] in
set_option maxHeartbeats 4000000 in
lemma real_digits (i : v.I) :
    Digits (fan s) x.src (s.B 2000000) (v.realAmt i) := by
  refine (Digits.ite (v.access i).isSome.test (v.digits i) (Digits.const (k:=0) 0)).mono ?_
  unfold fee
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
end Channels

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {A : Soup s} {c₀ : Codec A.Coord} {q : X → A.Coord → ℤ} [s.Ample]

set_option maxHeartbeats 4000000 in
lemma Emit.pad (a : Emit s x c₀ 11 q) :
    ∃ p : A.Postings q, ∀ j, c₀.Easy (fan s) x.src (s.B 2000000) (p.dst j) ∧
      Digits (fan s) x.src (s.B 2000000) (p.amount j) := by
  obtain ⟨v,h⟩ := a
  let i : v.I ↪ Fin (fields s) := (Finite.equivFin v.I).toEmbedding.trans
    (Fin.castLEEmb (v.count.trans (s.B_mono (by decide))))
  let u := Function.extend i v.realDst (fun _ _ => Classical.arbitrary A.Coord)
  let z := Function.extend i v.realAmt (fun _ _ => (0:ℤ))
  refine ⟨⟨u,z,?_,?_⟩,?_⟩
  · intro j r
    by_cases e : j ∈ Set.range i
    · obtain ⟨k,rfl⟩ := e
      rw [show z (i k) = v.realAmt k from i.injective.extend_apply _ _ _]
      exact v.real_small k r
    rw [show z j = (fun _ => 0) from Function.extend_apply' _ _ _ e]
    exact Nat.zero_le _
  · intro r
    rw [h,v.real_net]
    apply Fintype.sum_of_injective i i.injective
    · intro j e
      simp only [z,Function.extend_apply' _ _ j e,postAt_zero]
    intro j
    simp only [u,z,i.injective.extend_apply]
  intro j
  change c₀.Easy _ _ _ (u j) ∧ Digits _ _ _ (z j)
  by_cases e : j ∈ Set.range i
  · obtain ⟨k,rfl⟩ := e
    simp only [u,z,i.injective.extend_apply]
    exact ⟨v.real_easy k,v.real_digits k⟩
  simp only [u,z,Function.extend_apply' _ _ _ e]
  exact ⟨.const _,.const _⟩

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns

abbrev tileCode := B.fmt.label.prod (tiny S.Cell)
abbrev colorCode := B.fmt.label.prod (tiny S.Dye)
abbrev rowCode := B.pageCode.sum S.tileCode
abbrev placeCode (B : Book s) := B.fmt.label.prod (tiny (Pos s))
abbrev stampCode (B : Book s) := B.fmt.label.prod (fin (listCap s+1))
abbrev msgCode (B : Book s) := (B.fmt.label.prod (tiny B.Pin)).prod bool
abbrev sockCode := S.colorCode.prod S.colorCode
abbrev insideCode := B.fmt.label.sum ((bool.prod (placeCode B)).sum
  ((bool.prod (stampCode B)).sum ((bool.prod (msgCode B)).sum S.sockCode)))
abbrev oldCode (B : Book s) := (tiny Unit).sum ((tiny Unit).sum ((tiny Unit).sum
  ((tiny Unit).sum B.fmt.coord)))
abbrev coordCode := S.insideCode.sum ((oldCode B).sum (tiny S.u.D))

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

def item (a : Option C) : Multiset C := a.elim 0 (fun u => {u})
def PacketList (s : Scale) (x : Codec X) (c : Codec C) (f : X → Multiset C) :=
  ∃ (I : Type) (_ : Fintype I) (g : I → X → Option C), Nat.card I ≤ room s 0 ∧
    (∀ i, c.option.Easy (fan s) x.src (fee s 0) (g i)) ∧ ∀ r, f r = ∑ i, item (g i r)

namespace PacketList

set_option maxHeartbeats 4000000 in
lemma singleton {g : X → Option C} (h : c.option.Easy (fan s) x.src (fee s 0) g) :
    PacketList s x c (fun r => item (g r)) :=
  ⟨Unit,inferInstance,fun _ => g,by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _,
    fun _ => h,by simp⟩

set_option maxHeartbeats 4000000 in
lemma empty : PacketList s x c (fun _ => 0) :=
  singleton (g:=fun _ => none) (.const _)

set_option maxHeartbeats 4000000 in
lemma one {g : X → C} (h : c.Easy (fan s) x.src (fee s 0) g) :
    PacketList s x c (fun r => {g r}) :=
  singleton (g:=fun r => some (g r)) h.some

set_option maxHeartbeats 4000000 in
lemma many [Finite I] (g : X → I → C) (count : Nat.card I ≤ room s 0)
    (h : ∀ i, c.Easy (fan s) x.src (fee s 0) (fun r => g r i)) :
    PacketList s x c (fun r => Multiset.tab (g r)) := by
  let t := Fintype.ofFinite I
  exact ⟨I,t,fun i r => some (g r i),count,fun i => (h i).some,fun _ => Multiset.tab_eq_sum _⟩
end PacketList

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {D' : Signals X} {w k : ℕ} {a : X → Option C} {b : X → Option D}

set_option maxHeartbeats 4000000 in
lemma left_tag (h : c.option.Easy w D' k a) :
    (c.sum d).option.Easy w D' k (fun r => (a r).map Sum.inl) := by
  rintro (_|((_ | i) | j))
  · exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  · exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  · exact (h (.inr i)).congr (fun r => by dsimp only; cases a r <;> rfl)
  exact (Bit.const false).congr (fun r => by dsimp only; cases j <;> cases a r <;> rfl)

set_option maxHeartbeats 4000000 in
lemma right_tag (h : d.option.Easy w D' k b) :
    (c.sum d).option.Easy w D' k (fun r => (b r).map Sum.inr) := by
  rintro (_|(j | (_ | i)))
  · exact h.isSome.congr (fun r => by dsimp only; cases b r <;> rfl)
  · exact (Bit.const false).congr (fun r => by dsimp only; cases j <;> cases b r <;> rfl)
  · exact h.isSome.congr (fun r => by dsimp only; cases b r <;> rfl)
  exact (h (.inr i)).congr (fun r => by dsimp only; cases b r <;> rfl)

set_option maxHeartbeats 4000000 in
lemma give_left (u : Option C) (z : ℤ) :
    give (u.map (Sum.inl (β:=D))) z = Sum.elim (give u z) 0 := by
  funext t
  cases u <;> cases t <;> simp [give,postAt]

set_option maxHeartbeats 4000000 in
lemma give_right (u : Option D) (z : ℤ) :
    give (u.map (Sum.inr (α:=C))) z = Sum.elim (0 : C → ℤ) (give u z) := by
  funext t
  cases u <;> cases t <;> simp [give,postAt]

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

open Columns

set_option maxHeartbeats 4000000 in
lemma flag_tag {a : X → Option C} (h : c.option.Easy (fan s) x.src (fee s 0) a) (b : Bool) :
    (bool.prod c).option.Easy (fan s) x.src (fee s 0) (fun r => (a r).map (b,·)) := by
  rintro (_|(_|i))
  · exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  · cases b
    · exact (Bit.const false).congr (fun r => by dsimp only; cases a r <;> rfl)
    exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  exact (h (.inr i)).congr (fun r => by dsimp only; cases a r <;> rfl)

def polarity (b rev : Bool) : ℤ := if b = rev then -1 else 1

set_option maxHeartbeats 4000000 in
lemma flag_sum (u : Option C) (rev : Bool) :
    (∑ b, give (u.map (b,·)) (polarity b rev)) =
      if rev then -send C (item u) else send C (item u) := by
  funext j
  cases rev <;> cases u <;>
    simp [item,give,polarity,send,twin,First.pairCharge,postAt]
  <;> split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
lemma PacketList.signed {f : X → Multiset C} (a : PacketList s x c f) (rev : Bool) :
    Emit s x (bool.prod c) 1 (fun r => if rev then -send C (f r) else send C (f r)) := by
  obtain ⟨I,fi,g,count,cheap,eq⟩ := a
  refine ⟨⟨I × Bool,?_,fun i r => (g i.1 r).map (i.2,·),fun i _ => polarity i.2 rev,
    fun i => (flag_tag (cheap i.1) i.2).mono (fee_le s (by decide)),
    fun i => .const _,?_⟩,?_⟩
  · rw [Nat.card_prod,show Nat.card Bool = 2 by simp]
    exact Scale.Bprod count s.two_B
  · intro i _
    unfold polarity
    split <;> exact Nat.one_le_pow _ _ (by decide)
  intro r
  change _ = ∑ i : I × Bool, give ((g i.1 r).map (i.2,·)) (polarity i.2 rev)
  simp only [Fintype.sum_prod_type,eq,map_sum]
  cases rev <;> simp only [flag_sum,ite_true,Bool.false_eq_true,ite_false,Finset.sum_neg_distrib]

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Emit
set_option maxHeartbeats 4000000 in
lemma zero : Emit s x c 0 (fun _ => 0) := by
  refine ⟨⟨Empty,by simp,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim⟩,?_⟩
  intro r
  simp [Channels.net]

set_option maxHeartbeats 4000000 in
lemma one {f : X → C} {a : X → ℤ} (h : c.Easy (fan s) x.src (fee s n) f)
    (v : Digits (fan s) x.src (fee s n) a) (small : ∀ r, (a r).natAbs ≤ amplitude s) :
    Emit s x c n (fun r => postAt (f r) (a r)) := by
  refine ⟨⟨Unit,by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _,
    fun _ => some ∘ f,fun _ => a,fun _ => h.some,fun _ => v,fun _ => small⟩,?_⟩
  intro r
  simp [Channels.net,give]

set_option maxHeartbeats 4000000 in
lemma add {f g : X → C → ℤ} (a : Emit s x c n f) (b : Emit s x c m g) :
    Emit s x c (max n m+1) (fun r => f r + g r) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨⟨u.I ⊕ v.I,?_,Sum.elim u.dest v.dest,Sum.elim u.value v.value,?_,?_,?_⟩,?_⟩
  · rw [Nat.card_sum]
    exact (Nat.add_le_add u.count v.count).trans (room_sum s n m)
  · rintro (i|i)
    · exact (u.access i).mono (fee_le s (by omega))
    exact (v.access i).mono (fee_le s (by omega))
  · rintro (i|i)
    · exact (u.digits i).mono (fee_le s (by omega))
    exact (v.digits i).mono (fee_le s (by omega))
  · rintro (i|i)
    · exact u.bound i
    exact v.bound i
  intro r
  refine (congrArg₂ (· + ·) (hu r) (hv r)).trans ?_
  exact (Fintype.sum_sum_type (Sum.elim (fun i => give (u.dest i r) (u.value i r))
    (fun j => give (v.dest j r) (v.value j r)))).symm.trans (by
      simp only [Channels.net,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr])
end Emit

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Emit
set_option maxHeartbeats 4000000 in
lemma optional {f : X → C → ℤ} (a : Emit s x c n f) {u : Y → Option X}
    (p : x.option.Easy (fan s) y.src 0 u) :
    Emit s y c (n+1) (fun r => (u r).elim 0 f) := by
  obtain ⟨v,h⟩ := a
  refine ⟨⟨v.I,v.count.trans (room_le s (by omega)),
    fun i r => (u r).elim none (v.dest i),fun i r => (u r).elim 0 (v.value i),
    fun i => (optional_field (v.access i) p none).mono (fee_succ s n),
    fun i => (optional_digits (v.digits i) p 0).mono (fee_succ s n),?_⟩,?_⟩
  · intro i r
    cases u r with
    | none => exact Nat.zero_le _
    | some t => exact v.bound i t
  intro r
  simp only [Channels.net]
  cases u r with
  | none => simp [give]
  | some t => exact h t

set_option maxHeartbeats 4000000 in
lemma choice {f : X → C → ℤ} {g : Y → C → ℤ} (a : Emit s x c n f) (b : Emit s y c m g) :
    Emit s (x.sum y) c (max (n+1) (m+1)+1) (Sum.elim f g) := by
  have e := Easy.id (w:=fan s) (k:=0) (x.sum y)
  have q := (a.optional e.getLeft?).add (b.optional e.getRight?)
  have eq : Sum.elim f g = fun r : X ⊕ Y =>
      r.getLeft?.elim 0 f + r.getRight?.elim 0 g := by
    funext r
    cases r <;> simp
  rw [eq]
  exact q
end Emit

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns

variable {C : Type} {c : Codec C}

set_option maxHeartbeats 4000000 in
lemma send_mux {f : B.Mark → Multiset C} {g : B.Line → Multiset C} {d : S.Tile → Multiset C}
    (a : PacketList s B.markCode c f) (b : PacketList s B.lineCode c g)
    (e : PacketList s S.tileCode c d) (rev : Bool) :
    Emit s S.rowCode (bool.prod c) 5 (fun r =>
      if rev then -send C (S.mux f g d r) else send C (S.mux f g d r)) := by
  obtain ⟨u,hu⟩ := ((a.signed rev).choice (b.signed rev)).choice (e.signed rev)
  refine ⟨u,?_⟩
  rintro ((r|r)|r)
  · exact hu (.inl (.inl r))
  · exact hu (.inl (.inr r))
  exact hu (.inr r)

set_option maxHeartbeats 4000000 in
lemma exchange {f f' : B.Mark → Multiset C} {g g' : B.Line → Multiset C}
    {d d' : S.Tile → Multiset C}
    (a : PacketList s B.markCode c f) (b : PacketList s B.lineCode c g)
    (e : PacketList s S.tileCode c d)
    (a' : PacketList s B.markCode c f') (b' : PacketList s B.lineCode c g')
    (e' : PacketList s S.tileCode c d') :
    Emit s S.rowCode (bool.prod c) 6
      (equal s (S.mux f g d) (S.mux f' g' d')).row := by
  have h := (S.send_mux a b e false).add (S.send_mux a' b' e' true)
  simp only [Bool.false_eq_true,ite_true,ite_false] at h
  simp only [equal,plain,sub_eq_add_neg]
  exact h

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {a : X → Y}

set_option maxHeartbeats 4000000 in
lemma direct_read (h : y.Easy (fan s) x.src 0 a) (small : y.len ≤ fan s) (f : Y → C) :
    c.Easy (fan s) x.src 1 (fun r => f (a r)) := by
  intro i
  simpa only [Nat.mul_zero,Nat.zero_add] using h.tableBit small (fun z => c.val (f z) i)

set_option maxHeartbeats 4000000 in
lemma key_pair {v : X → C} {u : X → Option D} (h : c.Easy (fan s) x.src 0 v)
    (e : d.option.Easy (fan s) x.src 1 u) :
    (c.prod d).option.Easy (fan s) x.src (fee s 0) (fun r => (u r).map (v r,·)) := by
  have l : 2 ≤ fee s 0 := s.two_B.trans (s.B_mono (by decide))
  rintro (_|(i|i))
  · exact (e.isSome.mono (by omega)).congr (fun r => by dsimp only; cases u r <;> rfl)
  · refine ((Bit.ite e.isSome.test (h i) (Bit.const (k:=0) false)).mono
      (show 1+0+0+1 ≤ fee s 0 from l)).congr ?_
    intro r
    dsimp only
    cases u r <;> rfl
  exact ((e (.inr i)).mono (by omega)).congr (fun r => by dsimp only; cases u r <;> rfl)

set_option maxHeartbeats 4000000 in
lemma with_key {v : X → C} (h : c.Easy (fan s) x.src 0 v)
    (p : y.Easy (fan s) x.src 0 a) (small : y.len ≤ fan s) (f : Y → Option D) :
    PacketList s x (c.prod d) (fun r => item ((f (a r)).map (v r,·))) :=
  PacketList.singleton (key_pair h (direct_read p small f))

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns

variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma length_count (s : Scale) [s.Ample] : Nat.card (Len s) ≤ s.B (listDegree+2) := by
  rw [Len,Nat.card_fin]
  unfold listCap
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma sigma_width {Y : Len s → Type} [∀ i, Finite (Y i)]
    (h : ∀ i, Nat.card (Y i) ≤ 2^(s.B 600)) : (tiny (Sigma Y)).len ≤ s.B 620 := by
  rw [len_tiny,Nat.clog_le_iff_le_pow (by decide)]
  have a : Nat.card (Len s) ≤ 2^(s.B 2) := by
    rw [← Nat.clog_le_iff_le_pow (by decide)]
    exact Scale.local_log (length_count s) (by decide)
  refine (Grammar.card_semidirect a h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma cell_bits : (tiny S.Cell).len ≤ s.B 620 :=
  sigma_width (Y:=fun i => (S.u.kit i).R) fun i => (S.u.tiny i).records

set_option maxHeartbeats 4000000 in
lemma dye_bits : (tiny S.Dye).len ≤ s.B 620 := by
  let inst (m) := (S.u.tiny m).finiteKey
  exact sigma_width (Y:=fun i => (S.u.kit i).K) fun i => (S.u.tiny i).alphabet

set_option maxHeartbeats 4000000 in
lemma pin_bits (B : Book s) : (tiny B.Pin).len ≤ s.B 2 := by
  rw [len_tiny]
  have h (m : Len s) : Nat.card (Fin (B.terminals m)) ≤ s.B (10^16) := by
    rw [Nat.card_fin]; exact B.terminal_limit m
  have e := Grammar.card_semidirect (Y:=fun i => Fin (B.terminals i)) (length_count s) h
  rw [← s.B_add] at e
  exact Scale.local_log e (by decide)

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma len_short (s : Scale) [s.Ample] : (fin (listCap s+1)).len ≤ fan s :=
  (len_fin _).le.trans ((small_log s).trans (s.B_mono (by decide)))

set_option maxHeartbeats 4000000 in
lemma pos_short (s : Scale) [s.Ample] : (tiny (Pos s)).len ≤ fan s :=
  (pos_bits s).trans (s.B_mono (by decide))

def needed (m : Len s) (i : ℕ) : Option (Pos s) :=
  if h : i < m.val then some ⟨m,⟨i,h⟩⟩ else none

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma request_eq (k : B.A.Key) (m : Len s) (i : ℕ) :
    B.request k m i = item ((needed m i).map (k,·)) := by
  unfold request needed
  split <;> rfl

set_option maxHeartbeats 4000000 in
lemma starts (B : Book s) :
    PacketList s B.markCode (placeCode B) (fun a => B.start a.1) := by
  have h := (Easy.id (w:=fan s) (k:=0) B.markCode).fst
  simp only [start,request_eq]
  exact with_key h.fst h.snd (len_short s) (fun m => needed m 0)

set_option maxHeartbeats 4000000 in
lemma successors (B : Book s) :
    PacketList s B.lineCode (placeCode B) (fun a => B.step a.1) := by
  have h := (Easy.id (w:=fan s) (k:=0) B.lineCode).fst
  simp only [step,request_eq]
  exact with_key h.fst h.snd (pos_short s) (fun j => needed j.1 (j.2.val+1))

set_option maxHeartbeats 4000000 in
lemma chain_run : Emit s S.rowCode (bool.prod (placeCode B)) 6 S.chainCols.row :=
  S.exchange (starts B) (successors B) .empty .empty
    (.one (Easy.id (w:=fan s) (k:=fee s 0) B.lineCode).fst) .empty

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma cell_short : (tiny S.Cell).len ≤ fan s :=
  S.cell_bits.trans (s.B_mono (by decide))

def first? (a : S.Cell) : Option (Len s) :=
  if (S.u.kit a.1).terminal a.2 = some ⟨0,(S.u.kit a.1).pos⟩ then some a.1 else none

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma hit_eq (r : S.Tile) : S.hit r = item ((S.first? r.2).map (r.1,·)) := by
  unfold hit first? initial lib tag
  dsimp only
  split <;> rfl

set_option maxHeartbeats 4000000 in
lemma root_run : Emit s S.rowCode (bool.prod (stampCode B)) 6 S.rootCols.row := by
  have t := Easy.id (w:=fan s) (k:=0) S.tileCode
  have u : PacketList s S.tileCode (stampCode B) S.hit := by
    rw [funext S.hit_eq]
    exact with_key t.fst t.snd S.cell_short S.first?
  exact S.exchange .empty .empty u
    (.one (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).fst) .empty .empty

def reply (a : S.Cell) : Option (B.Pin × Bool) :=
  ((S.u.kit a.1).terminal a.2).map fun i => (⟨a.1,i⟩,(S.u.kit a.1).bit a.2)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma reply_eq (r : S.Tile) :
    S.offer r = item ((S.reply r.2).map fun p => ((r.1,p.1),p.2)) := by
  unfold offer Knit.sendBit reply lib tag
  dsimp only
  cases (S.u.kit r.2.1).terminal r.2.2 <;> rfl

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {E : Type} {e : Codec E}

set_option maxHeartbeats 4000000 in
lemma key_triple {v : X → C} {u : X → Option (D × E)} (h : c.Easy (fan s) x.src 0 v)
    (g : (d.prod e).option.Easy (fan s) x.src 1 u) :
    ((c.prod d).prod e).option.Easy (fan s) x.src (fee s 0)
      (fun r => (u r).map fun p => ((v r,p.1),p.2)) := by
  have a := key_pair h g
  rintro (_|((i|i)|i))
  · exact a.isSome.congr (fun r => by dsimp only; cases u r <;> rfl)
  · exact (a (.inr (.inl i))).congr (fun r => by dsimp only; cases u r <;> rfl)
  · exact (a (.inr (.inr (.inl i)))).congr (fun r => by dsimp only; cases u r <;> rfl)
  exact (a (.inr (.inr (.inr i)))).congr (fun r => by dsimp only; cases u r <;> rfl)

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma head_messages (B : Book s) :
    PacketList s B.markCode (msgCode B) (fun a => tab (B.headBit a)) := by
  refine PacketList.many B.headBit (B.head_size.trans (s.B_mono (by decide))) ?_
  intro i
  have a := Easy.id (w:=fan s) (k:=0) B.markCode
  have u : B.headCode.Easy (fan s) B.markCode.src 0 (fun r => (r.1.1,r.2)) :=
    a.fst.fst.prod a.snd
  exact ((a.fst.fst.mono (Nat.zero_le _)).prod
    ((direct_read (c:=tiny B.Pin) a.fst.snd (len_short s) (fun m => B.headPin m i)).mono
      (s.B_pos _))).prod (easy_bool_iff.mpr ((u i).mono (Nat.zero_le _)))

set_option maxHeartbeats 4000000 in
lemma line_messages (B : Book s) :
    PacketList s B.lineCode (msgCode B) (fun a => tab (B.lineBit a)) := by
  refine PacketList.many B.lineBit (B.block_size.trans (s.B_mono (by decide))) ?_
  intro i
  have a := Easy.id (w:=fan s) (k:=0) B.lineCode
  exact ((a.fst.fst.mono (Nat.zero_le _)).prod
    ((direct_read (c:=tiny B.Pin) a.fst.snd (pos_short s) (fun p => B.linePin p i)).mono
      (s.B_pos _))).prod (easy_bool_iff.mpr ((a.snd i).mono (Nat.zero_le _)))

set_option maxHeartbeats 4000000 in
lemma tile_messages : PacketList s S.tileCode (msgCode B) S.offer := by
  have a := Easy.id (w:=fan s) (k:=0) S.tileCode
  rw [funext S.reply_eq]
  exact PacketList.singleton (key_triple a.fst
    (direct_read (c:=((tiny B.Pin).prod bool).option) a.snd S.cell_short S.reply))

set_option maxHeartbeats 4000000 in
lemma bit_run : Emit s S.rowCode (bool.prod (msgCode B)) 6 S.bitCols.row :=
  S.exchange .empty .empty S.tile_messages (head_messages B) (line_messages B) .empty

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

set_option maxHeartbeats 4000000 in
lemma Emit.array [Fintype I] {f : X → C → ℤ} (card : Nat.card I ≤ room s n)
    (p : I → X → C) (v : I → X → ℤ)
    (addr : ∀ i, c.Easy (fan s) x.src (fee s n) (p i))
    (a : ∀ i, Digits (fan s) x.src (fee s n) (v i))
    (b : ∀ i r, (v i r).natAbs ≤ amplitude s)
    (spec : ∀ r, f r = ∑ i, postAt (p i r) (v i r)) : Emit s x c n f :=
  ⟨⟨I,card,fun i r => some (p i r),v,fun i => (addr i).some,a,b⟩,spec⟩

set_option maxHeartbeats 4000000 in
lemma Emit.each [Finite C] {f : X → C → ℤ} (card : Nat.card C ≤ room s n)
    (a : ∀ i, Digits (fan s) x.src (fee s n) (fun r => f r i))
    (b : ∀ i r, (f r i).natAbs ≤ amplitude s) : Emit s x c n f := by
  let := Fintype.ofFinite C
  refine Emit.array card (fun i _ => i) (fun i r => f r i) (fun i => .const i) a b ?_
  intro r
  funext i
  simp [Finset.sum_apply,postAt]

set_option maxHeartbeats 4000000 in
lemma Emit.singleton {f : X → ℤ} (a : Digits (fan s) x.src (fee s n) f)
    (b : ∀ r, (f r).natAbs ≤ amplitude s) :
    Emit s x (tiny Unit) n (fun r _ => f r) :=
  .each (by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _) (fun _ => a) (fun _ => b)

set_option maxHeartbeats 4000000 in
lemma amplitude_pos (s : Scale) : 1 ≤ amplitude s := Nat.one_le_pow _ _ (by decide)

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

def colors (a : S.Cell) (i : Port) : Socket S.Dye :=
  (⟨a.1,((S.u.kit a.1).sock a.2 i).1⟩,⟨a.1,((S.u.kit a.1).sock a.2 i).2⟩)

set_option maxHeartbeats 4000000 in
lemma color_easy (i : Port) :
    S.sockCode.Easy (fan s) S.tileCode.src (fee s 0) (fun r => S.ports r i) := by
  have a := Easy.id (w:=fan s) (k:=0) S.tileCode
  have h := direct_read (c:=(tiny S.Dye).prod (tiny S.Dye)) a.snd S.cell_short
    (fun r => S.colors r i)
  have k := a.fst.mono (show 0 ≤ 1 by decide)
  exact ((k.prod h.fst).prod (k.prod h.snd)).mono (s.B_pos _)

set_option maxHeartbeats 4000000 in
lemma colors_emit : Emit s S.tileCode S.sockCode 0 (First.portCharge S.ports) := by
  refine Emit.array (I:=Port × Bool) ?_
    (fun i r => if i.2 then S.ports r i.1 else (S.ports r i.1).swap)
    (fun i _ => polarity i.2 false) ?_ (fun _ => .const _) ?_ ?_
  · rw [Nat.card_prod,Port,Nat.card_fin,show Nat.card Bool = 2 by simp]
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  · rintro ⟨i,b⟩
    have u := S.color_easy i
    cases b
    · exact u.snd.prod u.fst
    exact u
  · rintro ⟨i,b⟩ r
    cases b <;> exact amplitude_pos s
  intro r
  rw [Fintype.sum_prod_type]
  simp [First.portCharge,First.pairCharge,polarity]

set_option maxHeartbeats 4000000 in
lemma color_run : Emit s S.rowCode S.sockCode 4 S.colorCols.row :=
  (Emit.zero.choice Emit.zero).choice S.colors_emit

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Emit
set_option maxHeartbeats 4000000 in
lemma left {f : X → C → ℤ} (a : Emit s x c n f) :
    Emit s x (c.sum d) n (fun r => Sum.elim (f r) (0 : D → ℤ)) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨⟨u.I,u.count,fun i r => (u.dest i r).map Sum.inl,u.value,
    fun i => left_tag (u.access i),u.digits,u.bound⟩,?_⟩
  intro r
  funext j
  cases j <;> simp [Channels.net,give_left,hu,Finset.sum_apply]

set_option maxHeartbeats 4000000 in
lemma right {g : X → D → ℤ} (a : Emit s x d n g) :
    Emit s x (c.sum d) n (fun r => Sum.elim (0 : C → ℤ) (g r)) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨⟨u.I,u.count,fun i r => (u.dest i r).map Sum.inr,u.value,
    fun i => right_tag (u.access i),u.digits,u.bound⟩,?_⟩
  intro r
  funext j
  cases j <;> simp [Channels.net,give_right,hu,Finset.sum_apply]

set_option maxHeartbeats 4000000 in
lemma combine {f : X → C → ℤ} {g : X → D → ℤ} (a : Emit s x c n f) (b : Emit s x d m g) :
    Emit s x (c.sum d) (max n m+1) (fun r => Sum.elim (f r) (g r)) := by
  have e : (fun r => Sum.elim (f r) (g r)) =
      (fun r => (Sum.elim (f r) (0 : D → ℤ)) + (Sum.elim (0 : C → ℤ) (g r))) := by
    funext r j
    cases j <;> simp
  rw [e]
  exact a.left.add b.right
end Emit

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma header_run : Emit s S.rowCode B.fmt.label 4 S.headerCols.row := by
  have a : Emit s B.markCode B.fmt.label 0 (fun r => postAt r.1.1 1) :=
    Emit.one (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).fst.fst
      (.const _) (fun _ => amplitude_pos s)
  exact (a.choice Emit.zero).choice Emit.zero

set_option maxHeartbeats 4000000 in
lemma inside_run : Emit s S.rowCode S.insideCode 10 S.inside.row :=
  S.header_run.combine (S.chain_run.combine (S.root_run.combine (S.bit_run.combine S.color_run)))

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma inside_ext : Emit s (inputCodec s) S.insideCode 0 S.inside.ext := by
  have z : S.inside.ext = fun _ => 0 := by
    funext p j
    rcases j with a|(a|(a|(a|a))) <;> rfl
  rw [z]
  exact Emit.zero

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma value_room (a : Amount s) : a.val.natAbs ≤ amplitude s :=
  a.property.trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))

set_option maxHeartbeats 4000000 in
lemma list_room (s : Scale) [s.Ample] : listCap s + 1 ≤ amplitude s :=
  (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) ((small_log s).trans (s.B_mono (by decide))))

set_option maxHeartbeats 4000000 in
lemma length_room (r : B.Mark) : (1+(r.1.2.val : ℤ)).natAbs ≤ amplitude s := by
  have a : r.1.2.val + 1 ≤ listCap s+1 := r.1.2.isLt
  rw [add_comm,← Int.natCast_one,← Nat.cast_add,Int.natAbs_natCast]
  exact a.trans (list_room s)

set_option maxHeartbeats 4000000 in
lemma count_room (r : B.Mark) : (r.2.1.val : ℤ).natAbs ≤ amplitude s := by
  rw [Int.natAbs_natCast]
  have a : r.2.1.val ≤ groupCap s := Nat.le_of_lt_succ r.2.1.isLt
  exact a.trans ((one_field s).trans ((Nat.le_succ _).trans (list_room s)))

set_option maxHeartbeats 4000000 in
lemma D_room (s : Scale) [s.Ample] : s.D ≤ amplitude s := by
  rw [Scale.D,Scale.N,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma tile_room (r : S.Tile) (i : S.u.D) : (S.charge r i).natAbs ≤ amplitude s := by
  have a := (S.u.tiny r.2.1).charge r.2.2 i
  rw [← Int.natCast_natAbs] at a
  exact (Int.ofNat_le.mp a).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma price_room (r : B.Mark) (i : S.u.D) : (S.prices r i).natAbs ≤ amplitude s := by
  have h := S.u.slope i
  rw [← Int.natCast_natAbs] at h
  rw [prices,Int.natAbs_mul]
  have l : (S.u.costGate.slope i).natAbs ≤ 1 := Int.ofNat_le.mp h
  exact (Nat.mul_le_mul l (value_room r.2.2)).trans (one_mul _).le

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma from_mark {f : B.Mark → ℤ} (h : Digits (fan s) B.markCode.src (fee s 0) f)
    (v : ∀ r, (f r).natAbs ≤ amplitude s) :
    Emit s S.rowCode (tiny Unit) 4 (fun r _ => S.onHeaders f r) := by
  have e : (fun r (_ : Unit) => S.onHeaders f r) =
      S.mux (fun r (_ : Unit) => f r) (fun _ => 0) (fun _ => 0) := by
    funext r i
    rcases r with (r|r)|r <;> rfl
  rw [e]
  exact ((Emit.singleton h v).choice Emit.zero).choice Emit.zero

set_option maxHeartbeats 4000000 in
lemma length_run : Emit s S.rowCode (tiny Unit) 4 S.lengthCol.row := by
  have t := (Easy.id (w:=fan s) (k:=0) B.markCode).fst.snd.fin_val.cast
  refine S.from_mark ?_ length_room
  exact ((Digits.const (k:=0) 1).add t _ length_room).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma count_run : Emit s S.rowCode (tiny Unit) 4 S.countCol.row :=
  S.from_mark (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).snd.fst.fin_val.cast count_room

set_option maxHeartbeats 4000000 in
lemma min_run : Emit s S.rowCode (tiny Unit) 4 S.minCol.row := by
  have t := (Easy.id (w:=fan s) (k:=0) B.markCode).snd.snd.signed_val
  have g (r : B.Mark) : ((0:ℤ)-r.2.2.val).natAbs ≤ amplitude s := by
    rw [zero_sub,Int.natAbs_neg]
    exact value_room _
  refine S.from_mark ?_ (fun r => by rw [Int.natAbs_neg]; exact value_room _)
  refine (((Digits.const (k:=0) 0).sub t _ g).mono ?_).congr (fun _ => zero_sub _)
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma max_run : Emit s S.rowCode (tiny Unit) 4 S.maxCol.row :=
  S.from_mark (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).snd.snd.signed_val
    (fun _ => value_room _)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma old_run : Emit s S.rowCode B.fmt.coord 4 S.old.row := by
  have u := (Easy.id (w:=fan s) (k:=fee s 0) B.lineCode).snd
  have z : Emit s B.lineCode B.fmt.coord 0 (fun r => postAt r.2.1 r.2.2.val) :=
    .one u.fst u.snd.signed_val (fun r => value_room _)
  exact (Emit.zero.choice z).choice Emit.zero

set_option maxHeartbeats 4000000 in
lemma previous_run : Emit s S.rowCode (oldCode B) 8 S.previous.row :=
  S.length_run.combine (S.count_run.combine (S.min_run.combine (S.max_run.combine S.old_run)))

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma at_zero {C : Type} (c : Codec C) [Finite C] (n : Nat.card C ≤ room s 0)
    {f : C → ℤ} (h : ∀ i, (f i).natAbs ≤ amplitude s) :
    Emit s (inputCodec s) c 0 (fun r i => if r.1 = s.zeroID then -f i else 0) := by
  refine .each n ?_ ?_
  · intro i
    have t := (Easy.id (w:=fan s) (k:=0) (inputCodec s)).fst.eq_const s.zeroID
    refine (Digits.ite t (Digits.const (k:=0) (-f i)) (Digits.const (k:=0) 0)).mono ?_
    rw [s.pid_len]
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  intro i r
  split
  · rw [Int.natAbs_neg]; exact h i
  exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
lemma outside_cap (f : S.Row → ℤ) {k : ℤ} (a : k.natAbs ≤ amplitude s) :
    Emit s (inputCodec s) (tiny Unit) 0 (cap s f k).ext :=
  at_zero _ (by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _) (f:=fun _ => k) (fun _ => a)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma old_ext : Emit s (inputCodec s) B.fmt.coord 0 S.old.ext := by
  let d := B.fmt.inputs
  have a : smallArity s ≤ fan s := s.B_mono (by decide)
  have k : bitBudget s ≤ fee s 0 := s.B_mono (by decide)
  exact Emit.array (d.count.trans (s.B_mono (by decide))) d.dst d.amt
    (fun i => ((d.slot i).widen a).mono k) (fun i => ((d.bits i).widen a).mono k)
    (fun i r => (d.small i r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))))
    d.spec

set_option maxHeartbeats 4000000 in
lemma budget_cap (s : Scale) [s.Ample] {n} (h : n ≤ s.N * s.B (peak+30000)) :
    (n:ℤ).natAbs ≤ amplitude s := by
  rw [Int.natAbs_natCast]
  exact h.trans ((Nat.mul_le_mul_left s.N (Scale.local_bound (by decide))).trans
    ((sq _).symm.le.trans (D_room s)))

set_option maxHeartbeats 4000000 in
lemma previous_ext : Emit s (inputCodec s) (oldCode B) 4 S.previous.ext := by
  have l : (allowance s:ℤ).natAbs ≤ amplitude s :=
    budget_cap s (Nat.mul_le_mul_left _ (s.B_mono (by unfold peak; omega)))
  have r : (s.D:ℤ).natAbs ≤ amplitude s := by rw [Int.natAbs_natCast]; exact D_room s
  have z : (0:ℤ).natAbs ≤ amplitude s := Nat.zero_le _
  exact (S.outside_cap _ l).combine ((S.outside_cap _ (budget_cap s B.small.cap)).combine
    ((S.outside_cap _ r).combine ((S.outside_cap _ z).combine S.old_ext)))

end SumProductProof.Second.Stage

end
end
