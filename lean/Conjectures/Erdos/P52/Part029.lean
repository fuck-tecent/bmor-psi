import Mathlib
import Conjectures.Erdos.P52.Part015
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part028

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma tile_digits (i : S.u.D) :
    Digits (fan s) S.tileCode.src (fee s 0) (fun r => S.charge r i) := by
  have a := (Easy.id (w:=fan s) (k:=0) S.tileCode).snd
  intro j
  have v := a.tableBit S.cell_short
    (fun r => ((S.u.kit r.1).charge r.2 i).testBit j)
  rw [Nat.mul_zero,Nat.zero_add] at v
  exact v.mono (s.B_pos _)

set_option maxHeartbeats 4000000 in
lemma tariff_digits : Digits (fan s) S.tileCode.src (fee s 0) S.tariff := by
  have a := (Easy.id (w:=fan s) (k:=0) S.tileCode).snd
  intro j
  have v := a.tableBit S.cell_short (fun r => ((S.u.kit r.1).wt r.2).testBit j)
  rw [Nat.mul_zero,Nat.zero_add] at v
  exact v.mono (s.B_pos _)

set_option maxHeartbeats 4000000 in
lemma price_digits (i : S.u.D) :
    Digits (fan s) B.markCode.src (fee s 0) (fun r => S.prices r i) := by
  have a := (Easy.id (w:=fan s) (k:=0) B.markCode).snd.snd.signed_val
  exact ((Digits.const (k:=0) (S.u.costGate.slope i)).mul a (s.B 500000)
    (fun r => S.price_room r i)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma payable : Nat.card S.u.D ≤ room s 0 := S.u.dim.trans (s.B_mono (by decide))

set_option maxHeartbeats 4000000 in
lemma bill_run : Emit s S.rowCode (tiny S.u.D) 4 S.bill.row := by
  have h : Emit s B.markCode (tiny S.u.D) 0 S.prices :=
    .each S.payable S.price_digits (fun i r => S.price_room r i)
  have t : Emit s S.tileCode (tiny S.u.D) 0 S.charge :=
    .each S.payable S.tile_digits (fun i r => S.tile_room r i)
  exact (h.choice Emit.zero).choice t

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
lemma bill_ext : Emit s (inputCodec s) (tiny S.u.D) 0 S.bill.ext := by
  refine at_zero _ S.payable (f:=S.u.costGate.limit) ?_
  intro i
  have h := S.u.limit i
  rw [← Int.natCast_natAbs] at h
  exact (Int.ofNat_le.mp h).trans (D_room s)

set_option maxHeartbeats 4000000 in
lemma all_run : Emit s S.rowCode S.coordCode 11 S.output.charge :=
  S.inside_run.combine (S.previous_run.combine S.bill_run)

set_option maxHeartbeats 4000000 in
lemma all_ext : Emit s (inputCodec s) S.coordCode 6
    (fun p => S.output.extCharge p.1 p.2) :=
  S.inside_ext.combine (S.previous_ext.combine S.bill_ext)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma threshold_bit {X : Type} {w k : ℕ} {D : Signals X} {f : X → S.Coord}
    (h : S.coordCode.Easy w D k f) :
    Bit w D k (fun r => S.output.threshold (f r)) := by
  refine (h.getLeft? (.inr (.inl (.inl ())))).congr ?_
  intro r
  change S.coordCode.val (f r) (.inl (.inr (.inl (.inl ())))) = S.output.threshold (f r)
  rcases f r with (a|(a|(a|(a|a))))|((a|(a|(a|(a|a))))|a)
  all_goals first | rfl | exact (B.fmt.zero _).symm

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
lemma page_fast (B : Book s) : B.pageCode.Fast (smallArity s) (s.B 700000) := by
  refine (((B.key.prod (fast_fin _)).prod ((fast_fin _).prod (fast_signed _))).sum
    ((B.key.prod (fast_tiny _)).prod B.fast_block)).mono ?_
  have a := count_len s
  have b := small_log s
  have c := pos_bits s
  rw [len_tiny] at c
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma row_fast : S.rowCode.Fast (fan s) (fields s) := by
  refine (((page_fast B).sum (B.key.prod (fast_tiny _))).widen
    (s.B_mono (by decide : 400 ≤ 2500))).mono ?_
  have a := S.cell_bits
  rw [len_tiny] at a
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma coord_len : S.coordCode.len ≤ fields s := by
  have a := B.fmt.key_len
  have b := B.fmt.coord_len
  unfold shortWidth at a b
  have c := S.dye_bits
  have d := pin_bits B
  have e := pos_bits s
  have f := small_log s
  have g : (tiny S.u.D).len ≤ s.B 2 := by
    rw [len_tiny]
    exact Scale.local_log S.u.dim (by decide)
  have h : (tiny Unit).len = 0 := by simp
  simp only [coordCode,insideCode,oldCode,placeCode,stampCode,sockCode,msgCode,colorCode,
    Codec.len_sum,len_prod,len_bool,len_fin,h]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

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
lemma choose_digits {f : X → ℤ} {g : Y → ℤ} {a b : ℕ}
    (h : Digits (fan s) x.src a f) (k : Digits (fan s) y.src b g) :
    Digits (fan s) (x.sum y).src (0+(a+1)+(b+1)+1) (Sum.elim f g) := by
  have p := Easy.id (w:=fan s) (k:=0) (x.sum y)
  refine (Digits.ite p.isLeft.test (optional_digits h p.getLeft? 0)
    (optional_digits k p.getRight? 0)).congr ?_
  intro r
  cases r <;> rfl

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
lemma wt_digits : Digits (fan s) S.rowCode.src (s.B 1300000) S.weight := by
  refine (choose_digits (x:=B.pageCode)
    (choose_digits (x:=B.markCode) (y:=B.lineCode)
      (Digits.const (k:=0) 1) (Digits.const (k:=0) 1)) S.tariff_digits).mono ?_
  unfold fee
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma exp_digits : Digits (fan s) S.rowCode.src (s.B 1300000) S.exponent := by
  have u := (Easy.id (w:=fan s) (k:=0) B.markCode).snd.snd.signed_val
  refine (choose_digits (x:=B.pageCode)
    (choose_digits (x:=B.markCode) (y:=B.lineCode) u (Digits.const (k:=0) 0))
    (S.tile_digits S.u.costGate.τ)).mono ?_
  unfold fee
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma exp_small (r : S.Row) : (S.exponent r).natAbs ≤ 2^(fields s) := by
  refine le_trans (b:=amplitude s) ?_ (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  rcases r with (h|l)|t
  · exact value_room h.2.2
  · exact Nat.zero_le _
  exact S.tile_room t _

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
lemma padded {X : Type} {x : Codec X} {q : X → S.Coord → ℤ}
    (a : Emit s x S.coordCode 11 q) :
    ∃ p : S.output.Postings q, Makes (fan s) x.src (s.B 6000000) (p.outputs S.coordCode) := by
  obtain ⟨p,h⟩ := Emit.pad (A:=S.output) a
  refine ⟨p,?_⟩
  have u (j) := (((h j).1.make.union (S.threshold_bit (h j).1)).union
    ((h j).2.low (fields s+2)))
  refine (Makes.iUnion u).mono ?_
  rw [Nat.card_fin]
  have e := S.coord_len
  unfold fields at *
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
theorem bounded : S.output.Bounded := by
  obtain ⟨r,hr⟩ := S.padded S.all_run
  obtain ⟨p,hp⟩ := S.padded (S.all_ext.mono (show 6 ≤ 11 by decide))
  refine ⟨⟨S.rowCode,S.coordCode,S.row_fast.len_le,S.coord_len,
    S.row_fast.mono (s.B_mono (by decide)),S.exp_small,r,p,?_,
    hp.mono (s.B_mono (by decide))⟩⟩
  refine ((hr.union (S.wt_digits.low 2)).union (S.exp_digits.low (fields s+2))).mono ?_
  unfold fields
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open First Second Filter

set_option maxHeartbeats 4000000 in
theorem first_formatted (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ F : Host s, F.Fast →
      ∃ B : Book s, ∀ x, Near (1/4) (F.val x) (B.A.val x) := by
  obtain ⟨_,works⟩ := sharp_compression (patch_of_crossing cross) p₁ z₁ 100
  filter_upwards [Scale.ample_often,works] with s ample run
  intro F hs
  obtain ⟨A,tiny,agree⟩ := panel_of_host hs
  obtain ⟨u,_⟩ := run (fun _ : Unit => A) (fun _ => port_pos s) (fun _ => tiny)
  exact ⟨fromLibrary (library u) (narrow u),approx u ((library u).tag (narrow u)) agree⟩

set_option maxHeartbeats 4000000 in
theorem second_compression (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ B : Book s, ∃ A : Soup s, A.SmallB ∧ A.Bounded ∧
      ∀ x, Near (1/4) (B.A.val x) (A.val x) := by
  filter_upwards [Scale.ample_often,stages cross] with s ample library
  intro B
  obtain ⟨S⟩ := library B
  exact ⟨S.output,S.small,S.bounded,S.near⟩

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

abbrev Pins (I : Type) (k q : ℕ) := Fin q → Link I k
abbrev Script (I : Type) (k q : ℕ) := (Fin (k+1) → Pins I k q) × Read (k+1)
abbrev Request (I : Type) (k q : ℕ) := Fin (k+1) × Pins I k q × Read q × Bool

def request (x : I → Bool) (s : Script I k q) (i : Fin (k+1)) : Request I k q :=
  (i,s.1 i,(fun j => fetch x (fun u : Fin k => s.2 u.succ) (s.1 i j)),s.2 i)

def controls (b : Book I k q) (o : Link I k) : Fin (k+1) → Pins I k q :=
  Fin.cons (fun _ => o) b.pred

def gold (b : Book I k q) (o : Link I k) (y : Read k) : Script I k q :=
  (controls b o,Fin.cons false y)

def table (b : Book I k q) (o : Link I k) (hq : 0 < q) (a : Request I k q) : Prop :=
  a.2.1 = controls b o a.1 ∧
    Fin.cases (motive:=fun _ => Prop) (a.2.2.1 ⟨0,hq⟩ = true ∧ a.2.2.2 = false)
      (fun i => b.fn i a.2.2.1 = a.2.2.2) a.1

set_option maxHeartbeats 4000000 in
lemma table_iff (b : Book I k q) (o : Link I k) (hq : 0 < q)
    (x : I → Bool) (s : Script I k q) :
    (∀ i, table b o hq (request x s i)) ↔ ∃ y, b.Check x y ∧ fetch x y o = true ∧ gold b o y = s := by
  constructor
  · intro h
    let y : Read k := fun i => s.2 i.succ
    have ctrl : s.1 = controls b o := funext fun i => (h i).1
    have top := (h 0).2
    simp only [request,ctrl,controls,Fin.cons_zero,Fin.cases_zero] at top
    refine ⟨y,fun i => ?_,top.1,Prod.ext ctrl.symm ?_⟩
    · have t := (h i.succ).2
      simp only [request,ctrl,controls,Fin.cons_succ,Fin.cases_succ] at t
      exact t
    · change Fin.cons false y = s.2
      rw [← top.2]
      exact Fin.cons_self_tail _
  · rintro ⟨y,a,e,rfl⟩ i
    cases i using Fin.cases with
    | zero => simp [table,request,gold,controls,e]
    | succ i => simp [table,request,gold,controls,a i]

set_option maxHeartbeats 4000000 in
lemma trace {c : Codec σ} {R : σ → Prop} (wq : max 4 w ≤ q) (h : Test w c.src k R) :
    ∃ (ok : Request c.idx k q → Prop) (code : σ → Script c.idx k q),
      ∀ x s, (∀ i, ok (request (c.val x) s i)) ↔ R x ∧ code x = s := by
  have read : ∀ u ∈ c.src, ∃ i, ∀ t, c.val t i = u t := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,fun _ => rfl⟩
  obtain ⟨b,v,a,g⟩ := compile wq h read
  obtain ⟨o,e⟩ := g _ (Set.mem_singleton _)
  refine ⟨table b o (by omega),fun x => gold b o (v x),fun x s => ?_⟩
  rw [table_iff]
  simp [a,e]

end SumProductProof.CircuitBook

end
end

section
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

open Codec
variable [Finite I]

abbrev linkCode (I : Type) [Finite I] (k : ℕ) : Codec (Link I k) := tiny _
abbrev pinCode (I : Type) [Finite I] (k q : ℕ) : Codec (Pins I k q) := pi fun _ => linkCode I k
abbrev scriptCode (I : Type) [Finite I] (k q : ℕ) : Codec (Script I k q) :=
  (pi fun _ => pinCode I k q).prod (word _)
abbrev reqCode (I : Type) [Finite I] (k q : ℕ) : Codec (Request I k q) :=
  (fin _).prod ((pinCode I k q).prod ((word _).prod bool))

set_option maxHeartbeats 4000000 in
lemma link_card : Nat.card (Link I k) = Nat.card I + (k+2) := by
  simp [Link,Nat.card_sum]

set_option maxHeartbeats 4000000 in
lemma link_len : (linkCode I k).len = Nat.clog 2 (Nat.card I + (k+2)) := by
  rw [linkCode,len_tiny,link_card]

set_option maxHeartbeats 4000000 in
lemma req_len : (reqCode I k q).len =
    Nat.clog 2 (k+1) + (q*(linkCode I k).len + (q+1)) := by
  simp [reqCode,pinCode,len_pi,len_prod]

variable {c : Codec σ} {n : ℕ}
def address (h : (reqCode c.idx k q).len ≤ n) (x : σ) (s : Script c.idx k q)
    (i : Fin (k+1)) : Fin n → Bool :=
  (reqCode c.idx k q).patch (intoFin _ h) (request (c.val x) s i)

set_option maxHeartbeats 4000000 in
lemma permissions (h : (reqCode c.idx k q).len ≤ n) {R : σ → Prop} (wq : max 4 w ≤ q)
    (test : Test w c.src k R) :
    ∃ (memory : (Fin n → Bool) → Bool) (plan : σ → Script c.idx k q),
      ∀ x s, (∀ i, memory (address h x s i) = true) ↔ R x ∧ plan x = s := by
  obtain ⟨ok,v,u⟩ := trace wq test
  let enc := (reqCode c.idx k q).patch (intoFin _ h)
  have hi : Function.Injective enc := patch_injective _
  let mem := Function.extend enc (fun a => decide (ok a)) (fun _ => false)
  have r (a) : mem (enc a) = decide (ok a) := hi.extend_apply ..
  refine ⟨mem,v,fun x s => ?_⟩
  change (∀ i, mem (enc (request (c.val x) s i)) = true) ↔ _
  simp only [r,decide_eq_true_eq,u]

variable {T : Signals τ} {l : ℕ} {x : τ → σ} {v : τ → Script c.idx k q}
set_option maxHeartbeats 4000000 in
lemma easy_address (h : (reqCode c.idx k q).len ≤ n)
    (x0 : c.Easy w T l x) (v0 : (scriptCode c.idx k q).Easy w T l v) (i : Fin (k+1)) :
    (word _).Easy w T (Nat.card (Link c.idx k)*((linkCode c.idx k).len*(l+2)+l+2)+l)
      (fun t => address h (x t) (v t) i) := by
  let b (j : Link c.idx k) (t : τ) := fetch (c.val (x t)) (fun u : Fin k => (v t).2 u.succ) j
  have gate (j) : Bit w T l (b j) := by
    rcases j with j|(j|j)
    · exact x0 j
    · exact v0.snd j.succ
    · exact .const j
  have m : l ≤ Nat.card (Link c.idx k)*((linkCode c.idx k).len*(l+2)+l+2)+l :=
    Nat.le_add_left ..
  apply Easy.patch
  apply easy_prod_iff.mpr
  refine ⟨.const i, easy_prod_iff.mpr ⟨(v0.fst.apply i).mono m,
    easy_prod_iff.mpr ⟨?_, easy_bool_iff.mpr ((v0.snd i).mono m)⟩⟩⟩
  intro j
  change Fin q at j
  exact (Bit.lookup ((v0.fst.apply i).apply j) gate).mono (Nat.le_add_right ..)

end SumProductProof.CircuitBook

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec CircuitBook
variable (s : Scale)
abbrev testBudget := s.B 10500000
abbrev arityGate := Soup.fan s
abbrev requests := testBudget s + 1
abbrev arity := Soup.fields s

variable {s} [s.Ample] {I : Type} [Finite I]

set_option maxHeartbeats 4000000 in
lemma link_bound (h : Nat.card I ≤ s.B 3000000) :
    Nat.card (Link I (testBudget s)) ≤ s.B 10600000 := by
  rw [link_card]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma link_width (h : Nat.card I ≤ s.B 3000000) :
    (linkCode I (testBudget s)).len ≤ s.B 2 :=
  (len_tiny _).le.trans (Scale.local_log (link_bound h) (by decide))

set_option maxHeartbeats 4000000 in
lemma control_size (h : Nat.card I ≤ s.B 3000000) (w : ℕ) :
    (scriptCode I (testBudget s) (arityGate s)).Fast w (s.B 11000000) := by
  have d := Scale.local_log (link_bound h) (by decide)
  have bound : (linkCode I (testBudget s)).Fast w (s.B 8) :=
    (fast_tiny _).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  refine ((fast_pi_fin (fun _ => fast_pi_fin (fun _ => bound))).prod (fast_word_fin _)).mono ?_
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma width_bound (h : Nat.card I ≤ s.B 3000000) :
    (reqCode I (testBudget s) (arityGate s)).len ≤ s.L := by
  have y := link_width h
  have p : testBudget s + 1 ≤ s.B 10500001 := by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  have z := Scale.local_log p (by decide)
  rw [req_len]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma four_gate (s : Scale) [s.Ample] : 4 ≤ arityGate s :=
  Scale.Bpay (s.base_size (by decide)) (by decide : 1 ≤ 2500)

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable (s : Scale)

abbrev span := Soup.fields s
abbrev Weight := Signed 0
abbrev Label := Fin (span s) → Bool
abbrev Box := Bool × Label s
abbrev Amt := Signed (span s)
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev labelCodec : Codec (Label s) := word _
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)
abbrev amtCodec : Codec (Amt s) := signed _
abbrev notesCodec : Codec (Notes s) := pi fun _ => (boxCodec s).prod (amtCodec s)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

structure Payload where
  empty : Bool
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s

def payloadEquiv : Payload s ≃ Bool × Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.empty,a.label,a.wt,a.special,a.notes)
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  (Codec.bool.prod ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ : Fin 3 => amtCodec s).prod (notesCodec s))))).equiv (payloadEquiv s)

abbrev Data := Option s.Header × Payload s
abbrev dataCodec : Codec (Data s) := s.headerCodec.option.prod (payloadCodec s)
abbrev Script := CircuitBook.Script (dataCodec s).idx (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := CircuitBook.scriptCode _ _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun a := (a.body,a.script)
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance : Finite (Packet s) := (packetCodec s).finite_dom

set_option maxHeartbeats 4000000 in
lemma wt_abs (a : Weight) : |a.val| ≤ 1 := by
  have h := a.property
  rw [abs_le]
  omega

variable {s} {σ : Type} {w k : ℕ} {S : Signals σ}

set_option maxHeartbeats 4000000 in
lemma easy_payload_iff {a : σ → Payload s} :
    (payloadCodec s).Easy w S k a ↔
    Bit w S k (fun t => (a t).empty) ∧
    (labelCodec s).Easy w S k (fun t => (a t).label) ∧
    (signed 0).Easy w S k (fun t => (a t).wt) ∧
    (∀ j, (amtCodec s).Easy w S k (fun t => (a t).special j)) ∧
    (notesCodec s).Easy w S k (fun t => (a t).notes) := by
  rw [payloadCodec,easy_equiv_iff,easy_prod_iff,easy_bool_iff,easy_prod_iff,easy_prod_iff,
    easy_prod_iff,easy_pi_iff]
  rfl

set_option maxHeartbeats 4000000 in
lemma easy_packet_iff {a : σ → Packet s} :
    (packetCodec s).Easy w S k a ↔ (payloadCodec s).Easy w S k (fun t => (a t).body) ∧
      (scriptCodec s).Easy w S k (fun t => (a t).script) := easy_prod_iff

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec

variable (s : Scale) [s.Ample] (w : ℕ)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma fast_label : (labelCodec s).Fast w (span s) := fast_word_fin _
set_option maxHeartbeats 4000000 in
lemma fast_box : (boxCodec s).Fast w (s.B 1000010) :=
  (fast_bool.prod (fast_label s w)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
set_option maxHeartbeats 4000000 in
lemma fast_amt : (amtCodec s).Fast w (s.B 1000010) :=
  (fast_signed _).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
set_option maxHeartbeats 4000000 in
lemma fast_addr : (addrCodec s).Fast w (s.B 1000030) := by
  refine ((fast_box s w).sum ((fast_fin 3).sum s.fast_pidCodec)).mono ?_
  rw [show Nat.clog 2 3 = 2 by decide]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
set_option maxHeartbeats 4000000 in
lemma fast_notes : (notesCodec s).Fast w (s.B 2000030) :=
  (fast_pi_fin (fun _ => (fast_box s w).prod (fast_amt s w))).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
set_option maxHeartbeats 4000000 in
lemma fast_payload : (payloadCodec s).Fast w (s.B 2000100) := by
  have a := fast_pi_fin (n:=3) (fun _ => fast_amt s w)
  refine ((fast_bool.prod ((fast_label s w).prod ((fast_signed 0).prod
    (a.prod (fast_notes s w))))).equiv (payloadEquiv s)).mono ?_
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
set_option maxHeartbeats 4000000 in
lemma fast_data : (dataCodec s).Fast w (s.B 3000000) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma data_card : Nat.card (dataCodec s).idx ≤ s.B 3000000 := (fast_data s 0).len_le
set_option maxHeartbeats 4000000 in
lemma width_le : (CircuitBook.reqCode (dataCodec s).idx (testBudget s) (arityGate s)).len ≤ s.L :=
  width_bound (data_card s)
set_option maxHeartbeats 4000000 in
lemma fast_script : (scriptCodec s).Fast w (s.B 11000000) := control_size (data_card s) w
set_option maxHeartbeats 4000000 in
lemma fast_packet : (packetCodec s).Fast w (s.B 11100000) :=
  (((fast_payload s w).prod (fast_script s w)).equiv _).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

variable {s}
def request (h : Option s.Header) (p : Packet s) (j : Fin (requests s)) : s.pid :=
  CircuitBook.address (c:=dataCodec s) (width_le s) (h,p.body) p.script j

def Allowed (x : s.Input) (h : Option s.Header) (p : Packet s) :=
  ∀ j, x (request h p j) = true

set_option maxHeartbeats 4000000 in
lemma easy_request {σ : Type} {D : Signals σ} {h : σ → Option s.Header} {p : σ → Packet s}
    (a : s.headerCodec.option.Easy w D 0 h) (b : (packetCodec s).Easy w D 0 p)
    (j : Fin (requests s)) :
    s.pidCodec.Easy w D (s.B 12000000) (fun t => request (h t) (p t) j) := by
  obtain ⟨u,v⟩ := easy_packet_iff.mp b
  refine (CircuitBook.easy_address (c:=dataCodec s) (width_le s) (a.prod u) v j).mono ?_
  have i := link_bound (data_card s)
  have d := link_width (data_card s)
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

variable (s : Scale)

abbrev Pos (d : ℕ) := Fin (2^d)
abbrev Block (d : ℕ) (A : Type) := Pos d → A
abbrev slotExp : ℕ := peak - 10000 * 10000
abbrev cargoExp : ℕ := slotExp + 12000000
def qh := slotExp*s.T
def ch := cargoExp*s.T
set_option maxHeartbeats 4000000 in
lemma pow_qh : 2^qh s = s.B slotExp := (s.B_eq _).symm
set_option maxHeartbeats 4000000 in
lemma pow_ch : 2^ch s = s.B cargoExp := (s.B_eq _).symm
set_option maxHeartbeats 4000000 in
lemma cargo_factor : 2^ch s = 2^qh s * s.B 12000000 := by
  rw [pow_qh,pow_ch,cargoExp,s.B_add]

abbrev Seat := Option (Pos (qh s))
set_option maxHeartbeats 4000000 in
lemma seat_card : Fintype.card (Seat s) = s.B slotExp + 1 := by simp [Seat,Pos,pow_qh]
set_option maxHeartbeats 4000000 in
lemma seat_natcard : Nat.card (Seat s) = s.B slotExp + 1 := by rw [Nat.card_eq_fintype_card,seat_card]

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma seat_bound : Nat.card (Seat s) ≤ s.B (slotExp+1) := by
  rw [seat_natcard]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
set_option maxHeartbeats 4000000 in
lemma qh_bound : qh s ≤ s.B 2 := s.local_small (by decide)
set_option maxHeartbeats 4000000 in
lemma ch_bound : ch s ≤ s.B 2 := s.local_small (by decide)
set_option maxHeartbeats 4000000 in
lemma input_bounds : s.N * s.B slotExp ≤ 2 ^ (arity s) ∧ s.D ≤ 2 ^ (arity s) := by
  have b : s.D ≤ 2 ^ (arity s) := by
    rw [Scale.D,Scale.N,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  exact ⟨(Nat.mul_le_mul_left s.N (Scale.local_bound (s:=s) (a:=slotExp) (by decide))).trans
    (by rw [← pow_two]; exact b),b⟩
set_option maxHeartbeats 4000000 in
lemma requests_bound : Nat.card (Seat s) * (requests s + (arity s + 3)) + 1 ≤ 2^ch s := by
  rw [pow_ch]
  have p := seat_bound s
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
set_option maxHeartbeats 4000000 in
lemma reads_bound : s.N * (Nat.card (Seat s) * requests s) ≤ 2^(arity s) := by
  have h : Nat.card (Seat s) * requests s ≤ s.B cargoExp := by
    have p := seat_bound s
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  refine (Nat.mul_le_mul_left _ (h.trans (Scale.local_bound (by decide)))).trans ?_
  rw [← pow_two]
  exact (input_bounds s).2

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable (s : Scale)

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun a := (a.addr,a.amt)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec : Codec (Letter s) :=
  ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)
instance : Finite (Letter s) := (letterCodec s).finite_dom

abbrev Mail := Block (ch s) (Letter s)
variable {s}

def threshold : Addr s → Bool
  | .inl b => b.1
  | .inr _ => false

def limit (a : Addr s) : ℤ := (threshold a).toNat
set_option maxHeartbeats 4000000 in
lemma limit_nonneg (a : Addr s) : 0 ≤ limit a := Int.natCast_nonneg _
set_option maxHeartbeats 4000000 in
lemma limit_small (a : Addr s) : (limit a).natAbs ≤ 1 := by
  unfold limit
  cases threshold a <;> decide

def charge (a : Letter s) := postAt a.addr a.amt.val
@[simp] lemma charge_self (a : Letter s) : charge a a.addr = a.amt.val :=
  ite_eq_left rfl
set_option maxHeartbeats 4000000 in
lemma charge_zero (a : Letter s) {d : Addr s} (h : d ≠ a.addr) : charge a d = 0 :=
  ite_eq_right h

def Fits (v : s.pid → Mail s) := ∀ d, ∑ p, ∑ j, charge (v p j) d ≤ limit d

namespace Letter
def rank (a : Letter s) :=
  toLex ((addrCodec s).encNat a.addr,(amtCodec s).encNat a.amt)

instance : LinearOrder (Letter s) := LinearOrder.lift' rank (by
  intro a b e
  obtain ⟨p,q⟩ := Prod.mk.inj (toLex.injective e)
  exact (letterEquiv s).injective (Prod.ext ((addrCodec s).encNat.injective p)
    ((amtCodec s).encNat.injective q)))

set_option maxHeartbeats 4000000 in
lemma mono {a b : Letter s} (h : a ≤ b) :
    (addrCodec s).encNat a.addr ≤ (addrCodec s).encNat b.addr :=
  Prod.Lex.monotone_fst a.rank b.rank h

set_option maxHeartbeats 4000000 in
lemma addr_middle {a b c : Letter s} (u : a ≤ b) (v : b ≤ c) (e : a.addr = c.addr) :
    a.addr = b.addr :=
  (addrCodec s).encNat.injective (le_antisymm (mono u) (by rw [e]; exact mono v))
end Letter

set_option maxHeartbeats 4000000 in
lemma easy_letter_iff {σ : Type} {w k : ℕ} {D : Signals σ} {x : σ → Letter s} :
    (letterCodec s).Easy w D k x ↔ (addrCodec s).Easy w D k (fun t => (x t).addr) ∧
      (amtCodec s).Easy w D k (fun t => (x t).amt) := easy_prod_iff

set_option maxHeartbeats 4000000 in
lemma fast_letter (s : Scale) [s.Ample] (w : ℕ) :
    (letterCodec s).Fast w (s.B 1000100) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma test_letter_le [s.Ample] {σ : Type} {w : ℕ} {D : Signals σ} {x y : σ → Letter s}
    (a : (letterCodec s).Easy w D 1 x) (b : (letterCodec s).Easy w D 1 y) :
    Test w D (s.B 1100000) (fun t => x t ≤ y t) := by
  obtain ⟨p,r⟩ := easy_letter_iff.mp a
  obtain ⟨q,t⟩ := easy_letter_iff.mp b
  have u := (fast_addr s w).len_le
  have v := (fast_amt s w).len_le
  refine (((p.order_lt q).or ((p.eq q).and (r.order_le t))).congr ?_).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  intro j
  change _ ↔ (x j).rank ≤ (y j).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank,ofLex_toLex,EmbeddingLike.apply_eq_iff_eq]
  rfl

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} {b h : ℕ} {α : Type}

abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) := pi fun _ => c

set_option maxHeartbeats 4000000 in
lemma high_bit (i : Pos b) {t : ℕ} (u : b ≤ t) : i.val.testBit t = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le (Nat.pow_le_pow_right (by decide) u))

set_option maxHeartbeats 4000000 in
lemma pos_ext {i j : Pos b} (a : ∀ t, t < b → i.val.testBit t = j.val.testBit t) : i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases v : t < b
  · exact a _ v
  rw [high_bit i (not_lt.mp v),high_bit j (not_lt.mp v)]

def site (s : Scale) : s.pid ≃ Pos s.L where
  toFun p := ⟨Nat.ofBits p,Nat.ofBits_lt_two_pow _⟩
  invFun i j := i.val.testBit j.val
  left_inv p := funext (testBit_ofBits_fin p)
  right_inv i := Fin.ext (by
    change Nat.ofBits (fun j : Fin s.L => i.val.testBit j) = _
    rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt i.isLt])

set_option maxHeartbeats 4000000 in
lemma site_bit (p : s.pid) (j : ℕ) (u : j < s.L) :
    (site s p).val.testBit j = p ⟨j,u⟩ := testBit_ofBits_fin p ⟨j,u⟩

def slot (s : Scale) (h : ℕ) : s.pid × Pos h ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

set_option maxHeartbeats 4000000 in
lemma slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p,i)).val = 2^h*(site s p).val + i.val := by rw [add_comm _ i.val]; rfl

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

@[simp] lemma flatten_slot (v : s.pid → Block h α) (p : s.pid) (j : Pos h) :
    flatten s h v (slot s h (p,j)) = v p j :=
  congrFun (congrFun ((flatten s h).symm_apply_apply v) p) j

set_option maxHeartbeats 4000000 in
lemma prod_flatten {M : Type*} [CommMonoid M] (v : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h v i) = ∏ p, ∏ j, f (v p j) := by
  rw [← (slot s h).prod_comp,Fintype.prod_prod_type]
  simp only [flatten_slot]

set_option maxHeartbeats 4000000 in
lemma sum_flatten {M : Type*} [AddCommMonoid M] (v : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h v i) = ∑ p, ∑ j, f (v p j) := by
  rw [← (slot s h).sum_comp,Fintype.sum_prod_type]
  simp only [flatten_slot]

set_option maxHeartbeats 4000000 in
lemma bit_slot {σ : Type} {w k : ℕ} {S : Signals σ}
    {p : σ → s.pid} (a : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun t => (slot s h (p t,i)).val.testBit j) := by
  simp only [slot_val,Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases v : j < h
  · simp only [ite_eq_left v]
    exact .const _
  simp only [ite_eq_right v]
  by_cases u : j-h < s.L
  · simp only [site_bit _ _ u]
    exact a _
  simp only [high_bit _ (not_lt.mp u)]
  exact .const _

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

set_option maxHeartbeats 4000000 in
lemma twice (b : ℕ) : 2^(b+1) = 2 * 2^b := by rw [pow_succ,mul_comm]

def left (i : Pos b) : Pos (b+1) := ⟨i.val,by rw [twice]; omega⟩
def right (i : Pos b) : Pos (b+1) := ⟨i.val+2^b,by rw [twice]; omega⟩

def join (x y : Block b α) : Block (b+1) α := fun j =>
  if h : j.val < 2^b then x ⟨j,h⟩ else y ⟨j.val-2^b,by have := j.isLt; have := twice b; omega⟩

@[simp] lemma join_left (x y : Block b α) (i : Pos b) : join x y (left i) = x i := by
  simp [join,left,i.isLt]
@[simp] lemma join_right (x y : Block b α) (i : Pos b) : join x y (right i) = y i := by
  simp [join,right]
@[simp] lemma join_first (x y : Block b α) : join x y ∘ left = x := funext (join_left x y)
@[simp] lemma join_second (x y : Block b α) : join x y ∘ right = y := funext (join_right x y)

set_option maxHeartbeats 4000000 in
lemma position (j : Pos (b+1)) : (∃ i, left i = j) ∨ (∃ i, right i = j) := by
  have := j.isLt
  have := twice b
  by_cases e : j.val < 2^b
  · exact .inl ⟨⟨j,e⟩,rfl⟩
  · exact .inr ⟨⟨j.val-2^b,by omega⟩,Fin.ext (Nat.sub_add_cancel (le_of_not_gt e))⟩

set_option maxHeartbeats 4000000 in
lemma halves {x y : Block (b+1) α} (l : x ∘ left = y ∘ left) (r : x ∘ right = y ∘ right) :
    x = y := by
  funext j
  rcases position j with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact congrFun l i
  · exact congrFun r i

@[simp] lemma recover (x : Block (b+1) α) : join (x ∘ left) (x ∘ right) = x :=
  halves (join_first ..) (join_second ..)

set_option maxHeartbeats 4000000 in
lemma map_join (f : α → β) (x y : Block b α) : f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  rcases position i with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp

def splitEquiv (b : ℕ) : Pos b ⊕ Pos b ≃ Pos (b+1) :=
  Equiv.ofBijective (Sum.elim left right) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by simp [Pos,twice,two_mul]⟩
    intro j
    rcases position j with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩)

set_option maxHeartbeats 4000000 in
lemma sum_halves [AddCommMonoid β] (f : α → β) (x : Block (b+1) α) :
    ∑ i, f (x i) = ∑ i, f (x (left i)) + ∑ i, f (x (right i)) := by
  rw [← (splitEquiv b).sum_comp (fun i => f (x i)),Fintype.sum_sum_type]
  rfl

set_option maxHeartbeats 4000000 in
lemma sum_join [AddCommMonoid β] (f : α → β) (x y : Block b α) :
    ∑ i, f (join x y i) = ∑ i, f (x i) + ∑ i, f (y i) := by
  rw [sum_halves]
  simp only [join_left,join_right]

end SumProductProof.Bitonic

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

def flip (j : Fin b) (i : Pos b) : Pos b :=
  ⟨Nat.ofBits (fun t : Fin b => i.val.testBit t.val ^^ decide (j.val = t.val)),
    Nat.ofBits_lt_two_pow _⟩

set_option maxHeartbeats 4000000 in
lemma flip_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (flip j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  by_cases h : t < b
  · exact testBit_ofBits_fin (fun a : Fin b => i.val.testBit a.val ^^ decide (j.val = a.val)) ⟨t,h⟩
  simp only [high_bit _ (not_lt.mp h),decide_eq_false (by omega : j.val ≠ t),Bool.xor_false]

@[simp] lemma flip_twice (j : Fin b) (i : Pos b) : flip j (flip j i) = i := by
  apply pos_ext
  intro t _
  rw [flip_bit,flip_bit]
  cases i.val.testBit t <;> cases decide (j.val = t) <;> rfl

set_option maxHeartbeats 4000000 in
lemma left_bit (i : Pos b) (t : ℕ) : (left i).val.testBit t = i.val.testBit t := rfl
set_option maxHeartbeats 4000000 in
lemma right_bit (i : Pos b) {t : ℕ} (h : t < b+1) :
    (right i).val.testBit t = if b = t then true else i.val.testBit t := by
  rw [show (right i).val = 2^b*1+i.val by simp [right,add_comm],
      Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases r : b = t
  · subst t
    simp
  rw [ite_eq_left (by omega),ite_eq_right r]

set_option maxHeartbeats 4000000 in
lemma top_left (i : Pos b) : flip (Fin.last b) (left i) = right i := by
  apply pos_ext
  intro t h
  rw [flip_bit,left_bit,right_bit _ h,Fin.val_last]
  by_cases e : b = t
  · subst t
    simp [high_bit i le_rfl]
  simp [e]

set_option maxHeartbeats 4000000 in
lemma top_right (i : Pos b) : flip (Fin.last b) (right i) = left i := by
  rw [← top_left,flip_twice]

set_option maxHeartbeats 4000000 in
lemma below_left (j : Fin b) (i : Pos b) : flip j.castSucc (left i) = left (flip j i) := by
  apply pos_ext
  intro t _
  rw [flip_bit,left_bit,left_bit,flip_bit]
  rfl

set_option maxHeartbeats 4000000 in
lemma below_right (j : Fin b) (i : Pos b) : flip j.castSucc (right i) = right (flip j i) := by
  apply pos_ext
  intro t h
  rw [flip_bit,right_bit _ h,right_bit _ h,flip_bit,Fin.val_castSucc]
  split
  · simp [show j.val ≠ t by omega]
  · rfl

end SumProductProof.Bitonic

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale}

open Bitonic
variable {h : ℕ}

abbrev Dir (s : Scale) := Option (Fin s.L)
def look (p : s.pid) (d : Dir s) := d.elim p (s.neighbor p)
@[simp] lemma look_none (p : s.pid) : look p none = p := rfl
abbrev star {α : Type} (v : s.pid → α) (p : s.pid) := v ∘ look p

set_option maxHeartbeats 4000000 in
lemma site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = flip j (site s p) := by
  apply pos_ext
  intro t ht
  rw [flip_bit,site_bit _ _ ht,site_bit _ _ ht]
  rcases j with ⟨j,u⟩
  by_cases e : j = t
  · subst j
    simp [Scale.neighbor]
  simp [Scale.neighbor,e,Ne.symm e,Fin.ext_iff]

def partner (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if q : j.val < h then (none,flip ⟨j,q⟩ i)
  else (some ⟨j.val-h,by omega⟩,i)

set_option maxHeartbeats 4000000 in
lemma flip_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    flip j (slot s h (p,i)) =
      slot s h (look p (partner s h j i).1,(partner s h j i).2) := by
  apply pos_ext
  intro t ht
  rw [flip_bit,slot_val,slot_val,Nat.testBit_two_pow_mul_add _ i.isLt,
    Nat.testBit_two_pow_mul_add _ (partner s h j i).2.isLt]
  by_cases r : j.val < h
  · simp only [partner,r,↓reduceDIte,look_none,flip_bit]
    by_cases u : t < h
    · rw [ite_eq_left u,ite_eq_left u]
    · simp [u,show j.val ≠ t by omega]
  · simp only [partner,r,↓reduceDIte,look,Option.elim_some,site_neighbor,flip_bit]
    by_cases u : t < h
    · simp [u,show j.val ≠ t by omega]
    · simp [u,show j.val-h = t-h ↔ j.val = t by omega]

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  axis : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  start (x) : run x 0 = x
  step (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (flip (axis t) i))

namespace Net
def output (N : Net b α) (x : Block b α) : Block b α := N.run x (Fin.last _)

variable (N : Net (s.L+h) α)
abbrev Trace := Fin (N.depth+1) → Block h α
abbrev traceCodec (c : Codec α) : Codec N.Trace := pi fun _ => blockCodec h c

def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t j => N.run (flatten s h x) t (slot s h (p,j))

def Check (p : s.pid) (x : Block h α) (z : Dir s → N.Trace) :=
  (∀ j, z none 0 j = x j) ∧ ∀ t : Fin N.depth, ∀ j : Pos h,
    let a := partner s h (N.axis t) j
    z none t.succ j =
      N.upd t (slot s h (p,j)) (z none t.castSucc j) (z a.1 t.castSucc a.2)

set_option maxHeartbeats 4000000 in
lemma trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro j
    exact (congrFun (N.start (flatten s h x)) (slot s h (p,j))).trans (flatten_slot x p j)
  intro t j
  dsimp only [star,trace,Function.comp_apply,look_none]
  rw [N.step,flip_slot]

set_option maxHeartbeats 4000000 in
lemma check_iff (x : s.pid → Block h α) (z : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star z p)) ↔ z = N.trace x := by
  refine ⟨?_,by rintro rfl; exact N.trace_check _⟩
  intro ok
  funext p t j
  induction t using Fin.induction generalizing p j with
  | zero => exact ((ok p).1 j).trans ((N.trace_check x p).1 j).symm
  | succ t ih =>
    exact ((ok p).2 t j).trans ((congrArg₂ _ (ih _ _) (ih _ _)).trans
      ((N.trace_check x p).2 t j).symm)

def last (z : N.Trace) : Block h α := z (Fin.last _)
set_option maxHeartbeats 4000000 in
lemma last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p,i)) := rfl

variable {c : Codec α}

set_option maxHeartbeats 4000000 in
lemma fast_trace (a : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1)*(2^h*(k+1)+1)) :=
  fast_pi_fin fun _ => fast_pi_fin fun _ => a

def cost (c : Codec α) (k l : ℕ) :=
  2^h*(c.len*(k+k+2)+1)+N.depth*(2^h*(c.len*(k+l+2)+1)+1)+1

def Quick (c : Codec α) (w : ℕ) (D : Signals σ) (p : σ → s.pid) (k l : ℕ) :=
  ∀ t j (u v : σ → α), c.Easy w D k u → c.Easy w D k v →
    c.Easy w D l (fun a => N.upd t (slot s h (p a,j)) (u a) (v a))

set_option maxHeartbeats 4000000 in
lemma test {p : σ → s.pid} {x : σ → Block h α} {z : σ → Dir s → N.Trace}
    (upd : N.Quick c w D p k l) (a : (blockCodec h c).Easy w D k x)
    (y : ∀ d, (N.traceCodec c).Easy w D k (fun t => z t d)) :
    Test w D (N.cost c k l) (fun t => N.Check (p t) (x t) (z t)) := by
  have get (d t j) : c.Easy w D k (fun r => z r d t j) := ((y d).apply t).apply j
  exact (test_all_fin fun j => (get none 0 j).eq (a.apply j)).and
    (test_all_fin fun i => test_all_fin fun j =>
      (get _ _ _).eq (upd i j _ _ (get _ _ _) (get _ _ _)))
end Net

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩

namespace Ripple
def carry (x j : ℕ) := ∀ u < j, x.testBit u = true

set_option maxHeartbeats 4000000 in
lemma carry_next (x j : ℕ) : carry x (j+1) ↔ x % 2 = 1 ∧ carry (x/2) j := by
  constructor
  · intro a
    have e := a 0 (Nat.zero_lt_succ _)
    rw [Nat.testBit_zero,decide_eq_true_eq] at e
    exact ⟨e,fun u h => by rw [← Nat.testBit_add_one]; exact a _ (Nat.succ_lt_succ h)⟩
  · rintro ⟨e,a⟩ (_|t) h
    · simp [Nat.testBit_zero,e]
    rw [Nat.testBit_add_one]
    exact a _ (Nat.lt_of_succ_lt_succ h)

set_option maxHeartbeats 4000000 in
lemma plus_bit (x j : ℕ) : (x+1).testBit j = (x.testBit j ^^ decide (carry x j)) := by
  induction j generalizing x with
  | zero =>
    by_cases e : x % 2 = 1
    · simp [Nat.testBit_zero,e,carry,show (x+1) % 2 = 0 by omega]
    · simp [Nat.testBit_zero,e,carry,show (x+1) % 2 = 1 by omega]
  | succ j ih =>
    simp only [carry_next,Nat.testBit_add_one]
    by_cases e : x % 2 = 1
    · rw [show (x+1)/2 = x/2+1 by omega]
      simpa [e] using ih (x/2)
    · rw [show (x+1)/2 = x/2 by omega]
      simp [e]

def send (t : ℕ) (i : Pos b) : Pos b :=
  ⟨Nat.ofBits (fun j : Fin b => i.val.testBit j.val ^^ decide (b ≤ t+j.val ∧ carry i.val j.val)),
   Nat.ofBits_lt_two_pow _⟩

set_option maxHeartbeats 4000000 in
lemma send_bit (t : ℕ) (i : Pos b) {j : ℕ} (h : j < b) :
    (send t i).val.testBit j = (i.val.testBit j ^^ decide (b ≤ t+j ∧ carry i.val j)) :=
  testBit_ofBits_fin (fun r : Fin b => i.val.testBit r.val ^^
    decide (b ≤ t+r.val ∧ carry i.val r.val)) ⟨j,h⟩

set_option maxHeartbeats 4000000 in
lemma send_zero (i : Pos b) : send 0 i = i := by
  apply pos_ext
  intro j e
  simp [send_bit _ _ e,not_le.mpr e]

set_option maxHeartbeats 4000000 in
lemma send_last (i : Pos b) : send b (prev i) = i := by
  apply pos_ext
  intro j h
  rw [send_bit _ _ h]
  have e : b ≤ b+j := Nat.le_add_right ..
  simp only [e,true_and,← plus_bit]
  by_cases z : i.val = 0
  · have r : (prev i).val+1 = 2^b := by
      change (if i.val = 0 then 2^b-1 else i.val-1)+1 = _
      rw [ite_eq_left z,Nat.sub_add_cancel (Nat.pow_pos (by decide))]
    rw [r,z,Nat.zero_testBit,Nat.testBit_two_pow,decide_eq_false h.ne']
  have r : (prev i).val+1 = i.val := by
    change (if i.val = 0 then 2^b-1 else i.val-1)+1 = _
    rw [ite_eq_right z,Nat.sub_add_cancel (by omega)]
  rw [r]
end Ripple

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

abbrev width (s : Scale) := s.L + ch s
abbrev bits (s : Scale) := width s + span s
abbrev Acc (s : Scale) := Signed (bits s)
abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

set_option maxHeartbeats 4000000 in
lemma bit_length (s : Scale) [s.Ample] : (accCodec s).len ≤ span s + 3*s.L := by
  rw [accCodec,len_signed,bits,width]
  have a := (ch_bound s).trans (s.B_mono (show 2 ≤ 10000 by decide))
  have b := s.T_lt_L
  have := s.T_pos
  change ch s ≤ s.L at a
  omega

def Cut (j : Pos (width s)) (a b : Letter s) := j.val = 0 ∨ a.addr ≠ b.addr
def Step (j : Pos (width s)) (a b : Bundle s) :=
  a.2.val = a.1.amt.val + (if Cut j a.1 b.1 then 0 else b.2.val) ∧
    (Cut j a.1 b.1 → b.2.val ≤ limit b.1.addr)

variable (v : Block (width s) (Letter s))

def running (i : Pos (width s)) : Acc s := ⟨∑ j, if j ≤ i then charge (v j) (v i).addr else 0,by
  refine (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g:=fun _ => 2^span s) ?_).trans ?_)
  · intro j _
    unfold charge postAt
    split_ifs
    · exact (v j).amt.property
    all_goals exact Nat.zero_le _
  · simp [Pos,bits,pow_add]⟩

set_option maxHeartbeats 4000000 in
lemma before {i j : Pos (width s)} (a : Monotone v)
    (cut : Cut i (v i) (v (prev i))) (h : j < i) : (v i).addr ≠ (v j).addr := by
  change j.val < i.val at h
  have p : i.val ≠ 0 := by omega
  have e : (prev i).val = i.val-1 := ite_eq_right p
  intro eq
  exact cut.resolve_left p (eq.trans (Letter.addr_middle
    (a (show j.val ≤ (prev i).val by omega)) (a (show (prev i).val ≤ i.val by omega)) eq.symm))

set_option maxHeartbeats 4000000 in
lemma prior (a : Monotone v) (i : Pos (width s)) :
    (∑ j, if j < i then charge (v j) (v i).addr else 0) =
      if Cut i (v i) (v (prev i)) then 0 else (running v (prev i)).val := by
  split
  · rename_i cut
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact charge_zero _ (before v a cut ‹_›)
    rfl
  rename_i same
  have nonzero : i.val ≠ 0 := fun e => same (.inl e)
  have equal : (v i).addr = (v (prev i)).addr := not_not.mp fun e => same (.inr e)
  have p : (prev i).val = i.val-1 := ite_eq_right nonzero
  apply Finset.sum_congr rfl
  intro j _
  have e : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
  simp only [e,equal]

set_option maxHeartbeats 4000000 in
lemma recurrence (a : Monotone v) (i : Pos (width s)) :
    (running v i).val = (v i).amt.val +
      (if Cut i (v i) (v (prev i)) then 0 else (running v (prev i)).val) := by
  rw [← prior v a]
  have h := Fintype.sum_ite_eq' i (fun _ => (v i).amt.val)
  rw [← h,← Finset.sum_add_distrib]
  dsimp only [running]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with e|rfl|e
  · simp [e,e.le,e.ne]
  · simp
  · simp [e.ne',not_le.mpr e,not_lt.mpr e.le]

end SumProductProof.Host.Cargo

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

variable (v : Block (width s) (Letter s))

set_option maxHeartbeats 4000000 in
lemma after {i j : Pos (width s)} (a : Monotone v)
    (cut : Cut i (v i) (v (prev i))) (h : prev i < j) : (v (prev i)).addr ≠ (v j).addr := by
  change (prev i).val < j.val at h
  by_cases p : i.val = 0
  · have q : (prev i).val = 2^width s-1 := ite_eq_left p
    omega
  have e : (prev i).val = i.val-1 := ite_eq_right p
  intro eq
  exact cut.resolve_left p (Letter.addr_middle (a (show (prev i).val ≤ i.val by omega))
    (a (show i.val ≤ j.val by omega)) eq).symm

set_option maxHeartbeats 4000000 in
lemma final_sum {i} (a : Monotone v) (cut : Cut i (v i) (v (prev i))) :
    (running v (prev i)).val = ∑ j, charge (v j) (v (prev i)).addr := by
  dsimp only [running]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  exact (charge_zero _ (after v a cut (not_le.mp ‹_›))).symm

set_option maxHeartbeats 4000000 in
lemma boundary {d : Addr s} (hit : ∃ j, d = (v j).addr) :
    ∃ i, Cut i (v i) (v (prev i)) ∧ d = (v (prev i)).addr := by
  let X := Finset.univ.filter (fun j => d = (v j).addr)
  have nonempty : X.Nonempty := by simpa [X,Finset.Nonempty] using hit
  let j := X.max' nonempty
  have mem : j ∈ X := X.max'_mem nonempty
  have e := (Finset.mem_filter.mp mem).2
  by_cases h : j.val+1 < 2^width s
  · let i : Pos (width s) := ⟨_,h⟩
    have p : prev i = j := Fin.ext (by simp [prev,i])
    refine ⟨i,?_⟩
    rw [p]
    refine ⟨Or.inr fun u => ?_,e⟩
    have z : i ≤ j := Finset.le_max' X i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.trans u.symm⟩)
    exact (Nat.not_succ_le_self _) z
  · have p : prev (0 : Pos (width s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0,Or.inl rfl,p.symm ▸ e⟩

set_option maxHeartbeats 4000000 in
lemma steps_iff (a : Monotone v) (u : Block (width s) (Acc s)) :
    (∀ j, Step j (v j,u j) (v (prev j),u (prev j))) ↔
      u = running v ∧ ∀ d, ∑ j, charge (v j) d ≤ limit d := by
  constructor
  · intro h
    have forced : u = running v := by
      funext i
      induction i using (wellFounded_lt (α:=Pos (width s))).induction with
      | _ i ih =>
        apply Subtype.ext
        rw [recurrence v a]
        refine (h i).1.trans ?_
        dsimp only
        split
        · rfl
        rename_i same
        have e : i.val ≠ 0 := fun g => same (.inl g)
        have t : (prev i).val = i.val-1 := ite_eq_right e
        rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨forced,fun d => ?_⟩
    subst u
    by_cases g : ∃ j, d = (v j).addr
    · obtain ⟨j,c,rfl⟩ := boundary v g
      rw [← final_sum v a c]
      exact (h j).2 c
    rw [Finset.sum_eq_zero (fun j _ => charge_zero _ (fun e => g ⟨j,e⟩))]
    exact limit_nonneg d
  · rintro ⟨rfl,h⟩ i
    exact ⟨recurrence v a i,fun c => (final_sum v a c).le.trans (h _)⟩

end SumProductProof.Host.Cargo

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

 
structure Frame (n b : ℕ) where
  map : Pos n → Pos b
  size : n ≤ b
  bit (i : Pos n) (j : Fin n) : (map i).val.testBit j.val = i.val.testBit j.val
  move (i : Pos n) (j : Fin n) : flip (j.castLE size) (map i) = map (flip j i)

namespace Frame
def whole (b : ℕ) : Frame b b := ⟨id,le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩

variable (e : Frame (n+1) b)

def first : Frame n b where
  map := e.map ∘ left
  size := (Nat.le_succ n).trans e.size
  bit i j := e.bit (left i) j.castSucc
  move i j := (e.move (left i) j.castSucc).trans (congrArg e.map (below_left j i))

def second : Frame n b where
  map := e.map ∘ right
  size := (Nat.le_succ n).trans e.size
  bit i j := by
    have t := e.bit (right i) j.castSucc
    refine t.trans ?_
    rw [right_bit _ j.castSucc.isLt,ite_eq_right (by simp; omega),Fin.val_castSucc]
  move i j := (e.move (right i) j.castSucc).trans (congrArg e.map (below_right j i))

set_option maxHeartbeats 4000000 in
lemma first_top (i : Pos n) : (e.first.map i).val.testBit n = false :=
  (e.bit (left i) (Fin.last _)).trans (high_bit i le_rfl)
set_option maxHeartbeats 4000000 in
lemma second_top (i : Pos n) : (e.second.map i).val.testBit n = true := by
  refine (e.bit (right i) (Fin.last _)).trans ?_
  rw [right_bit _ (Fin.last _).isLt]
  exact ite_eq_left rfl

def axis : Fin b := ⟨n,e.size⟩
set_option maxHeartbeats 4000000 in
lemma across (i : Pos n) : flip e.axis (e.first.map i) = e.second.map i :=
  (e.move _ (Fin.last _)).trans (congrArg e.map (top_left i))
set_option maxHeartbeats 4000000 in
lemma back (i : Pos n) : flip e.axis (e.second.map i) = e.first.map i :=
  (e.move _ (Fin.last _)).trans (congrArg e.map (top_right i))
end Frame

end SumProductProof.Bitonic

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

variable [LinearOrder α]

def choose (first : Bool) (a b : α) := if first then min a b else max a b
def pair (u : Bool) (x : Block (b+1) α) : Block b α :=
  fun i => choose u (x (left i)) (x (right i))

noncomputable def merge : (b : ℕ) → Bool → Block b α → Block b α
  | 0,_,x => x
  | b+1,u,x => join (merge b u (pair u x)) (merge b u (pair (!u) x))

noncomputable def sort : (b : ℕ) → Bool → Block b α → Block b α
  | 0,_,x => x
  | b+1,u,x => merge (b+1) u (join (sort b true (x ∘ left)) (sort b false (x ∘ right)))

set_option maxHeartbeats 4000000 in
lemma choose_comm (u : Bool) (a b : α) : choose u a b = choose u b a := by
  cases u <;> simp [choose,min_comm,max_comm]

section
variable [LinearOrder β] {f : α → β}
set_option maxHeartbeats 4000000 in
lemma observe_pair (m : Monotone f) (u : Bool) (x : Block (b+1) α) :
    f ∘ pair u x = pair u (f ∘ x) := by
  funext i
  cases u <;> simp [pair,choose,m.map_min,m.map_max]

set_option maxHeartbeats 4000000 in
lemma observe_merge (m : Monotone f) (u : Bool) (x : Block b α) :
    f ∘ merge b u x = merge b u (f ∘ x) := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [merge,map_join,ih,observe_pair m]

set_option maxHeartbeats 4000000 in
lemma observe_sort (m : Monotone f) (u : Bool) (x : Block b α) :
    f ∘ sort b u x = sort b u (f ∘ x) := by
  induction b generalizing u with
  | zero => rfl
  | succ b ih =>
    simp only [sort,observe_merge m,map_join,ih]
    rfl
end

section
variable [AddCommMonoid β] (f : α → β)
set_option maxHeartbeats 4000000 in
lemma pair_value (u : Bool) (x y : α) :
    f (choose u x y) + f (choose (!u) x y) = f x + f y := by
  rcases le_total x y with g|g
  · cases u <;> simp [choose,min_eq_left g,max_eq_right g,add_comm]
  · cases u <;> simp [choose,min_eq_right g,max_eq_left g,add_comm]
set_option maxHeartbeats 4000000 in
lemma merge_value (u : Bool) (x : Block b α) : ∑ j, f (merge b u x j) = ∑ j, f (x j) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [merge,sum_join,ih,ih,sum_halves f x,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => pair_value f _ _ _
set_option maxHeartbeats 4000000 in
lemma sort_value (u : Bool) (x : Block b α) : ∑ j, f (sort b u x j) = ∑ j, f (x j) := by
  induction b generalizing u with
  | zero => rfl
  | succ b ih =>
    rw [sort,merge_value,sum_join,ih,ih,sum_halves f x]
    rfl
end

end SumProductProof.Bitonic

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

abbrev Mode (b : ℕ) := Bool ⊕ Fin b
structure Layer (b : ℕ) where
  axis : Fin b
  mode : Mode b

def rising (d : Mode b) (i : Pos b) : Bool :=
  d.elim id (fun k => !(i.val.testBit k.val))
def smaller (l : Layer b) (i : Pos b) : Bool := rising l.mode i ^^ i.val.testBit l.axis.val
def advance [LinearOrder α] (x : Block b α) (l : Layer b) : Block b α :=
  fun i => choose (smaller l i) (x i) (x (flip l.axis i))

noncomputable def sweep (b : ℕ) (d : Mode b) : (n : ℕ) → n ≤ b → List (Layer b)
  | 0,_ => []
  | n+1,e => ⟨⟨n,e⟩,d⟩ :: sweep b d n ((Nat.le_succ n).trans e)

noncomputable def phases (b : ℕ) : (n : ℕ) → n ≤ b → Mode b → List (Layer b)
  | 0,_,_ => []
  | n+1,e,d => phases b n ((Nat.le_succ n).trans e) (.inr ⟨n,e⟩) ++ sweep b d (n+1) e

def layers (b : ℕ) := phases b b le_rfl (.inl true)

set_option maxHeartbeats 4000000 in
lemma length_sweep (d : Mode b) (e : n ≤ b) : (sweep b d n e).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep,List.length_cons,ih]

set_option maxHeartbeats 4000000 in
lemma length_phases (e : n ≤ b) (d : Mode b) : (phases b n e d).length ≤ n^2 := by
  induction n generalizing d with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [phases,List.length_append,length_sweep]
    exact (Nat.add_le_add_right (ih ((Nat.le_succ n).trans e) _) (n+1)).trans (by nlinarith)

set_option maxHeartbeats 4000000 in
lemma length_layers : (layers b).length ≤ b^2 := length_phases le_rfl _

end SumProductProof.Bitonic

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

variable [LinearOrder α] {d : Mode b} {u : Bool}

set_option maxHeartbeats 4000000 in
lemma first_step (e : Frame (n+1) b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    advance x ⟨e.axis,d⟩ ∘ e.first.map = pair u (x ∘ e.map) := by
  funext i
  have r : rising d (e.first.map i) = u := h (left i)
  change choose (rising d (e.first.map i) ^^ (e.first.map i).val.testBit n)
    (x (e.first.map i)) (x (flip e.axis (e.first.map i))) = _
  rw [r,e.first_top,Bool.xor_false,e.across]
  rfl

set_option maxHeartbeats 4000000 in
lemma second_step (e : Frame (n+1) b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    advance x ⟨e.axis,d⟩ ∘ e.second.map = pair (!u) (x ∘ e.map) := by
  funext i
  have r : rising d (e.second.map i) = u := h (right i)
  change choose (rising d (e.second.map i) ^^ (e.second.map i).val.testBit n)
    (x (e.second.map i)) (x (flip e.axis (e.second.map i))) = _
  rw [r,e.second_top,Bool.xor_true,e.back,choose_comm]
  rfl

set_option maxHeartbeats 4000000 in
lemma do_sweep (e : Frame n b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    (sweep b d n e.size).foldl advance x ∘ e.map = merge n u (x ∘ e.map) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [sweep,List.foldl_cons,merge]
    apply halves
    · rw [join_first]
      exact (ih e.first _ (fun i => h (left i))).trans
        (congrArg (merge n u) (first_step e x h))
    · rw [join_second]
      exact (ih e.second _ (fun i => h (right i))).trans
        (congrArg (merge n u) (second_step e x h))

set_option maxHeartbeats 4000000 in
lemma do_sort (e : Frame n b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    (phases b n e.size d).foldl advance x ∘ e.map = sort n u (x ∘ e.map) := by
  induction n generalizing d u with
  | zero => rfl
  | succ n ih =>
    rw [phases,List.foldl_append,do_sweep e _ h,sort]
    apply congrArg (merge (n+1) u)
    apply halves
    · rw [join_first]
      exact ih (d:=.inr e.axis) (u:=true) e.first (fun i => by
        change (!(e.first.map i).val.testBit n) = true
        rw [e.first_top]; rfl)
    · rw [join_second]
      exact ih (d:=.inr e.axis) (u:=false) e.second (fun i => by
        change (!(e.second.map i).val.testBit n) = false
        rw [e.second_top]; rfl)

set_option maxHeartbeats 4000000 in
lemma layers_sort (x : Block b α) : (layers b).foldl advance x = sort b true x :=
  do_sort (d:=.inl true) (u:=true) (Frame.whole b) x (fun _ => rfl)

end SumProductProof.Bitonic

end
end
