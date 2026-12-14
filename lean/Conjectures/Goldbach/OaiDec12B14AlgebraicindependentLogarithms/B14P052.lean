import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P051
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P041
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Scale
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P038
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- Tensor.Diagonal.SeparatorFast
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev port := Codec.fin 4

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)

theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)

theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)

theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)

theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le

abbrev label (M : ℕ) := (Codec.fin M).prod port

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)

abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

variable [Numeric]

theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))

  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')

theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)

theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩

theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)

theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)

theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩

theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val

theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (target.get k).val).mono (by decide)
  · exact (hj.eq (target.get k)).mono (by decide)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact (hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))

theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))

theorem hit {i x d below mass} (hi : Access S 12 (Codec.fin M) i)
    (k : Trial) (hd : Amount S 12 d) (hx : Access S 12 (Codec.fin M) x)
    (hb : Amount S 12 below) (hm : Amount S 12 mass) :
    Query S 18 (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ S.b.fuel 0 :=
    le_trans (le_trans (by decide) (S.b.big 0)) Nat.lt_two_pow_self.le
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact (dz.imp (hx.eq hi)).and (dz.not.imp interval)

theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Query.all trials fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))

theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))

  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)

theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorMeso
-- Replaced eight bound tactic calls with explicit proof terms.
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded

namespace Separator.Fast
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
variable [Numeric]

theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _

    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel

variable (s : Scale)

abbrev base := (10:ℕ)^24

abbrev Q := s.B (((10^100)^9 * 10^2))
abbrev depth := (((10^100)^9 * 10^5)) * s.T

section
omit [Numeric]

-- Decimal indices shared by the eight comparison proofs.
private abbrev sepIndex0 : ℕ := 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sepIndex1 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sepIndex2 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev sepIndex3 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sepIndex4 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sepIndex5 : ℕ := 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sepIndex6 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
private abbrev sepIndex7 : ℕ := 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sepIndex8 : ℕ := 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
private abbrev sepIndex9 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sepIndex10 : ℕ := 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001

private theorem base_large : 4096 ≤ s.B base := by
  exact (Nat.le_trans (R_of_eq true 4096 (v s ⟨0,0,0,4096⟩) (v_lit s 4096)) (Nat.le_trans
    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,4096⟩ ⟨0,1000000000000000000000000,0,1⟩ (Eq.refl true)))
    (R_of_eq false (s.B base) (v s ⟨0,1000000000000000000000000,0,1⟩) (v_B s
    1000000000000000000000000))))

private theorem shrink_le : 2*s.B (2*gap) ≤ Q s := by
  exact (Nat.le_trans (BoundCore.R_mul s true 2 (s.B (2 * gap)) ⟨0,0,0,2⟩ ⟨0,sepIndex0,0,1⟩ (R_of_eq
    true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (R_of_eq true (s.B (2 * gap)) (v s ⟨0,sepIndex0,0,1⟩) (v_B s
    sepIndex0))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,sepIndex0,0,2⟩ ⟨0,sepIndex1,0,1⟩ (Eq.refl
    true))) (R_of_eq false (s.B ((10 ^ 100) ^ 9 * 10 ^ 2)) (v s ⟨0,sepIndex1,0,1⟩) (v_B s
    sepIndex1))))

private theorem depth_large : 4 * Q s ≤ 2 ^ depth s := by
  exact (Nat.le_trans (BoundCore.L_mul s true 4 (Q s) ⟨0,0,1,1⟩ 1 sepIndex1 (R_trans true 4 (Nat.pow 2
    (v s ⟨0,0,0,2⟩)) (Nat.pow 2 (v s ⟨0,0,1,1⟩)) (L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (two_lt
    (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,0,1,1⟩ (Eq.refl true))))) (R_of_eq true (s.B ((10 ^ 100) ^ 9 * 10 ^ 2))
    (Nat.pow 2 (v s ⟨0,0,1,sepIndex1⟩)) (L_B s sepIndex1))) (Nat.le_trans (Nat.le_of_lt (two_lt
    (lt_of_dom s ⟨0,0,1,sepIndex2⟩ ⟨0,0,1,sepIndex3⟩ (Eq.refl true)))) (L_pow s false 2 (depth s)
    ⟨0,0,0,1⟩ ⟨0,0,1,sepIndex3⟩ (L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_mul s false ((10 ^ 100) ^
    9 * 10 ^ 5) s.T ⟨0,0,0,sepIndex3⟩ ⟨0,0,1,1⟩ (BoundCore.R_mul s false ((10 ^ 100) ^ 9) (10 ^ 5)
    ⟨0,0,0,sepIndex4⟩ ⟨0,0,0,100000⟩ (R_pow s false (10 ^ 100) 9
    ⟨0,0,0,10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
    (R_pow s false 10 100 ⟨0,0,0,10⟩ (R_of_eq false 10 (v s ⟨0,0,0,10⟩) (v_lit s 10)))) (R_pow s false
    10 5 ⟨0,0,0,10⟩ (R_of_eq false 10 (v s ⟨0,0,0,10⟩) (v_lit s 10)))) (R_of_eq false s.T (v s
    ⟨0,0,1,1⟩) (v_T s))))))

private theorem size_large : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.B (((10^100)^9 * 10^50)) := by
  exact (Nat.le_trans (BoundCore.L_mul s true (1025 ^ (4096 * depth s)) (Q s * 4 + 1)
    ⟨0,0,1,sepIndex5⟩ sepIndex5 sepIndex6 (L_pow s true 1025 (4096 * depth s) ⟨0,0,0,11⟩
    ⟨0,0,1,sepIndex7⟩ (L_lit_hi s 1025 11 (Eq.refl true)) (BoundCore.R_mul s true 4096 (depth s)
    ⟨0,0,0,4096⟩ ⟨0,0,1,sepIndex3⟩ (R_of_eq true 4096 (v s ⟨0,0,0,4096⟩) (v_lit s 4096))
    (BoundCore.R_mul s true ((10 ^ 100) ^ 9 * 10 ^ 5) s.T ⟨0,0,0,sepIndex3⟩ ⟨0,0,1,1⟩ (BoundCore.R_mul
    s true ((10 ^ 100) ^ 9) (10 ^ 5) ⟨0,0,0,sepIndex4⟩ ⟨0,0,0,100000⟩ (R_pow s true (10 ^ 100) 9
    ⟨0,0,0,10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
    (R_pow s true 10 100 ⟨0,0,0,10⟩ (R_of_eq true 10 (v s ⟨0,0,0,10⟩) (v_lit s 10)))) (R_pow s true 10
    5 ⟨0,0,0,10⟩ (R_of_eq true 10 (v s ⟨0,0,0,10⟩) (v_lit s 10)))) (R_of_eq true s.T (v s ⟨0,0,1,1⟩)
    (v_T s))))) (R_trans true (Q s * 4 + 1) (Nat.pow 2 ((v s ⟨0,0,1,sepIndex2⟩).add 1)) (Nat.pow 2 (v
    s ⟨0,0,1,sepIndex6⟩)) (L_add (Q s * 4) 1 (v s ⟨0,0,1,sepIndex2⟩) (BoundCore.L_mul s true (Q s) 4
    ⟨0,0,1,sepIndex1⟩ sepIndex1 1 (R_of_eq true (s.B ((10 ^ 100) ^ 9 * 10 ^ 2)) (Nat.pow 2 (v s
    ⟨0,0,1,sepIndex1⟩)) (L_B s sepIndex1)) (R_trans true 4 (Nat.pow 2 (v s ⟨0,0,0,2⟩)) (Nat.pow 2 (v s
    ⟨0,0,1,1⟩)) (L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,0,1,1⟩
    (Eq.refl true)))))) (R_trans true 1 (Nat.pow 2 (v s ⟨0,0,0,0⟩)) (Nat.pow 2 (v s
    ⟨0,0,1,sepIndex2⟩)) (L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩
    ⟨0,0,1,sepIndex2⟩ (Eq.refl true)))))) (R_two true ((v s ⟨0,0,1,sepIndex2⟩).add 1) (v s
    ⟨0,0,1,sepIndex6⟩) (R_add s true (v s ⟨0,0,1,sepIndex2⟩) 1 ⟨0,0,1,sepIndex2⟩ sepIndex2 1
    (Nat.le_refl (v s ⟨0,0,1,sepIndex2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,0,1,1⟩) (R_of_eq
    true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ (Eq.refl
    true)))))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,sepIndex8⟩ ⟨0,0,1,sepIndex9⟩
    (Eq.refl true)))) (R_of_eq false (s.B ((10 ^ 100) ^ 9 * 10 ^ 50)) (Nat.pow 2 (v s
    ⟨0,0,1,sepIndex9⟩)) (L_B s sepIndex9))))

private theorem fuel_le : s.B (base * 32^34) ≤ s.B (10^100) := by
  exact (Nat.le_trans (R_of_eq true (s.B (base * 32 ^ 34)) (v s
    ⟨0,1496577676626844588240573268701473812127674924007424000000000000000000000000,0,1⟩) (v_B s
    1496577676626844588240573268701473812127674924007424000000000000000000000000)) (Nat.le_trans
    (Nat.le_of_lt (lt_of_dom s
    ⟨0,1496577676626844588240573268701473812127674924007424000000000000000000000000,0,1⟩
    ⟨0,10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,1⟩
    (Eq.refl true))) (R_of_eq false (s.B (10 ^ 100)) (v s
    ⟨0,10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,1⟩)
    (v_B s
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))

private theorem names_fit : 4*(2 ^ s.B (10^20))+1 ≤ 2 ^ s.B base := by
  exact (Nat.le_trans (R_trans true (4 * 2 ^ s.B (10 ^ 20) + 1) (Nat.pow 2 ((v s
    ⟨0,100000000000000000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,100000000000000000000,0,3⟩)) (L_add (4 *
    2 ^ s.B (10 ^ 20)) 1 (v s ⟨0,100000000000000000000,0,2⟩) (BoundCore.L_mul s true 4 (2 ^ s.B (10 ^
    20)) ⟨0,100000000000000000000,0,1⟩ 1 1 (R_trans true 4 (Nat.pow 2 (v s ⟨0,0,0,2⟩)) (Nat.pow 2 (v s
    ⟨0,100000000000000000000,0,1⟩)) (L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (two_lt (lt_of_dom s
    ⟨0,0,0,2⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))) (L_pow s true 2 (s.B (10 ^ 20))
    ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B (10 ^
    20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))) (R_trans true 1 (Nat.pow
    2 (v s ⟨0,0,0,0⟩)) (Nat.pow 2 (v s ⟨0,100000000000000000000,0,2⟩)) (L_lit_hi s 1 0 (Eq.refl true))
    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,100000000000000000000,0,2⟩ (Eq.refl true))))))
    (R_two true ((v s ⟨0,100000000000000000000,0,2⟩).add 1) (v s ⟨0,100000000000000000000,0,3⟩) (R_add
    s true (v s ⟨0,100000000000000000000,0,2⟩) 1 ⟨0,100000000000000000000,0,2⟩ 2 1 (Nat.le_refl (v s
    ⟨0,100000000000000000000,0,2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s
    ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt
    (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))))) (Nat.le_trans
    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,100000000000000000000,0,3⟩ ⟨0,1000000000000000000000000,0,1⟩
    (Eq.refl true)))) (L_pow s false 2 (s.B base) ⟨0,0,0,1⟩ ⟨0,1000000000000000000000000,0,1⟩
    (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B base) (v s ⟨0,1000000000000000000000000,0,1⟩)
    (v_B s 1000000000000000000000000)))))

private theorem choices_fit : 1024 * Q s ≤ 2 ^ s.B base := by
  exact (Nat.le_trans (BoundCore.L_mul s true 1024 (Q s) ⟨0,0,1,1⟩ 1 sepIndex1 (R_trans true 1024
    (Nat.pow 2 (v s ⟨0,0,0,10⟩)) (Nat.pow 2 (v s ⟨0,0,1,1⟩)) (L_lit_hi s 1024 10 (Eq.refl true))
    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,10⟩ ⟨0,0,1,1⟩ (Eq.refl true))))) (R_of_eq true (s.B ((10
    ^ 100) ^ 9 * 10 ^ 2)) (Nat.pow 2 (v s ⟨0,0,1,sepIndex1⟩)) (L_B s sepIndex1))) (Nat.le_trans
    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,sepIndex2⟩ ⟨0,1000000000000000000000000,0,1⟩ (Eq.refl
    true)))) (L_pow s false 2 (s.B base) ⟨0,0,0,1⟩ ⟨0,1000000000000000000000000,0,1⟩ (L_lit_lo s 2 1
    (Eq.refl true)) (R_of_eq false (s.B base) (v s ⟨0,1000000000000000000000000,0,1⟩) (v_B s
    1000000000000000000000000)))))

private theorem time_le : 4096 * depth s + 1 ≤ s.B base := by
  exact (Nat.le_trans (R_add s true (4096 * depth s) 1 ⟨0,0,1,sepIndex7⟩ sepIndex7 1 (BoundCore.R_mul
    s true 4096 (depth s) ⟨0,0,0,4096⟩ ⟨0,0,1,sepIndex3⟩ (R_of_eq true 4096 (v s ⟨0,0,0,4096⟩) (v_lit
    s 4096)) (BoundCore.R_mul s true ((10 ^ 100) ^ 9 * 10 ^ 5) s.T ⟨0,0,0,sepIndex3⟩ ⟨0,0,1,1⟩
    (BoundCore.R_mul s true ((10 ^ 100) ^ 9) (10 ^ 5) ⟨0,0,0,sepIndex4⟩ ⟨0,0,0,100000⟩ (R_pow s true
    (10 ^ 100) 9
    ⟨0,0,0,10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
    (R_pow s true 10 100 ⟨0,0,0,10⟩ (R_of_eq true 10 (v s ⟨0,0,0,10⟩) (v_lit s 10)))) (R_pow s true 10
    5 ⟨0,0,0,10⟩ (R_of_eq true 10 (v s ⟨0,0,0,10⟩) (v_lit s 10)))) (R_of_eq true s.T (v s ⟨0,0,1,1⟩)
    (v_T s)))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,0,1,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit
    s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ (Eq.refl true))))) (Nat.le_trans
    (Nat.le_of_lt (lt_of_dom s ⟨0,0,1,sepIndex10⟩ ⟨0,1000000000000000000000000,0,1⟩ (Eq.refl true)))
    (R_of_eq false (s.B base) (v s ⟨0,1000000000000000000000000,0,1⟩) (v_B s
    1000000000000000000000000))))

end

def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (base_large s).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]

theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := shrink_le s
  have hb : 4 * Q s ≤ 2 ^ depth s := depth_large s
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := size_large s
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact fuel_le s
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact names_fit s
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact choices_fit s
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact time_le s
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- Tensor.Diagonal.SeparatorNumeric
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)

theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits

theorem Numeric.assemblyStep : Numeric where
  fin b k hk := by
    have := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
    have := b.big 0
    have : 4096 * b.fuel 0 ≤ b.fuel 1 := b.jump 0
    exact ⟨(Codec.fast_fin k).mono (by omega)⟩
  val {_ _ n k x} h := by
    have len := h.len
    rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
    exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩

  add {_ S n x y} h g := by
    have bd (s) : x s + y s ≤ 2 ^ (S.b.fuel n + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (h.bound s) (g.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (h.nd.add g.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  scale {_ S n x} h {k} hk := by
    have bd (s) : k * x s ≤ 2 ^ (S.b.fuel n + S.b.fuel n) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))) (h.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      ((NDigits.const (k := 0) k).mul h.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  lt h g := ⟨(h.nd.lt g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
  le h g := ⟨(h.nd.le g.nd _ h.bound g.bound).mono (cost (by omega) (by omega))⟩
  eq h g := ⟨(h.nd.eq g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩

end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
