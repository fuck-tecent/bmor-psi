import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part007


namespace Port322
section Source343
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Fast
open Graded
variable {M Q t : ℕ} {σ : Type} {S : Source σ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev port := Codec.fin 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev label (M : ℕ) := (Codec.fin M).prod port
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)
variable [Numeric]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
end Source343
section Source344
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Graded
namespace Separator.Fast
variable [Numeric]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cheap {M Q t : ℕ} (b : Budget)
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev base := (10:ℕ)^24
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact ExplicitEstimates.estSeparatorMeso55 s).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]
omit [Numeric] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Q := s.B (10^902)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev depth := (10^905) * s.T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact ExplicitEstimates.estSeparatorMeso67 s
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact ExplicitEstimates.estSeparatorMeso68 s
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by exact ExplicitEstimates.estSeparatorMeso69 s
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact ExplicitEstimates.estSeparatorMeso72 s
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact ExplicitEstimates.estSeparatorMeso73 s
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact ExplicitEstimates.estSeparatorMeso74 s
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact ExplicitEstimates.estSeparatorMeso75 s
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩
end Separator.Fast
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end Source344
section Source345
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
end Source345
end Port322
namespace Port322
section Source305
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def span := s.B (10^610)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ch := (peak-gap/20) * s.T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Label := Fin (span s) → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev labelCodec : Codec (Label s) := word _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Box := Bool × Label s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Amt := Signed (span s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev amtCodec : Codec (Amt s) := signed _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Letter where
  addr : Addr s
  amt : Amt s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)
variable {s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def limit (d : Addr s) : ℤ := (threshold d).toNat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d
namespace Letter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev order (s : Scale) : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem key_mono {l m : Letter s} (h : (order s).le l m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem addr_middle {l m n : Letter s} (hl : (order s).le l m) (hn : (order s).le m n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))
end Letter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteLetter (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]
namespace Cargo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev b (s : Scale) := s.L + ch s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def accBits (s : Scale) := b s + span s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Acc (s : Scale) := Signed (accBits s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Bundle (s : Scale) := Letter s × Acc s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr
open Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)
section Running
variable (a : Block (b s) (Letter s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem reset_left (ha : let _ord := Letter.order s; Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem recurrence (ha : let _ord := Letter.order s; Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      refine congrArg ((a i).amt.val + ·) ?_
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := ite_eq_right hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem reset_right (ha : let _ord := Letter.order s; Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := ite_eq_left hi
    omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem total_at_cut (ha : let _ord := Letter.order s; Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem prev_val_of_pos {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) :
    (prev i).val = i.val - 1 := ite_eq_right hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem prev_val_zero {n : ℕ} [NeZero n] :
    (prev (0 : Fin n)).val = n - 1 := by simp [prev]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := by
      have e : (prev i).val = i.val - 1 := prev_val_of_pos i (Nat.succ_ne_zero j.val)
      exact Fin.ext e
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := by
      have e : (prev (0 : Pos (b s))).val = 2^(b s)-1 := prev_val_zero
      exact Fin.ext (e.trans (by omega))
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem steps_iff (ha : let _ord := Letter.order s; Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := ite_eq_right hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩
end Running
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev sortNet (s : Scale) := let _ord := Letter.order s; sorter (s.L + ch s) (Letter s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)
section
variable (x : s.pid → CargoBlock s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sorted := (sortNet s).output (flatten s _ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def totals := (flatten s _).symm (running (sorted x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  let _ord := Letter.order s
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  let _ord := Letter.order s
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩
end
end Cargo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)
section
variable (s) (w : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by exact ExplicitEstimates.estHostCargo368 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact ExplicitEstimates.estHostCargo373 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by exact ExplicitEstimates.estHostCargo376 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by exact ExplicitEstimates.estHostCargo379 s)
namespace Cargo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by exact ExplicitEstimates.estHostCargo384 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by exact ExplicitEstimates.estHostCargo387 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := let _ord := Letter.order s; sorter_depth ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      exact ExplicitEstimates.estHostCargo396 s (sort_depth s) (sh_depth s))
end Cargo
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff
namespace Cargo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => (Letter.order s).le (f a) (g a)) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by exact ExplicitEstimates.estHostCargo426 s ((fast_addr s w).len_le) ((fast_amt s w).len_le))
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl
variable {p : σ → s.pid}
open Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by exact ExplicitEstimates.estHostCargo446 s ((fast_addr s w).len_le))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by exact ExplicitEstimates.estHostCargo462 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  let _ord := Letter.order s
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    exact ExplicitEstimates.estHostCargo481 s (sort_depth s) (sh_depth s) ((fast_letter s w).len_le) ((fast_bundle s w).len_le))
end Cargo
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end Source305
section Source306
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {σ α β : Type} {w k : ℕ}
namespace Codec
variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun i => Bit.input ⟨i, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Easy.decoder (h : c.Easy w (d.ofFn f) q Erdos322Aux.rootAlias35) :
    ∃ g : β → c.idx → Bool, (@word c.idx c.finite).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using fun i => (h i).extend
  exact ⟨fun y i => t i y, ht, fun x => funext (fun i => he i x)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Easy.injective (h : c.Easy w (d.ofFn f) q Erdos322Aux.rootAlias35) : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  exact fun _ _ e => c.inj (by rw [← hg, ← hg, e])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {R : α → Prop} {r : ℕ} (hr : Test w c.src r R) :
    Test w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (fun y => ∃ x, f x = y ∧ R x) := by
  let _cf := @Codec.finite
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ (word _).ofFn g
  have hread : (word _).Easy w T 0 g := (Easy.from_input _ _).more Set.subset_union_right
  have htest := (hc.test_exists hr).rewire (u := g) hread
  choose out ho he using fun i => (hf i).extend_src
  have checks : Test w T (d.len*(p+2)) (fun y => ∀ i, out i (g y) = d.val y i) := by
    apply Test.all
    intro i
    have t : Bit w T p (fun y => out i (g y)) := by simpa using (ho i).comp_word (u := g) hread
    exact t.eq (l := 0) ((Bit.src d i).more Set.subset_union_left)
  apply Test.after _ hg.make.keep
  refine ((htest.and checks).congr ?_).mono (by omega)
  intro y
  constructor
  · rintro ⟨⟨x, hx, h⟩, h'⟩
    exact ⟨x, d.inj (funext fun i => by rw [← he, hx, h']), h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, (hgf x).symm, h⟩, fun i => by rw [hgf, he]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fast.test_image (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) :
    Test w d.src (c.len*q + (k + d.len*(p+2)+2)) (fun y => y ∈ Set.range f) :=
  (hc.test_image_exists hf hb (r := 0) (.const True)).congr (by simp [Set.mem_range])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fast.digits_extend (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {z : α → ℤ} {r : ℕ} (hz : Digits w c.src r z) :
    Digits w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (Function.extend f z (fun _ => 0)) := by
  intro i
  apply test_bit_iff.mp
  apply (hc.test_image_exists hf hb (hz i).test).congr
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp [hb.injective.eq_iff, hb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy]
    simp [show ∀ x, f x ≠ y from not_exists.mp hy]
    exact Nat.zero_testBit _
variable {I : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) :
    c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem patch_outside (e : c.idx ↪ I) (x : α) {j : I} (hj : j ∉ Set.range e) :
    c.patch e x j = false :=
  Function.extend_apply' _ _ _ hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) :=
  fun _ _ h => c.inj (funext fun i => by rw [← patch_apply e, h, patch_apply])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  let _cf := c.finite
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)
variable [Finite I]
variable {S : Signals σ} {x : σ → α}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Easy.patch (h : c.Easy w S k x) (e : c.idx ↪ I) :
    (word _).Easy w S k (fun s => c.patch e (x s)) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (h i).congr (fun s => (patch_apply ..).symm)
  · exact (Bit.const false).congr (fun s => (patch_outside e _ hj).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Easy.of_patch {e : c.idx ↪ I}
    (h : (word _).Easy w S k (fun s => c.patch e (x s))) : c.Easy w S k x :=
  fun i => (h (e i)).congr (fun _ => patch_apply ..)
end Codec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩
namespace JointPairs
variable {S D : Signals σ} {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Script (k q : ℕ) := Fin k → Fin q → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem helpers (hq : max 4 w ≤ q) (h : Makes w S k D)
    (I : Type) :
    ∃ H : σ → Script k q,
      ∀ (E : I → Set σ), (∀ i j, (E i ∩ E j).Nonempty) →
      ∀ x, (∀ b ∈ available S, ∃ i, ∀ t ∈ E i, b t = b x) →
      ∀ y : Script k q, (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
        H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h with
  | stop h =>
    refine ⟨fun _ _ _ => false, fun E hE x hx y hy => ⟨funext fun l => ?_, fun _ hb => hx _ (h hb)⟩⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step S k D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := (Codec.word _).patch (Fin.castLEEmb (hn.trans hq))
    have hi : Function.Injective enc := Codec.patch_injective _
    let recd (x) := enc (A · x)
    refine ⟨fun x => Fin.cons (recd x) (H x), fun E hE x hx y hy => ?_⟩
    obtain ⟨j, hj⟩ := hy 0
    simp only [Fin.cons_zero] at hj
    have ha (t) (ht : t ∈ E j) : (A · t) = (A · x) := by
      funext a
      obtain ⟨i, hb⟩ := hx _ (hA a)
      obtain ⟨u, hu, hui⟩ := hE j i
      exact (congrFun (hi ((hj t ht).trans (hj u hu).symm)) a).trans (hb u hui)
    have h0 : recd x = y 0 := by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc (ha t ht)).symm.trans (hj t ht)
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH E hE x
      (by
        rintro _ (rfl|hb)
        · exact ⟨j, fun t ht => congrArg f (ha t ht)⟩
        · exact hx _ hb)
      (fun l => y l.succ) (fun l => by simpa using hy l.succ)
    refine ⟨?_, h⟩
    simp only [h0, he]
    exact Fin.cons_self_tail y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift {c : Codec σ} {R : σ → Prop} (h : Test w c.src k R)
    (hq : max 4 w ≤ q) (hne : Nonempty (c.idx ⊕ Fin k)) :
    ∃ H : σ → Script k q, ∀ x y,
      (JointPairs R (fun t => view c t (H t)) (view c x y) ↔ R x ∧ H x = y) := by
  classical
  have hd := h.bit
  obtain ⟨H, hH⟩ := helpers hq hd (c.idx ⊕ Fin k)
  refine ⟨H, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · let E (i) := {t | R t ∧ view c t (H t) i = view c x y i}
    have hE (i j) : (E i ∩ E j).Nonempty :=
      let ⟨t, ht, hi, hj⟩ := hp i j
      ⟨t, ⟨ht, hi⟩, ht, hj⟩
    obtain ⟨he, hs⟩ := hH E hE x (by
      rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
      · exact ⟨.inl i, fun _ ht => congrFun ht.2 ⟨0, by omega⟩⟩
      · exact hne.elim fun i => ⟨i, fun _ _ => rfl⟩)
      y (fun l => ⟨.inr l, fun _ ht => ht.2⟩)
    obtain ⟨i, hi⟩ := hs _ rfl
    obtain ⟨t, ht, _⟩ := hE i i
    exact ⟨(decide_eq_decide.mp (hi t ht)).mp ht.1, he⟩
  · rintro ⟨hx, rfl⟩
    exact JointPairs.of_mem hx
section
open Codec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  let _cf := c.finite
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  let _cf := c.finite
  (Finite.equivFin _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width, len_prod, len_word]
variable {c : Codec σ} {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_request (hn : width c k q ≤ n) {S : Signals α} {r : ℕ}
    {x : α → σ} {y : α → Script k q}
    (hx : c.Easy w S r x) (hy : (scriptCodec k q).Easy w S r y)
    (i : Fin (count c k)) :
    (word _).Easy w S r (fun a => request hn (x a) (y a) i) := by
  have h (j : _) : (word _).Easy w S r (fun a => view c (x a) (y a) j) := by
    cases j with
    | inl j => exact fun _ => hx j
    | inr j => exact hy.apply j
  unfold request
  exact Easy.patch (Easy.prod (.const _) ((h _).prod (h _))) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realize (hn : width c k q ≤ n) (hq : max 4 w ≤ q) (hk : 0 < k)
    {R : σ → Prop} (h : Test w c.src k R) :
    ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script k q),
      ∀ x y, ((∀ i, allow (request hn x y i) = true) ↔ R x ∧ H x = y) := by
  classical
  obtain ⟨H, hH⟩ := lift h hq ⟨.inr ⟨0, hk⟩⟩
  let allow (r) := decide (∃ (x : σ) (i : Fin (count c k)), R x ∧ request hn x (H x) i = r)
  refine ⟨allow, H, fun x y => ⟨fun ha => (hH x y).mp ?_, ?_⟩⟩
  · intro j l
    obtain ⟨i, hi⟩ := (pair c k).surjective (j, l)
    obtain ⟨t, i', ht, he⟩ := of_decide_eq_true (ha i)
    unfold request at he
    have hp := patch_injective _ he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, ht, by rwa [hi] at hp⟩
  · rintro ⟨hx, rfl⟩ i
    exact decide_eq_true ⟨x, i, hx, rfl⟩
end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source306
section Source307
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale) {w : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec, len_word]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi, len_word]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  exact (fast_fin _).mono (by exact ExplicitEstimates.estHostCodec45 s (h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by exact ExplicitEstimates.estHostCodec48 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by simp only [Nat.card_fin]; exact ExplicitEstimates.estHostCodec51 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by exact ExplicitEstimates.estHostCodec54 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source307
section Source308
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Weight := Signed 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev arity := s.B (10^600)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Notes := Fin (arity s) → Box s × Amt s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Data := Option s.Header × Payload s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev testBudget := s.B (10^700)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev arityGate := s.B 30000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Packet where
  body : Payload s
  script : Script s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finitePacket : Finite (Packet s) := (packetCodec s).finite_dom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev packetOrder : LinearOrder (Packet s) := (packetCodec s).order
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by exact ExplicitEstimates.estHostPacket109 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by exact ExplicitEstimates.estHostPacket113 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by exact ExplicitEstimates.estHostPacket116 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def requests := JointPairs.count (dataCodec s) (testBudget s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  exact ExplicitEstimates.estHostPacket122 s ((fast_data s 0).len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact ExplicitEstimates.estHostPacket128 s (requests_le s)
  exact ExplicitEstimates.estHostPacket129 s (h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def qh := (peak-gap/10) * s.T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Seat := Option (Pos (qh s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Plan := Seat s → Packet s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Plans := s.pid → Plan s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact ExplicitEstimates.estHostPacket152 s)
variable {s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def queue (v : Plans s) := flatten s _ (ordinary ∘ v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : let _ord := packetOrder s; Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    exact ExplicitEstimates.estHostPacket236 s (requests_le s)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt, postAt_zero]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl
section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem equal_counts {I : Type} [Fintype I] (P Q : I → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ u, P u ↔ Q u) :
    ((Finset.univ.filter P).card : ℤ) = ((Finset.univ.filter Q).card : ℤ) := by
  have he : Finset.univ.filter P = Finset.univ.filter Q := Finset.filter_congr (fun u _ => h u)
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp only [Reqs, Fintype.sum_prod_type]
    simp [post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    exact equal_counts _ _ (fun _ => Iff.rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  exact ExplicitEstimates.estHostPacket303 s (requests_le s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, ite_eq_right hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem admissible_iff :
    Admissible x i v ↔ (let _ord := packetOrder s; Monotone (queue v)) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩
variable {h : σ → s.Header} {u : σ → Plan s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      exact ExplicitEstimates.estHostPacket415 s)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end Source308
section Source309
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [ite_eq_left rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]
variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joinCables_flip_stub (p : s.pid) (i : Fin s.L) (j : Fin s.n) :
    (s.joinCables hp).flip (embedDart p (s.cableStub hp p (i,j))) =
      embedDart (s.neighbor p i) (s.cableStub hp (s.neighbor p i) (i,j.rev)) :=
  join_flip_stub G (s.cableStub hp) _ _ _ _ ⟨p,i,j⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joinCables_flip_other (p : s.pid) (d : Dart (V p))
    (hd : d ∉ Set.range (s.cableStub hp p)) :
    (s.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (s.cableStub hp) _ _ _ _ p d hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joinCables_preconn : (s.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(s.cableStub hp p (⟨0,s.L_pos⟩,⟨0,s.n_pos⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact s.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i,⟨0,s.n_pos⟩),rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem not_mem_cableStub_iff (p : s.pid) (d : Dart (V p)) :
    d ∉ Set.range (s.cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by
  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (s.L*s.n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem blocks_aux (l : List (List Plane)) (h : ∀ m ∈ l, m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = (l.map area).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem blocks {a m n : ℕ} (f : Fin (a + m*n) → Plane)
    (hz : ∀ t, t.val < a → f t = 0)
    (hs : ∀ i : Fin m, ∑ j : Fin n, (f (Fin.natAdd a (finProdFinEquiv (i,j)))).1 = 0) :
    area (List.ofFn f) =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f (Fin.natAdd a (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 :=
    funext fun i => hz _ i.isLt
  have pair (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      (⟨_,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate, smul_zero, zero_wedge, zero_add, add_zero]
  rw [(blocks_aux _ ?_).2, List.map_ofFn, List.sum_ofFn]
  · rfl
  · intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [List.sum_ofFn, Prod.fst_sum]
    exact hs i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem area_rev_neg {n : ℕ} (f g : Fin n → Plane)
    (h : ∀ j, g j.rev = -f j) :
    area (List.ofFn g) = -area (List.ofFn f) := by
  have he : (List.ofFn g).reverse = (List.ofFn f).map (-·) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_ofFn, ← h]
    congr 1
    ext
    simp [Fin.rev]
    omega
  rw [← neg_neg (area (List.ofFn g)), ← area_reverse, he, area_map_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joinCables_limited [∀ p, Finite (V p)] : (s.joinCables hp).Limited (s.N*s.L) := by
  let d (pi : s.pid × Fin s.L) (j : Fin s.n) :=
    embedDart (V := V) pi.1 (s.cableStub hp pi.1 (pi.2,j))
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by simp [pid,N])
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] Fin (s.N*s.L) → ℚ := {
    toFun := fun x k => ∑ j, x (d (e.symm k) j)
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  refine ⟨test, ?_⟩
  intro u hu hk
  let row p := u ∘ embedDart p
  let atTerm (p) (t) := row p ((hp p).root t, 0)
  let cableArea p i := area (List.ofFn fun j => u (d (p,i) j))
  have tested pi : ∑ j, (u (d pi j)).1 = 0 := by
    have : ∑ j, (u (d (e.symm (e pi)) j)).1 = 0 := congrFun hk (e pi)
    rwa [e.symm_apply_apply] at this
  have cancel p i : cableArea (s.neighbor p i) i = -cableArea p i := by
    apply area_rev_neg
    intro j
    convert hu.neg (d (p,i) j) (by simp) using 1
    simp [d,s.joinCables_flip_stub]
  have pre p t (ht : t.val < a) : atTerm p t = 0 := by
    let port := ((hp p).root t, (0 : Port))
    apply hu.zero (embedDart p port) (by simp)
    have other : port ∉ Set.range (s.cableStub hp p) := by
      refine (s.not_mem_cableStub_iff ..).mpr (fun _ t' h => ?_)
      have : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans h)
      exact this ▸ ht
    rw [s.joinCables_flip_other hp p port other]
    simp [port, Panel.flip_root]
  have panelArea p : totalArea (row p) = ∑ i, cableArea p i := by
    rw [(hp p).disk, List.map_ofFn]
    · exact blocks (atTerm p) (pre p) (fun i => tested (p,i))
    · constructor
      · exact fun v => hu.sum ⟨p,v⟩
      · intro port hm
        have other : port ∉ Set.range (s.cableStub hp p) := by
          rintro ⟨ij,rfl⟩
          exact hm (List.mem_ofFn.mpr ⟨s.cableTerm a ij.1 ij.2,rfl⟩)
        dsimp only [row,Function.comp_apply]
        rw [← s.joinCables_flip_other hp p port other]
        exact hu.neg _ (by simp)
  rw [totalArea_sigma]
  change ∑ p, totalArea (row p) = 0
  simp only [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let perm : Equiv.Perm s.pid := ⟨(s.neighbor · i),(s.neighbor · i),
    fun p => s.neighbor_neighbor p i, fun p => s.neighbor_neighbor p i⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv perm _ _ (fun p => (cancel p i).symm)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end Source309
section Source310
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev queueNet := let _ord := packetOrder s; sorter (s.L + qh s) (Packet s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Star := Dir s → State s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Site := s.Header × Star s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)
variable {s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Check (h : s.Header) (z : Star s) : Prop :=
  let _ord := packetOrder s
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev States (s : Scale) := s.pid → State s
section
variable (x : s.Input) (i : s.Pin)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let _ord := packetOrder s
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  let _fp := finitePacket s
  let _fs := (stateCodec s).finite_dom
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => ite_eq_left (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩
end
section
variable (s) (w : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := let _ord := packetOrder s; sorter_depth ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      exact ExplicitEstimates.estHostVerify126 s (queue_depth s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    exact ExplicitEstimates.estHostVerify131 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact ExplicitEstimates.estHostVerify134 s ((fast_state s 0).len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  let _ord := packetOrder s
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    exact ExplicitEstimates.estHostVerify150 s (sorter_depth (s.L + qh s) (Packet s)) ((fast_packet s w).len_le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by exact ExplicitEstimates.estHostVerify157 s)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dite_eq_right, dite_eq_right]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hot (s : Scale) : s.Cables := fun _ _ => true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, ite_eq_right (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, ite_eq_right e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      exact ExplicitEstimates.estHostVerify285 s (s.pin_len) (s.cables_len.le) ((s.fast_invocCodec (w := 0)).len_le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let _fs := (stateCodec s).finite_dom
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end Source310

end Port322
