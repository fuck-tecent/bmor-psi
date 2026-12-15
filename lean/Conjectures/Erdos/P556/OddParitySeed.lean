import Conjectures.Erdos.P556.OddCoreBridge
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- OrderFoundation
section
namespace Erdos556

def OrderBound (n : Nat) : Prop := RamseyCycle n (4 * n - 3)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem order_four : OrderBound 4 := Four.ramsey_four

end Erdos556
end

-- SixCore
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V]

structure Around (G : SimpleGraph V) [DecidableRel G.Adj] (U A B T : Finset V)
    (v : V) : Prop where
  center : v ∈ U
  near : A = N G U v
  far : B = U \ insert v A
  guard : Protected G A T
  free : NoSix G U

namespace Around
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U A B T : Finset V} {v : V}
    (s : Around G U A B T v)
include s

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem part : insert v A ⊆ U ∧ v ∉ A ∧ Disjoint (insert v A) B ∧ insert v A ∪ B = U := by
  have h : insert v A ⊆ U := insert_subset s.center (s.near ▸ filter_subset _ _)
  rw [s.far]
  exact ⟨h, by simp [s.near, N], disjoint_sdiff, union_sdiff_of_subset h⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cost :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + T.card + B.card + (H G A B).card + excess G A B := by
  have h : H G A B ⊆ B := filter_subset _ _
  have lo : ∑ y ∈ B \ H G A B, d G A y ≤ (B \ H G A B).card := by
    rw [← mul_one (B \ H G A B).card, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    exact Nat.le_of_lt_succ (lt_of_not_ge fun hd => hn (mem_filter.mpr ⟨hy, hd⟩))
  have hi : ∑ y ∈ H G A B, d G A y = 2 * (H G A B).card + excess G A B := by
    unfold excess
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => (Nat.add_sub_of_le (mem_filter.mp hy).2).symm
  have eq : ∑ x ∈ A, d G U x =
      A.card + ∑ x ∈ A, d G A x + ∑ y ∈ B, d G A y := by
    rw [← s.part.2.2.2, ← sum_cross G A B]
    conv => rhs; lhs; lhs; rw [← mul_one A.card, ← smul_eq_mul, ← sum_const]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have av : G.Adj x v := ((mem_filter.mp (s.near ▸ hx : x ∈ N G U v)).2).symm
    rw [d_union _ _ _ _ s.part.2.2.1]
    simp [d, N, filter_insert, av, s.part.2.1, Nat.add_comm]
  have := card_sdiff_add_card_eq_card h
  have := sum_sdiff (f := d G A) h
  have := s.guard.2.1
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fromA {x : V} (hx : x ∈ A) : x ∈ U ∧ G.Adj v x :=
  mem_filter.mp (s.near ▸ hx : x ∈ N G U v)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fromB {r : V} (hr : r ∈ B) :
    r ∈ U ∧ r ≠ v ∧ ∀ x ∈ A, r ≠ x := by
  rw [s.far] at hr
  obtain ⟨hu, h⟩ := mem_sdiff.mp hr
  exact ⟨hu, fun e => h (mem_insert.mpr (.inl e)),
    fun x hx e => h (mem_insert.mpr (.inr (e ▸ hx)))⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem avoid {r : V} (hr : r ∈ H G A B) : N G A r ⊆ A \ T := by
  obtain ⟨rb, two⟩ := mem_filter.mp hr
  obtain ⟨ru, rv, ra⟩ := s.fromB rb
  intro x hx
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨xa, fun xt => ?_⟩
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A r) two x
  obtain ⟨ya, ry⟩ := mem_filter.mp hy
  obtain ⟨a, ha, b, hb, nd, xa', ab⟩ := s.guard.2.2.2.2 x xt y ya yx.symm
  obtain ⟨au, va⟩ := s.fromA ha
  obtain ⟨bu, vb⟩ := s.fromA hb
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨xy, xaa, xb⟩, ⟨ya', yb⟩, ab'⟩ := nd
  rcases ab with ab | yb'
  · refine s.free v s.center y yu r ru x xu a au b bu ?_ vy ry.symm rx xa' ab vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, yx, ry.ne.symm, ya', yb,
      ra _ ha, ra _ hb, rx.ne, xaa, xb, ab']
  · refine s.free v s.center a au x xu r ru y yu b bu ?_ va xa'.symm rx.symm ry yb' vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, (Ne.symm xaa), (ra _ ha).symm,
      (Ne.symm ya'), ab', rx.ne.symm, xy, xb, ry.ne, ra _ hb, yb]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem separate {r q : V} (hr : r ∈ H G A B) (hq : q ∈ H G A B)
    (rq : r ≠ q) (three : 2 < d G A r) : Disjoint (N G A r) (N G A q) := by
  obtain ⟨ru, rv, ra⟩ := s.fromB (mem_filter.mp hr).1
  obtain ⟨qu, qv, qa⟩ := s.fromB (mem_filter.mp hq).1
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  have qx := (mem_filter.mp hx').2
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A q) (mem_filter.mp hq).2 x
  obtain ⟨ya, qy⟩ := mem_filter.mp hy
  obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y}) (t := N G A r) (card_le_two.trans_lt three)
  obtain ⟨za, rz⟩ := mem_filter.mp hz
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  obtain ⟨zu, vz⟩ := s.fromA za
  refine s.free v s.center z zu r ru x xu q qu y yu ?_ vz rz.symm rx qx.symm qy vy.symm
  simp [vz.ne, vx.ne, vy.ne, rv.symm, qv.symm, rz.ne.symm, hn.1, (qa _ za).symm,
    hn.2, rx.ne, rq, ra _ ya, qx.ne.symm, yx.symm, qy.ne]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem spend (S : Finset V) (hs : S ⊆ H G A B) (ne : S.Nonempty) :
    2 + ∑ r ∈ S, (d G A r - 2) ≤ (S.biUnion (N G A)).card := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases pos : ∃ r ∈ S, 2 < d G A r
    · obtain ⟨r, hr, rd⟩ := pos
      have sub := (erase_subset r S).trans hs
      have dis : Disjoint (N G A r) ((S.erase r).biUnion (N G A)) := by
        rw [disjoint_biUnion_right]
        exact fun q hq => s.separate (hs hr) (sub hq) (mem_erase.mp hq).1.symm rd
      have hu : S.biUnion (N G A) = N G A r ∪ (S.erase r).biUnion (N G A) := by
        rw [← biUnion_insert, insert_erase hr]
      rw [hu, card_union_of_disjoint dis, ← add_sum_erase _ _ hr]
      change _ ≤ d G A r + _
      by_cases rem : (S.erase r).Nonempty
      · have := ih _ (erase_ssubset hr) sub rem
        omega
      · rw [not_nonempty_iff_eq_empty.mp rem, sum_empty]
        omega
    · obtain ⟨r, hr⟩ := ne
      have h0 : ∑ q ∈ S, (d G A q - 2) = 0 :=
        sum_eq_zero fun q hq => Nat.sub_eq_zero_of_le (le_of_not_gt fun h => pos ⟨q,hq,h⟩)
      rw [h0, add_zero]
      exact (mem_filter.mp (hs hr)).2.trans (card_le_card (subset_biUnion_of_mem _ hr))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oneCap (h : (H G A B).card = 1) : 2 + excess G A B + T.card ≤ A.card := by
  have hs := s.spend (H G A B) (Subset.refl _) (card_pos.mp (by omega))
  have sub : (H G A B).biUnion (N G A) ⊆ A \ T :=
    biUnion_subset_iff_forall_subset.mpr fun _ hr => s.avoid hr
  exact (Nat.add_le_add_right (hs.trans (card_le_card sub)) _).trans_eq
    (card_sdiff_add_card_eq_card s.guard.1)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem manyCap (h : 2 ≤ (H G A B).card) (p : 0 < excess G A B) :
    4 + excess G A B + T.card ≤ A.card := by
  obtain ⟨r,hr,rd⟩ : ∃ r ∈ H G A B, 2 < d G A r := by
    by_contra hn
    exact p.ne' (sum_eq_zero fun q hq =>
      Nat.sub_eq_zero_of_le (le_of_not_gt fun hd => hn ⟨q,hq,hd⟩))
  let S := (H G A B).erase r
  have sub : S ⊆ H G A B := erase_subset _ _
  have hs := s.spend S sub (card_pos.mp (by unfold S; rw [card_erase_of_mem hr]; omega))
  have dis : Disjoint (N G A r) (S.biUnion (N G A)) := by
    rw [disjoint_biUnion_right]
    exact fun q hq => s.separate hr (sub hq) (mem_erase.mp hq).1.symm rd
  have inc : N G A r ∪ S.biUnion (N G A) ⊆ A \ T :=
    union_subset (s.avoid hr) (biUnion_subset_iff_forall_subset.mpr fun _ hq => s.avoid (sub hq))
  have le := card_le_card inc
  rw [card_union_of_disjoint dis] at le
  change d G A r + _ ≤ _ at le
  have := card_sdiff_add_card_eq_card s.guard.1
  unfold excess
  rw [← add_sum_erase _ _ hr]
  unfold S at *
  omega

end Around
end Erdos556.Six
end

-- P5
section
namespace Erdos556.Six
open Finset

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}

private def Square (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, [x,a,b,c].Nodup ∧
    G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c x

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem Square.lift {R : Finset V} {x : V} (h : Square G R x) (sub : R ⊆ A) :
    Square G A x := by
  obtain ⟨a,ha,b,hb,c,hc,edges⟩ := h
  exact ⟨a,sub ha,b,sub hb,c,sub hc,edges⟩

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem NoFive.restrict {R : Finset V} (h : NoFive G A) (sub : R ⊆ A) : NoFive G R :=
  fun a ha b hb c hc d hd e he => h a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he)

variable [DecidableEq V]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem closed {x : V} (free : NoFive G A) (hx : x ∈ A) (sq : Square G A x) :
    (∀ y ∈ N G A x, Square G A y) ∧ d G A x ≤ 3 := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have sub : N G A x ⊆ {a,b,c} := by
    intro y hy
    obtain ⟨hy, xy⟩ := mem_filter.mp hy
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    refine free y hy x hx a ha b hb c hc (List.nodup_cons.mpr ⟨?_,nd⟩) xy.symm xa ab bc
    simp [xy.ne.symm, hn.1, hn.2.1, hn.2.2]
  refine ⟨?_, (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two _))⟩
  intro y hy
  have hy' := sub hy
  simp only [mem_insert, mem_singleton] at hy'
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  rcases hy' with rfl | rfl | rfl
  · exact ⟨b,hb,c,hc,x,hx,by simp [ab.ne,ac,xa.ne.symm,bc.ne,xb.symm,cx.ne],
      ab,bc,cx,xa⟩
  · exact ⟨c,hc,x,hx,a,ha,by simp [bc.ne,xb.symm,ab.ne.symm,cx.ne,ac.symm,xa.ne],
      bc,cx,xa,ab⟩
  · exact ⟨x,hx,a,ha,b,hb,by simp [cx.ne,ac.symm,bc.ne.symm,xa.ne,xb,ab.ne],
      cx,xa,ab,bc⟩

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem guard_pair {x y : V} (sq : Square G A x) (xy : x ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b) := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  by_cases ya : y = a
  · subst y
    exact ⟨c,hc,b,hb,by simp [xa.ne, cx.ne.symm, xb, ac, ab.ne, bc.ne.symm],
      cx.symm, .inl bc.symm⟩
  by_cases yb : y = b
  · subst y
    exact ⟨a,ha,c,hc,by simp [xb,xa.ne,cx.ne.symm,ab.ne.symm,bc.ne,ac],xa,.inr bc⟩
  exact ⟨a,ha,b,hb,by simp [xy,xa.ne,xb,ya,yb,ab.ne],xa,.inl ab⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lowCore (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x)
    (lo : ∀ x ∈ A, 2 ≤ d G A x) (x : V) (hx : x ∈ A) : d G A x ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha⟩ := (card_pos (s := N G A x)).mp (by exact lt_trans (by decide : 0 < 2) big)
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨b,hb,bx⟩ := exists_mem_ne (s := N G A a) (lo a ha) x
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := N G A x) (card_le_two.trans_lt big)
  obtain ⟨hc,xc⟩ := mem_filter.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hn
  have nb : ¬ G.Adj b c := fun bc => none x hx ⟨a,ha,b,hb,c,hc,
    by simp [xa.ne,bx.symm,xc.ne,ab.ne,Ne.symm hn.1,Ne.symm hn.2],xa,ab,bc,xc.symm⟩
  have xb : G.Adj x b := by
    obtain ⟨z,hz,za⟩ := exists_mem_ne (s := N G A b) (lo b hb) a
    obtain ⟨hz,bz⟩ := mem_filter.mp hz
    by_cases zx : z = x
    · exact zx ▸ bz.symm
    have zc : z ≠ c := fun e => nb (e ▸ bz)
    exact False.elim (free z hz b hb a ha x hx c hc
      (by simp [bz.ne.symm,za,zx,zc,ab.ne.symm,bx,Ne.symm hn.2,xa.ne.symm,Ne.symm hn.1,xc.ne])
      bz.symm ab.symm xa.symm xc)
  obtain ⟨z,hz,zx⟩ := exists_mem_ne (s := N G A c) (lo c hc) x
  obtain ⟨hz,cz⟩ := mem_filter.mp hz
  by_cases za : z = a
  · subst z
    exact none x hx ⟨b,hb,a,ha,c,hc,
      by simp [xb.ne,xa.ne,xc.ne,ab.ne.symm,Ne.symm hn.2,Ne.symm hn.1],xb,ab.symm,cz.symm,xc.symm⟩
  have zb : z ≠ b := fun e => nb (e ▸ cz.symm)
  exact free z hz c hc x hx a ha b hb
    (by simp [cz.ne.symm,zx,za,zb,xc.ne.symm,hn.1,hn.2,xa.ne,xb.ne,ab.ne])
    cz.symm xc.symm xa ab

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem forestCost (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x) :
    ∑ x ∈ A, d G A x ≤ 2 * A.card := by
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases lo : ∀ x ∈ A, 2 ≤ d G A x
    · rw [mul_comm, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (lowCore free none lo)
    push Not at lo
    obtain ⟨x,hx,small⟩ := lo
    have sub : ({x} : Finset V) ⊆ A := singleton_subset_iff.mpr hx
    have cut := degrees_cut G A _ sub
    have css := card_sdiff_add_card_eq_card sub
    have ss : A \ {x} ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (mem_singleton_self x)
    have cost := ih _ ss (free.restrict ss.1) fun y hy sq => none y (ss.1 hy) (sq.lift ss.1)
    have eq := d_cut G A _ x sub
    have iso : d G {x} x = 0 := by simp [d,N]
    rw [sum_singleton, sum_singleton] at cut
    rw [card_singleton] at css
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem p5_bound (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (free : NoFive G A) : ∃ T, Protected G A T := by
  classical
  let T := A.filter (Square G A)
  have sub : T ⊆ A := filter_subset _ _
  have enclosed : ∀ x ∈ T, N G A x ⊆ T := by
    intro x hx y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
      (closed free (sub hx) (mem_filter.mp hx).2).1 y hy⟩
  have bound : ∀ x ∈ T, d G A x ≤ 3 := fun _ hx =>
    (closed free (sub hx) (mem_filter.mp hx).2).2
  refine ⟨T,sub,?_,enclosed,bound,fun _ hx _ _ h => guard_pair (mem_filter.mp hx).2 h⟩
  have cost := forestCost (free.restrict (show A \ T ⊆ A from sdiff_subset)) (by
    intro x hx sq
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, sq.lift sdiff_subset⟩))
  have zero : ∑ x ∈ T, d G (A \ T) x = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    exact (mem_sdiff.mp hy).2 (enclosed x hx (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,xy⟩))
  have le : ∑ x ∈ T, d G T x ≤ T.card * 3 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have h := bound x hx
    rw [d_cut G A T x sub] at h
    omega
  have := card_sdiff_add_card_eq_card sub
  rw [degrees_cut _ _ _ sub,zero]
  omega

end Erdos556.Six
end

-- OddParitySeed
section
namespace Erdos556.Repair

variable {m k d : Nat} {c : Coloring m} {b r g : Color} {f : Nat → Vertex m}
variable {S A B : List (Vertex m)}

structure EvenRing (c : Coloring m) (b : Color) (k : Nat)
    (f : Nat → Vertex m) : Prop where
  inj : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → f i = f j → i = j
  step : ∀ i, i ≤ 2*k → c.color (f i) (f (i+1)) = b
  wrap : c.color (f (2*k+1)) (f 0) = b

namespace EvenRing

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shorten (h : EvenRing c b k f)
    (p : Nat → Nat) (hp : ∀ i, i ≤ 2*k → p i ≤ 2*k+1)
    (hin : ∀ i j, i ≤ 2*k → j ≤ 2*k → p i = p j → i = j)
    (step : ∀ i, i < 2*k → c.color (f (p i)) (f (p (i+1))) = r)
    (wrap : c.color (f (p (2*k))) (f (p 0)) = r) : HasMonoCycle c (2*k+1) := by
  refine ⟨fun i => f (p i.val),r,fun i j e =>
    Fin.ext (hin i j (by omega) (by omega)
      (h.inj _ _ (hp i (by omega)) (hp j (by omega)) e)),?_⟩
  intro i
  change c.color (f (p i.val)) (f (p (next i).val)) = r
  by_cases t : i.val < 2*k
  · rw [next_val_of_lt (by omega)]
    exact step _ t
  · rw [next_val_of_last (by omega),show i.val = 2*k by omega]
    exact wrap

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem forcedChord (h : EvenRing c b k f)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (lo : 2 ≤ d) (hi : d ≤ 2*k)
    (edge : c.color (f 0) (f d) = b) :
    c.color (f 2) (f (d+1)) ≠ b := by
  intro bad
  let p := fun i : Nat => if i+1 < d then i+2 else
    if i+1 = d then 0 else 2*k+1+d-i
  apply avoid
  refine h.shorten (r := b) p ?_ ?_ ?_ ?_
  · intro i hi
    unfold p
    split_ifs <;> omega
  · intro i j hi hj he
    unfold p at he
    split_ifs at he <;> omega
  · intro i hi'
    by_cases a : i+2 < d
    · simp only [p,if_pos a,if_pos (show i+1 < d by omega)]
      exact h.step (i+2) (by omega)
    by_cases q : i+2 = d
    · simp only [p,if_pos (show i+1 < d by omega),if_neg a,q]
      exact (c.symmetric _ _).trans edge
    by_cases e : i+1 = d
    · simp only [p,if_neg (show ¬ i+1 < d by omega),if_pos e,if_neg a,if_neg q,
        show 2*k+1+d-(i+1) = 2*k+1 by omega]
      exact (c.symmetric _ _).trans h.wrap
    simp only [p,if_neg (show ¬ i+1 < d by omega),if_neg e,if_neg a,if_neg q]
    rw [c.symmetric,show 2*k+1+d-i = (2*k+1+d-(i+1))+1 by omega]
    exact h.step _ (by omega)
  · have first : p 0 = 2 := by simp [p,show 1 < d by omega]
    have last : p (2*k) = d+1 := by unfold p; split_ifs <;> omega
    rw [first,last,c.symmetric]
    exact bad

private def rot (k a i : Nat) : Nat :=
  if a+i ≤ 2*k+1 then a+i else a+i-(2*k+2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rotBound {a i : Nat} (ha : a ≤ 2*k+1) (hi : i ≤ 2*k+1) :
    rot k a i ≤ 2*k+1 := by unfold rot; split <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rotate (h : EvenRing c b k f) {a : Nat} (ha : a ≤ 2*k+1) :
    EvenRing c b k (fun i => f (rot k a i)) := by
  constructor
  · intro i j hi hj he
    have t := h.inj _ _ (rotBound ha hi) (rotBound ha hj) he
    unfold rot at t
    split_ifs at t <;> omega
  · intro i hi
    by_cases p : a+i = 2*k+1
    · have x : rot k a i = 2*k+1 := by unfold rot; split <;> omega
      have y : rot k a (i+1) = 0 := by unfold rot; split <;> omega
      rw [x,y]
      exact h.wrap
    have e : rot k a (i+1) = rot k a i + 1 := by unfold rot; split_ifs <;> omega
    rw [e]
    exact h.step _ (by unfold rot; split <;> omega)
  · by_cases a0 : a = 0
    · simpa [rot,a0] using h.wrap
    have e : rot k a 0 = rot k a (2*k+1) + 1 := by unfold rot; split_ifs <;> omega
    rw [e]
    exact h.step _ (by unfold rot; split <;> omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem flip (h : EvenRing c b k f) :
    EvenRing c b k (fun i => f (if i = 0 then 0 else 2*k+2-i)) := by
  constructor
  · intro i j hi hj he
    have e := h.inj _ _ (by split <;> omega) (by split <;> omega) he
    split_ifs at e <;> omega
  · intro i hi
    by_cases e : i = 0
    · simp only [e,if_neg (by decide : ¬0+1=0),
        show 2*k+2-(0+1) = 2*k+1 by omega]
      exact (c.symmetric _ _).trans h.wrap
    rw [if_neg e,if_neg (by omega : i+1 ≠ 0),c.symmetric,
      show 2*k+2-i = 2*k+2-(i+1)+1 by omega]
    exact h.step _ (by omega)
  · simp only [if_neg (by omega : 2*k+1 ≠ 0),
      show 2*k+2-(2*k+1) = 1 by omega]
    exact (c.symmetric _ _).trans (h.step 0 (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem skip (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) {i : Nat} (hi : i ≤ 2*k+1) :
    c.color (f i) (f (rot k i 2)) ≠ b := by
  have hd := h.rotate hi
  intro bad
  have e : rot k i 0 = i := by simp [rot,hi]
  exact hd.forcedChord avoid (show 2 ≤ 2 from le_rfl) (by omega)
    (by rw [e]; exact bad) (hd.step 2 (by omega))

private def oddRun (k d i : Nat) : Nat :=
  if 2*i < d then d-1-2*i else 2*k+1+d-2*i

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem oddBounds (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d % 2 = 0)
    {i : Nat} (a : i ≤ k) :
    oddRun k d i ≤ 2*k+1 ∧ oddRun k d i % 2 = 1 := by
  unfold oddRun
  split <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem oddStep (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d % 2 = 0)
    {i : Nat} (a : i < k) :
    rot k (oddRun k d (i+1)) 2 = oddRun k d i := by
  unfold rot oddRun
  split_ifs <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem originParity (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b)
    (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d % 2 = 0) :
    c.color (f 0) (f d) = r := by
  rcases dual 0 d (by omega) (by omega) (by omega) with e|e
  · exact e
  have last := (dual 2 (d+1) (by omega) (by omega) (by omega)).resolve_right
    (h.forcedChord avoid lo hi e)
  have first : c.color (f (2*k)) (f (d-1)) = r := by
    have t := h.flip.forcedChord avoid (d := 2*k+2-d) (by omega) (by omega) (by
      simpa only [if_true, if_neg (show 2*k+2-d ≠ 0 by omega),
        show 2*k+2-(2*k+2-d) = d by omega] using e)
    apply (dual _ _ (by omega) (by omega) (by omega)).resolve_right
    simpa only [if_neg (by decide : 2 ≠ 0), if_neg (by omega : 2*k+2-d+1 ≠ 0),
      show 2*k+2-2 = 2*k by omega,show 2*k+2-(2*k+2-d+1) = d-1 by omega] using t
  let p := fun i : Nat => if i < k then 2*i+2 else oddRun k d (i-k)
  apply False.elim
  apply avoid
  refine h.shorten (r := r) p ?_ ?_ ?_ ?_
  · intro i hi
    unfold p
    split
    · omega
    · exact (oddBounds lo (by omega) even (by omega : i-k ≤ k)).1
  · intro i j ti tj he
    have ai := oddBounds lo hi even (by omega : i-k ≤ k)
    have aj := oddBounds lo hi even (by omega : j-k ≤ k)
    unfold p at he
    split_ifs at he
    · omega
    · omega
    · omega
    · unfold oddRun at he
      split_ifs at he <;> omega
  · intro i ti
    by_cases e1 : i+1 < k
    · have eq : p (i+1) = rot k (p i) 2 := by unfold p rot; split_ifs <;> omega
      have bound : p i ≤ 2*k+1 := by unfold p; rw [if_pos (by omega : i < k)]; omega
      apply (dual _ _ bound (by unfold p; rw [if_pos e1]; omega)
        (by unfold p; rw [if_pos e1,if_pos (by omega : i < k)]; omega)).resolve_right
      rw [eq]
      exact h.skip hk avoid bound
    by_cases e2 : i+1 = k
    · have a : p i = 2*k := by unfold p; rw [if_pos (by omega : i < k)]; omega
      have z : p (i+1) = d-1 := by unfold p oddRun; split_ifs <;> omega
      rw [a,z]
      exact first
    have a : p i = oddRun k d (i-k) := by unfold p; rw [if_neg (by omega : ¬i < k)]
    have z : p (i+1) = oddRun k d (i-k+1) := by
      unfold p
      rw [if_neg e1,show i+1-k = i-k+1 by omega]
    have pi := (oddBounds lo hi even (by omega : i-k ≤ k)).1
    have qi := (oddBounds lo hi even (by omega : i-k+1 ≤ k)).1
    rw [a,z,c.symmetric]
    apply (dual _ _ qi pi (by unfold oddRun; split_ifs <;> omega)).resolve_right
    have t := h.skip hk avoid qi
    rw [oddStep lo hi even (by omega : i-k < k)] at t
    exact t
  · have a : p 0 = 2 := by unfold p; rw [if_pos (by omega : 0 < k)]
    have z : p (2*k) = d+1 := by unfold p oddRun; split_ifs <;> omega
    rw [a,z,c.symmetric]
    exact last

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem parity (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b)
    {i j : Nat} (hi : i ≤ 2*k+1) (hj : j ≤ 2*k+1)
    (ne : i ≠ j) (same : i % 2 = j % 2) : c.color (f i) (f j) = r := by
  let d := if i < j then j-i else 2*k+2+j-i
  have e : rot k i d = j := by unfold rot d; split_ifs <;> omega
  have z : rot k i 0 = i := by simp [rot,hi]
  have a : 2 ≤ d := by unfold d; split <;> omega
  have t : d ≤ 2*k := by unfold d; split <;> omega
  have ev : d % 2 = 0 := by unfold d; split <;> omega
  have rd : ∀ u v, u ≤ 2*k+1 → v ≤ 2*k+1 → u ≠ v →
      c.color (f (rot k i u)) (f (rot k i v)) = r ∨
      c.color (f (rot k i u)) (f (rot k i v)) = b := by
    intro u v hu hv uv
    exact dual _ _ (rotBound hi hu) (rotBound hi hv)
      (by unfold rot; split_ifs <;> omega)
  have p := (h.rotate hi).originParity hk avoid rd a t ev
  rw [e,z] at p
  exact p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem parts (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (sub : ∀ i, i ≤ 2*k+1 → f i ∈ S)
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b) :
    ∃ A B : List (Vertex m), (A ++ B).Nodup ∧ (A ++ B) ⊆ S ∧
      A.length = k+1 ∧ B.length = k+1 ∧ Clique c r A ∧ Clique c r B := by
  let L := fun a : Nat => (List.range (k+1)).map (fun i => f (2*i+a))
  have d (a : Nat) (ha : a ≤ 1) : (L a).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have t := h.inj (2*i+a) (2*j+a) (by omega) (by omega) e
    omega
  have s (a : Nat) (ha : a ≤ 1) : L a ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    exact sub _ (by omega)
  have cl (a : Nat) (ha : a ≤ 1) : Clique c r (L a) := by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hi hj
    exact h.parity hk avoid dual (by omega) (by omega)
      (fun e => ne (congrArg f e)) (by omega)
  refine ⟨L 0,L 1,List.nodup_append.mpr ⟨d 0 (by decide),d 1 (by decide),?_⟩,
    List.append_subset.mpr ⟨s 0 (by decide),s 1 (by decide)⟩,by simp [L],by simp [L],
    cl 0 (by decide),cl 1 (by decide)⟩
  intro x hx y hy eq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at hi hj
  have t := h.inj (2*i+0) (2*j+1) (by omega) (by omega) eq
  omega

end EvenRing

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem seedOfStar (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b)
    (nd : (A ++ B).Nodup) (sub : (A ++ B) ⊆ S)
    (a : A.length = k+1) (z : B.length = k+1)
    (ca : Clique c r A) (cb : Clique c r B)
    {u : Vertex m} (hu : u ∈ A)
    (star : ∀ i ∈ A, ∀ j ∈ B, c.color i j = r → i = u) :
    Seed c g k S := by
  have p := List.perm_cons_erase hu
  have q : (A ++ B).Perm (u :: (A.erase u ++ B)) := p.append_right B
  refine ⟨r,b,u,A.erase u,B,rg,bg,rb,q.nodup nd,
    fun _ h => sub (q.mem_iff.mpr h),by rw [List.length_erase_of_mem hu,a]; omega,z,
    fun i hi j hj => ca i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj),cb,?_⟩
  intro i hi j hj
  have ia := List.mem_of_mem_erase hi
  have d := List.nodup_append.mp nd
  exact (dual i (sub (List.mem_append_left _ ia)) j (sub (List.mem_append_right _ hj))
    (d.2.2 i ia j hj)).resolve_left (fun e =>
      d.1.not_mem_erase ((star i ia j hj e) ▸ hi))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seedOfCliques (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b)
    (nd : (A ++ B).Nodup) (sub : (A ++ B) ⊆ S)
    (a : A.length = k+1) (z : B.length = k+1)
    (ca : Clique c r A) (cb : Clique c r B) :
    Seed c g k S := by
  obtain ⟨da,db,sep⟩ := List.nodup_append.mp nd
  have meet : ∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ B, ∀ t ∈ B,
      c.color x w = r → c.color y t = r → x = y ∨ w = t := by
    intro x hx y hy w hw t ht e e'
    by_contra! bad
    exact avoid (independentCrossings hk da db (by omega) (by omega)
      (List.Subset.refl _) (List.Subset.refl _) sep ca cb
      hx hy hw ht bad.1 bad.2 e e')
  rcases crossingStar (by omega) meet with ⟨u,hu,h⟩|⟨u,hu,h⟩
  · exact seedOfStar rg bg rb dual nd sub a z ca cb hu h
  · have p : (A ++ B).Perm (B ++ A) := List.perm_append_comm
    exact seedOfStar rg bg rb dual (p.nodup nd) (fun _ h => sub (p.mem_iff.mpr h))
      z a cb ca hu (fun i hi j hj e => h j hj i hi ((c.symmetric _ _).trans e))

def EvenSideCycle (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) : Prop :=
  ∃ (b : Color) (f : Fin (2*k+2) → Vertex m),
    b ≠ g ∧ Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i, c.color (f i) (f (next i)) = b

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seedOfEven (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (cycle : EvenSideCycle c g k S) :
    Seed c g k S := by
  obtain ⟨b,v,bg,inj,sub,blue⟩ := cycle
  have third : ∀ b g : Color, b ≠ g → ∃ r : Color,
      r ≠ g ∧ r ≠ b ∧ ∀ e : Color, e ≠ g → e = r ∨ e = b := by decide
  obtain ⟨r,rg,rb,palette⟩ := third b g bg
  have dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b :=
    fun i hi j hj ne => palette _ (free i hi j hj ne)
  let f : Nat → Vertex m := fun i => if h : i < 2*k+2 then v ⟨i,h⟩ else v ⟨0,by omega⟩
  have atI (i : Nat) (hi : i ≤ 2*k+1) : f i = v ⟨i,by omega⟩ :=
    dif_pos (by omega)
  have ring : EvenRing c b k f := by
    constructor
    · intro i j hi hj e
      rw [atI i hi,atI j hj] at e
      exact congrArg Fin.val (inj e)
    · intro i hi
      rw [atI _ (by omega),atI _ (by omega)]
      have h : next (⟨i,by omega⟩ : Fin (2*k+2)) = ⟨i+1,by omega⟩ :=
        Fin.ext (next_val_of_lt (by change i+1 < 2*k+2; omega))
      rw [← h]
      exact blue _
    · rw [atI _ (by omega),atI _ (by omega)]
      have h : next (⟨2*k+1,by omega⟩ : Fin (2*k+2)) = ⟨0,by omega⟩ :=
        Fin.ext (next_val_of_last (by simp))
      rw [← h]
      exact blue _
  have s : ∀ i, i ≤ 2*k+1 → f i ∈ S := fun i hi => by rw [atI _ hi]; exact sub _
  obtain ⟨A,B,d,t,a,z,ca,cb⟩ := ring.parts (r := r) (by omega) avoid s
    (fun i j hi hj ne => dual _ (s _ hi) _ (s _ hj)
      (fun e => ne (ring.inj i j hi hj e)))
  exact seedOfCliques hk avoid rg bg rb dual d t a z ca cb

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sideLawOfEven (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (aux : ∀ U : List (Vertex m), U.Nodup → Free c g U →
      U.length = 3*k+2 → EvenSideCycle c g k U) :
    SideLaw c g k := by
  apply sideLawOfSeed hk avoid
  intro S nd free lo _
  let U := S.take (3*k+2)
  have d : U.Nodup := nd.sublist (List.take_sublist _ _)
  have s : U ⊆ S := List.take_subset _ _
  have len : U.length = 3*k+2 := by simp only [U,List.length_take]; omega
  obtain ⟨b,v,bg,inj,sub,blue⟩ := aux U d
    (fun i hi j hj => free i (s hi) j (s hj)) len
  exact seedOfEven hk avoid free ⟨b,v,bg,inj,fun i => s (sub i),blue⟩

end Erdos556.Repair
end
