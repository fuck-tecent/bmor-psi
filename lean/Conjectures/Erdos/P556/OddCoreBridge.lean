import Conjectures.Erdos.P556.OddFamilies
import Conjectures.Erdos.P556.OddProfile
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- Four
section
namespace Erdos556.Four

open Finset SimpleGraph

private abbrev V := Vertex 13

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem square {c : Coloring 13} {k : Color} {x y a b : V}
    (hxy : x ≠ y) (hab : a ≠ b)
    (hax : (c.colourGraph k).Adj a x) (hay : (c.colourGraph k).Adj a y)
    (hbx : (c.colourGraph k).Adj b x) (hby : (c.colourGraph k).Adj b y) :
    HasMonoCycle c 4 := by
  let f : Fin 4 → V := fun i =>
    if i = 0 then x else if i = 1 then a else if i = 2 then y else b
  refine ⟨f, k, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    simp [f, hxy, hab, hax.ne, hay.ne, hbx.ne, hby.ne,
      Ne.symm hxy, Ne.symm hab, hax.ne.symm, hay.ne.symm, hbx.ne.symm, hby.ne.symm]
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ]
    exact ⟨hax.symm.2, hay.2, hby.symm.2, hbx.2, fun i => i.elim0⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def edge (x y : V) : Nat := if G.Adj x y then 1 else 0

private def common (x y : V) : Nat := ∑ a, edge G a x * edge G a y

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem row_sum (x : V) : ∑ y, edge G x y = G.degree x := by
  unfold edge
  rw [← card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem common_le_one {c : Coloring 13} (h : ¬HasMonoCycle c 4)
    (k : Color) {x y : V} (hxy : x ≠ y) : common (c.colourGraph k) x y ≤ 1 := by
  unfold common edge
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [← card_filter, card_le_one]
  intro a ha b hb
  obtain ⟨hax, hay⟩ := (mem_filter.mp ha).2
  obtain ⟨hbx, hby⟩ := (mem_filter.mp hb).2
  by_contra hab
  exact h (square hxy hab hax hay hbx hby)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem common_diag (x : V) : common G x x = G.degree x := by
  rw [← row_sum]
  apply sum_congr rfl
  intro a _
  simp [edge, G.adj_comm (v := a)]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem total_common :
    (∑ x, ∑ y, common G x y) = ∑ a, G.degree a * G.degree a := by
  unfold common
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  simp_rw [← mul_sum, row_sum]
  rw [sum_comm]
  simp_rw [← sum_mul, row_sum]

private def cap (x y : V) : Nat := if x = y then G.degree x else 1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem total_cap :
    (∑ x, ∑ y, cap G x y) = 2 * G.edgeFinset.card + 156 := by
  have row (x : V) : (∑ y, cap G x y) = G.degree x + 12 := by
    have h (y : V) : cap G x y + (if x = y then 1 else 0) =
        (if x = y then G.degree x else 0) + 1 := by
      by_cases he : x = y <;> simp [cap, he]
    have hs := sum_congr (s₁ := univ) rfl (fun y _ => h y)
    rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  simp_rw [row]
  rw [sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  simp [V, Vertex]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem tangent (d : Nat) : 8 * d ≤ d * d + 16 := by
  by_cases h : 4 ≤ d
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_mul, Nat.mul_add t]
    omega
  · have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem saturated (he : 25 < G.edgeFinset.card)
    (h : ∀ x y, x ≠ y → common G x y ≤ 1) :
    G.edgeFinset.card = 26 ∧ ∀ x y, x ≠ y → common G x y = 1 := by
  have hpt (x y : V) : common G x y ≤ cap G x y := by
    by_cases hxy : x = y
    · subst y
      simp [cap, common_diag]
    · simpa [cap, hxy] using h x y hxy
  have hr (x : V) (_ : x ∈ univ) : (∑ y, common G x y) ≤ ∑ y, cap G x y :=
    sum_le_sum (fun y _ => hpt x y)
  have hu := sum_le_sum hr
  have hl : (∑ x, 8 * G.degree x) ≤ ∑ x, (G.degree x * G.degree x + 16) :=
    sum_le_sum (fun x _ => tangent (G.degree x))
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib,
    ← total_common, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hl
  have hc := total_cap G
  have ht : (∑ x, ∑ y, common G x y) = ∑ x, ∑ y, cap G x y := by omega
  refine ⟨by omega, ?_⟩
  intro x y hxy
  have hx := (sum_eq_sum_iff_of_le hr).mp ht x (mem_univ x)
  have hxy' := (sum_eq_sum_iff_of_le (fun y _ => hpt x y)).mp hx y (mem_univ y)
  simpa [cap, hxy] using hxy'

private def triangle (x y z : V) : Nat := edge G x y * (edge G z x * edge G z y)

private def rooted (x y z : V) : Nat :=
  if x < y ∧ x < z then triangle G x y z else 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rotate (x y z : V) : triangle G y z x = triangle G x y z := by
  unfold triangle edge
  simp only [G.adj_comm (u := x) (v := z), G.adj_comm (u := y) (v := z)]
  ac_rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem split_triangle (x y z : V) :
    triangle G x y z = rooted G x y z + rooted G y z x + rooted G z x y := by
  unfold rooted
  rw [rotate G y z x, rotate G x y z]
  by_cases hxy : x = y
  · subst y
    simp [triangle, edge]
  by_cases hyz : y = z
  · subst z
    simp [triangle, edge]
  by_cases hxz : x = z
  · subst z
    simp [triangle, edge]
  have key : (x < y ∧ x < z) ∨ (y < z ∧ y < x) ∨ (z < x ∧ z < y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rcases lt_or_gt_of_ne hxz with g | g
      · exact Or.inl ⟨h, g⟩
      · exact Or.inr (Or.inr ⟨g, g.trans h⟩)
    · rcases lt_or_gt_of_ne hyz with g | g
      · exact Or.inr (Or.inl ⟨g, h⟩)
      · exact Or.inr (Or.inr ⟨g.trans h, g⟩)
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, a.not_gt, b.not_gt]

private def total (f : V → V → V → Nat) : Nat := ∑ x, ∑ y, ∑ z, f x y z

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem total_rotate (f : V → V → V → Nat) :
    total (fun x y z => f y z x) = total f := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem count_triangles : total (triangle G) = 3 * total (rooted G) := by
  have h : total (triangle G) = total (rooted G) + total (fun x y z => rooted G y z x)
      + total (fun x y z => rooted G z x y) := by
    unfold total
    simp_rw [split_triangle, sum_add_distrib]
  have h' := total_rotate (fun x y z => rooted G y z x)
  rw [total_rotate (rooted G)] at h'
  rw [h, total_rotate (rooted G), h']
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem total_eq_twice_edges (h : ∀ x y, x ≠ y → common G x y = 1) :
    total (triangle G) = 2 * G.edgeFinset.card := by
  have pair (x y : V) : (∑ z, triangle G x y z) = edge G x y := by
    unfold triangle
    rw [← mul_sum]
    change edge G x y * common G x y = edge G x y
    by_cases hxy : x = y
    · subst y
      simp [edge]
    · rw [h x y hxy, mul_one]
  unfold total
  simp_rw [pair, row_sum]
  exact G.sum_degrees_eq_twice_card_edges

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_four : RamseyCycle 4 13 := by
  intro c
  obtain ⟨k, he⟩ := exists_colour_above (B := 25) c (by decide)
  by_contra h
  obtain ⟨hc, hs⟩ := saturated (c.colourGraph k) he (fun _ _ => common_le_one h k)
  have ht := count_triangles (c.colourGraph k)
  rw [total_eq_twice_edges _ hs, hc] at ht
  omega

end Erdos556.Four
end

-- SixBase
section
namespace Erdos556.Six
open Finset

variable {V : Type}

def NoSix (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ U, ∀ f ∈ U,
    [a,b,c,d,e,f].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → G.Adj e f → G.Adj f a → False

def NoFive (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
    [a,b,c,d,e].Nodup → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def N (U : Finset V) (v : V) := U.filter (G.Adj v)
def d (U : Finset V) (v : V) : ℕ := (N G U v).card

def Protected (A T : Finset V) : Prop :=
  T ⊆ A ∧ (∑ x ∈ A, d G A x) ≤ 2 * A.card + T.card ∧
  (∀ x ∈ T, N G A x ⊆ T) ∧
  (∀ x ∈ T, d G A x ≤ 3) ∧
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → ∃ a ∈ A, ∃ b ∈ A,
    [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b)

def H (A B : Finset V) := B.filter fun y => 2 ≤ d G A y
def excess (A B : Finset V) := ∑ y ∈ H G A B, (d G A y - 2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩

variable [DecidableEq V]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega

end Erdos556.Six
end

-- OddSide
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {r b g : Color}
variable {S A B V W : List (Vertex m)} {u x y z t : Vertex m}

def Seed (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ (u :: (A ++ B)).Nodup ∧ (u :: (A ++ B)) ⊆ S ∧
    A.length = k ∧ B.length = k+1 ∧ Clique c r (u :: A) ∧ Clique c r B ∧
    ∀ i ∈ A, ∀ j ∈ B, c.color i j = b

def Sees (c : Coloring m) (r : Color) (V A : List (Vertex m)) : Prop :=
  ∀ x ∈ V, ∀ a ∈ A, x ≠ a → c.color x a = r

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lengthErase (A : List (Vertex m)) (x : Vertex m) :
    A.length ≤ (A.erase x).length + 1 := by
  by_cases h : x ∈ A
  · rw [List.length_erase_of_mem h]; omega
  · simp [List.erase_of_not_mem h]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem corePath {q : Nat}
    (lo : 3 ≤ q) (hi : q ≤ A.length) (nd : A.Nodup) (sub : A ⊆ V)
    (sees : Sees c r V A) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) :
    ∃ P : List (Vertex m), P.Nodup ∧ P ⊆ V ∧ P.length = q ∧
      P.head? = some x ∧ P.getLast? = some y ∧
      P.IsChain (fun a z => c.color a z = r) := by
  let L := ((A.erase x).erase y).take (q-2)
  have len : L.length = q-2 := by
    have h1 := lengthErase A x
    have h2 := lengthErase (A.erase x) y
    simp only [L,List.length_take]
    omega
  have d : L.Nodup := ((nd.erase x).erase y).sublist (List.take_sublist _ _)
  have sm : L ⊆ A :=
    fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have nx : x ∉ L :=
    fun h => nd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have ny : y ∉ L :=
    fun h => (nd.erase x).not_mem_erase (List.mem_of_mem_take h)
  have dl := List.nodup_cons.mpr ⟨nx,d⟩
  have df : ((x :: L) ++ [y]).Nodup := by
    refine List.nodup_append.mpr ⟨dl,by simp,?_⟩
    intro a ha z hz
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ne
    · exact fun e => ny (e ▸ ha)
  have sl : x :: L ⊆ V := by
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun e => e ▸ hx) (fun h => sub (sm h))
  have path : (x :: L).IsChain (fun a z => c.color a z = r) := by
    apply List.Pairwise.isChain
    rw [List.pairwise_cons]
    exact ⟨fun a ha => sees x hx a (sm ha) (fun e => nx (e.symm ▸ ha)),
      d.pairwise_of_forall_ne (fun a ha z hz => sees a (sub (sm ha)) z (sm hz))⟩
  refine ⟨(x :: L) ++ [y],df,List.append_subset.mpr ⟨sl,by simpa⟩,
    by simp only [List.length_append,List.length_cons,List.length_nil]; omega,
    by simp,List.getLast?_concat, List.isChain_append.mpr ⟨path,by simp,?_⟩⟩
  have nl : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ml := List.getLast_mem nl
  have e := (c.symmetric (L.getLast nl) y).trans
    (sees y hy _ (sm ml) (fun h => ny (h.symm ▸ ml)))
  simpa [List.getLast?_eq_some_getLast (show x :: L ≠ [] by simp),List.getLast_cons nl]
    using e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem independentCrossings (hk : 3 ≤ k)
    (da : A.Nodup) (db : B.Nodup)
    (sa : k ≤ A.length) (sb : k+1 ≤ B.length)
    (va : A ⊆ V) (wb : B ⊆ W) (sep : ∀ i ∈ V, ∀ j ∈ W, i ≠ j)
    (ra : Sees c r V A) (rb : Sees c r W B)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ W) (ht : t ∈ W)
    (ne : x ≠ y) (ne' : z ≠ t)
    (xz : c.color x z = r) (yt : c.color y t = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨P,dp,pv,lp,hp,tp,cp⟩ := corePath hk sa da va ra hx hy ne
  obtain ⟨Q,dq,qw,lq,hq,tq,cq⟩ := corePath (by omega) sb db wb rb ht hz ne'.symm
  have nd := List.nodup_append.mpr
    ⟨dp,dq,fun i hi j hj => sep i (pv hi) j (qw hj)⟩
  have len : (P ++ Q).length = 2*k+1 := by rw [List.length_append,lp,lq]; omega
  have chain : (P ++ Q).IsChain (fun a z => c.color a z = r) :=
    List.isChain_append.mpr ⟨cp,cq,by simpa [tp,hq] using yt⟩
  have pn : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have qn : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have cl : Clique c r [x,z] := by
    intro a ha u hu h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hu
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · contradiction
    · exact xz
    · exact (c.symmetric _ _).trans xz
    · contradiction
  rw [List.head?_eq_some_head pn,Option.some.injEq] at hp
  rw [List.getLast?_eq_some_getLast qn,Option.some.injEq] at tq
  rw [←len]
  exact closeChunk cl nd (by omega)
    ⟨by simp [pn],by rw [List.head_append_of_ne_nil pn,hp]; simp,
      by rw [List.getLast_append_of_ne_nil _ qn,tq]; simp,chain⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem growParts (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (unlike : r ≠ b)
    (nd : (u :: (A ++ B)).Nodup) (sub : (u :: (A ++ B)) ⊆ S)
    (sa : A.length = k) (sb : B.length = k+1)
    (ca : Clique c r (u :: A)) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b) :
    ∃ V W : List (Vertex m), S.Perm (V ++ W) ∧ A ⊆ V ∧ B ⊆ W ∧
      k+1 ≤ V.length ∧ k+1 ≤ W.length ∧ Sees c r V A ∧ Sees c r W B := by
  classical
  have da : (u :: A).Nodup := by
    rw [← List.cons_append,List.nodup_append] at nd
    exact nd.1
  rw [List.nodup_cons,List.nodup_append] at nd
  let blueA := fun x => ∃ a ∈ A, x ≠ a ∧ c.color x a = b
  let p := fun x => decide (¬blueA x)
  let V := S.filter p
  let W := S.filter (fun x => !p x)
  have v (x) : x ∈ V ↔ x ∈ S ∧ ¬blueA x := by simp [V,p]
  have w (x) : x ∈ W ↔ x ∈ S ∧ blueA x := by simp [W,p]
  have va : u :: A ⊆ V := by
    intro x hx
    refine (v x).mpr ⟨sub ?_,?_⟩
    · rw [← List.cons_append]; exact List.mem_append_left _ hx
    · rintro ⟨a,ha,ne,blue⟩
      exact unlike ((ca _ hx _ (List.mem_cons_of_mem _ ha) ne).symm.trans blue)
  have wb : B ⊆ W := by
    intro x hx
    have pos : 0 < A.length := by omega
    have h0 := List.getElem_mem pos
    refine (w x).mpr ⟨sub (List.mem_cons_of_mem _ (List.mem_append_right _ hx)),?_⟩
    exact ⟨_,h0,(nd.2.2.2 _ h0 _ hx).symm,(c.symmetric _ _).trans (join _ h0 _ hx)⟩
  have aV : A ⊆ V := fun _ h => va (List.mem_cons_of_mem _ h)
  have lv := da.length_le_of_subset va
  have lw := nd.2.2.1.length_le_of_subset wb
  rw [List.length_cons] at lv
  refine ⟨V,W,(List.filter_append_perm p S).symm,aV,wb,by omega,by omega,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨si,miss⟩ := (v i).mp hi
    rcases palette (c.color i j) with h|h|h
    · exact h
    · exact False.elim (miss ⟨j,hj,ne,h⟩)
    · exact False.elim (free _ si _ ((v _).mp (aV hj)).1 ne h)
  · intro i hi j hj ne
    obtain ⟨si,blue⟩ := (w i).mp hi
    by_cases ib : i ∈ B
    · exact cb _ ib _ hj ne
    have ia : i ∉ A := fun h => ((v _).mp (aV h)).2 blue
    rcases palette (c.color i j) with h|h|h
    · exact h
    · obtain ⟨a,ha,_,e⟩ := blue
      exact False.elim (avoid (bothBlue hk nd.2.1 nd.2.2.1 (by omega) (by omega)
        (fun s hs t ht => ⟨nd.2.2.2 _ hs _ ht,join _ hs _ ht⟩)
        ia ib ⟨a,ha,e⟩ ⟨j,hj,h⟩))
    · exact False.elim (free _ si _ ((w _).mp (wb hj)).1 ne h)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem crossingStar (pos : 0 < V.length)
    (meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t) :
    (∃ u ∈ V, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) ∨
    (∃ u ∈ W, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → j = u) := by
  by_cases e : ∃ x ∈ V, ∃ z ∈ W, c.color x z = r
  · obtain ⟨x,hx,z,hz,xz⟩ := e
    by_cases h : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = x
    · exact .inl ⟨x,hx,h⟩
    push Not at h
    obtain ⟨y,hy,t,ht,yt,ne⟩ := h
    have tz := (meet y hy x hx t ht z hz yt xz).resolve_left ne
    subst t
    refine .inr ⟨z,hz,?_⟩
    intro i hi j hj ij
    rcases meet i hi x hx j hj z hz ij xz with e|e
    · subst i
      exact (meet x hx y hy j hj z hz ij yt).resolve_left ne.symm
    · exact e
  · exact .inl ⟨V[0],List.getElem_mem pos,
      fun i hi j hj h => False.elim (e ⟨i,hi,j,hj,h⟩)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem completeJoinClique (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g V) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (nd : (V ++ W).Nodup) (lv : k+1 ≤ V.length) (lw : k ≤ W.length)
    (cross : ∀ i ∈ V, ∀ j ∈ W, c.color i j = b) :
    Clique c r V := by
  obtain ⟨dv,dw,sep⟩ := List.nodup_append.mp nd
  intro x hx y hy ne
  rcases palette (c.color x y) with h|h|h
  · exact h
  · let L := (V.erase x).erase y
    have d : L.Nodup := (dv.erase x).erase y
    have sub : L ⊆ V := fun _ hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)
    have len : k-1 ≤ L.length := by
      have h1 := lengthErase V x
      have h2 := lengthErase (V.erase x) y
      unfold L
      omega
    have h0 : 0 < W.length := by omega
    have h1 : 1 < W.length := by omega
    have m0 := List.getElem_mem h0
    have m1 := List.getElem_mem h1
    have neq : W[0] ≠ W[1] := fun e => Nat.zero_ne_one ((List.getElem_inj dw).mp e)
    refine False.elim (avoid (equalityObstruction hk d dw len lw
      (fun i hi j hj => ⟨sep i (sub hi) j hj,cross _ (sub hi) _ hj⟩) ?_
      (fun j hj => ⟨(sep _ hx _ hj).symm,(sep _ hy _ hj).symm⟩)
      ne h m0 m1 neq (cross _ hy _ m0) ((c.symmetric _ _).trans (cross _ hx _ m1))))
    intro i hi
    exact ⟨fun e => dv.not_mem_erase (List.mem_of_mem_erase (e ▸ hi)),
      fun e => (dv.erase x).not_mem_erase (e ▸ hi)⟩
  · exact False.elim (free _ hx _ hy ne h)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem removeCenter (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (nd : S.Nodup) (size : 3*k+2 ≤ S.length) (p : S.Perm (V ++ W))
    (lv : k+1 ≤ V.length) (lw : k+1 ≤ W.length)
    (hu : u ∈ V) (star : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) :
    SideSplit c g S := by
  let U := V.erase u
  have order : S.Perm (u :: (U ++ W)) := p.trans ((List.perm_cons_erase hu).append_right W)
  have duw := (List.nodup_cons.mp (order.nodup nd)).2
  have ndv := (List.nodup_append.mp (p.nodup nd)).1
  have sep := (List.nodup_append.mp duw).2.2
  have us : U ⊆ S := fun _ h => order.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have ws : W ⊆ S := fun _ h => p.mem_iff.mpr (List.mem_append_right _ h)
  have cross : ∀ i ∈ U, ∀ j ∈ W, c.color i j = b := by
    intro i hi j hj
    rcases palette (c.color i j) with h|h|h
    · have e := star i (List.mem_of_mem_erase hi) j hj h
      exact False.elim (ndv.not_mem_erase (e ▸ hi))
    · exact h
    · exact False.elim (free _ (us hi) _ (ws hj) (sep _ hi _ hj) h)
  have lu : k ≤ U.length := by unfold U; rw [List.length_erase_of_mem hu]; omega
  have clw := completeJoinClique hk avoid
    (fun i hi j hj => free i (ws hi) j (ws hj)) palette
    (List.perm_append_comm.nodup duw) lw lu
    (fun j hj i hi => (c.symmetric _ _).trans (cross _ hi _ hj))
  have bound : W.length ≤ 2*k := by
    by_contra! h
    exact avoid (cliqueCycle clw (List.nodup_append.mp duw).2.1 (by omega) h)
  have len := order.length_eq
  rw [List.length_cons,List.length_append] at len
  have clu := completeJoinClique hk avoid
    (fun i hi j hj => free i (us hi) j (us hj)) palette duw (by omega) (by omega) cross
  exact ⟨r,b,u,U,W,rg,bg,rb,order,clu,clw,cross⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem expandSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (seed : Seed c g k S) : SideSplit c g S := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,d,sub,sa,sb,ca,cb,join⟩ := seed
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  obtain ⟨V,W,p,va,wb,lv,lw,ra,rw⟩ :=
    growParts (by omega : 2 ≤ k) avoid free palette rb d sub sa sb ca cb join
  have sep := (List.nodup_append.mp (p.nodup nd)).2.2
  rw [List.nodup_cons,List.nodup_append] at d
  have meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t := by
    intro x hx y hy z hz t ht xz yt
    by_contra! bad
    exact avoid (independentCrossings hk d.2.1 d.2.2.1
      (by omega) (by omega) va wb sep ra rw hx hy hz ht bad.1 bad.2 xz yt)
  rcases crossingStar (by omega) meet with ⟨v,hv,h⟩|⟨v,hv,h⟩
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size p lv lw hv h
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size
      (p.trans List.perm_append_comm) lw lv hv
      (fun i hi j hj e => h j hj i hi ((c.symmetric _ _).trans e))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sideLawOfSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (h : ∀ S : List (Vertex m), S.Nodup → Free c g S →
      3*k+2 ≤ S.length → S.length ≤ 4*k+1 → Seed c g k S) :
    SideLaw c g k :=
  fun S nd free size bound => expandSeed hk avoid nd free size (h S nd free size bound)

end Erdos556.Repair
end

-- OddCoreBridge
section
namespace Erdos556.Core

variable {m k : Nat} {c : Coloring m} {g : Color} {A B : Mask m}
variable {x : Vertex m}

def verts (A : Mask m) := (List.finRange m).filter A

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
@[simp] theorem mem_verts : x ∈ verts A ↔ A x = true := by
  simp [verts,List.mem_finRange]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
@[simp] theorem verts_length (A : Mask m) : (verts A).length = size A := by
  rw [size,List.countP_eq_length_filter,verts]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem distinctVerts (A : Mask m) : (verts A).Nodup :=
  (List.nodup_finRange _).filter _

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem verts_join (ab : Apart A B) : (verts (join A B)).Perm (verts A ++ verts B) := by
  have d := List.nodup_append.mpr ⟨distinctVerts A, distinctVerts B, by
    intro i hi j hj eq
    subst j
    exact Bool.false_ne_true ((ab i (mem_verts.mp hi)).symm.trans (mem_verts.mp hj))⟩
  apply (List.perm_ext_iff_of_nodup (distinctVerts _) d).mpr
  intro i
  simp [join]

def one (x : Vertex m) : Mask m := fun i => decide (i = x)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem verts_one (x : Vertex m) : verts (one x) = [x] := by
  have perm : (verts (one x)).Perm [x] := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) (by simp)).mpr
    intro i
    simp [one]
  exact List.perm_singleton.mp perm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
@[simp] theorem size_one (x : Vertex m) : size (one x) = 1 := by
  rw [← verts_length,verts_one]; rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem productTranspose (L M : List (Vertex m))
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP p = (M ×ˢ L).countP (fun q => p q.swap) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    clear ih
    induction M with
    | nil => simp
    | cons j M ih =>
      simp only [List.map_cons,List.product_cons,List.countP_cons,List.countP_append,
        Prod.swap_prod_mk] at ih ⊢
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem productRestrict (L M : List (Vertex m)) (A B : Mask m)
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP (fun q => (p q && A q.1) && B q.2) =
      ((L.filter A) ×ˢ (M.filter B)).countP p := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    by_cases h : A i = true
    · simp only [List.filter_cons,if_true,List.product_cons,List.countP_append,
        List.countP_map,List.countP_filter,Function.comp_def,h,Bool.and_true]
    · simp [h,List.countP_map,Function.comp_def]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem countSplit {P Q R : Vertex m × Vertex m → Bool}
    (h : ∀ q, P q = (Q q || R q)) (sep : ∀ q, Q q = true → R q = false)
    (L : List (Vertex m × Vertex m)) :
    L.countP P = L.countP Q + L.countP R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,h,ih]
    by_cases e : Q a = true
    · rw [sep a e,e]; simp; omega
    · simp [e]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutProduct (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B = ((verts A) ×ˢ (verts B)).countP
      (fun q => decide (c.color q.1 q.2 = g)) := by
  let L := List.finRange m
  let p := fun q : Vertex m × Vertex m =>
    decide (q.1 < q.2 ∧ c.color q.1 q.2 = g)
  let d := fun q : Vertex m × Vertex m => decide (c.color q.1 q.2 = g)
  let r := fun q => p q && A q.1 && B q.2
  let s := fun q => p q && B q.1 && A q.2
  change ((L ×ˢ L).filter p).countP (across A B) = _
  rw [List.countP_filter,countSplit (Q := r) (R := s) ?_ ?_]
  · rw [productTranspose L L s]
    rw [← countSplit (P := fun q => d q && A q.1 && B q.2) ?_ ?_]
    · exact productRestrict L L A B d
    · rintro ⟨i,j⟩
      simp only [Prod.swap_prod_mk,r,s,p,d,c.symmetric j i]
      by_cases h : A i = true
      · by_cases t : B j = true
        · have ne : i ≠ j := by intro e; subst j; simp [ab i h] at t
          rcases lt_or_gt_of_ne ne with l|l
          · simp [h,t,l,not_lt.mpr l.le]
          · simp [h,t,l,not_lt.mpr l.le]
        · simp [t]
      · simp [h]
    · rintro ⟨i,j⟩ h
      simp [r,p] at h
      simp [s,p,not_lt.mpr h.1.1.1.le]
  · rintro ⟨i,j⟩
    simp only [r,s,across]
    cases p (i,j) <;> simp
  · rintro ⟨i,j⟩ h
    simp [r] at h
    simp [s,ab i h.1.2]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutBound (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B ≤ size A * size B := by
  rw [cutProduct c g ab,List.countP_eq_length_filter,← verts_length,← verts_length B,
    ← List.length_product]
  exact List.length_filter_le _ _

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutOne (c : Coloring m) (g : Color) (out : A x = false) :
    cut c g A (one x) = Repair.contacts c x g (verts A) := by
  have ab : Apart A (one x) := by
    intro i hi
    have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
    simp [one,ne]
  rw [cutProduct c g ab, verts_one,productTranspose]
  simp [List.product_cons,List.countP_map,Function.comp_def,Repair.contacts,
    fun z => c.symmetric z x]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem freeEdges (f : Repair.Free c g (verts A)) : e c g A = 0 := by
  apply List.countP_eq_zero.mpr
  rintro ⟨i,j⟩ h t
  simp only [edges,List.mem_filter,decide_eq_true_eq] at h
  simp only [inside,Bool.and_eq_true] at t
  exact f _ (mem_verts.mpr t.1) _ (mem_verts.mpr t.2) h.2.1.ne h.2.2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shores (bip : Bip c g B) :
    ∃ L R : Mask m, Apart L R ∧ join L R = B ∧
      Repair.Free c g (verts L) ∧ Repair.Free c g (verts R) ∧
      e c g B = cut c g L R ∧ size B = size L + size R ∧
      e c g B ≤ size L * size R := by
  obtain ⟨s,h⟩ := bip
  let side := fun t : Bool => fun i => B i && decide (s i = t)
  have ab : Apart (side false) (side true) := by
    intro i hi
    simp [side] at hi
    simp [side,hi]
  have eq : join (side false) (side true) = B := by
    funext i
    cases hs : s i <;> simp [join,side,hs]
  have free (t : Bool) : Repair.Free c g (verts (side t)) := by
    intro i hi j hj ne e
    simp [side] at hi hj
    exact h i j ne hi.1 hj.1 e (hi.2.trans hj.2.symm)
  have edge := e_join c g ab
  rw [eq,freeEdges (free false),freeEdges (free true),Nat.zero_add] at edge
  exact ⟨_,_,ab,eq,free false,free true,edge,eq ▸ size_join ab,
    edge.symm ▸ cutBound c g ab⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem addOne (out : B x = false) : Apart B (one x) := by
  intro i hi
  have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
  simp [one,ne]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem outsiderPrice {P : Mask m → Prop} (opt : Optimal c g k P B)
    (out : B x = false) (ok : P (join B (one x))) :
    Repair.contacts c x g (verts B) ≤ k := by
  have cap := extension opt (addOne out) ok
  rw [size_one,Nat.mul_one,cutOne c g out] at cap
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bip_of_parts
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B)) :
    Bip c g (join A B) := by
  refine ⟨A,?_⟩
  intro i j ne hi hj e eq
  simp only [join,Bool.or_eq_true] at hi hj
  by_cases h : A i = true
  · exact fa _ (mem_verts.mpr h) _ (mem_verts.mpr (eq.symm.trans h)) ne e
  · have nj : ¬ A j = true := fun d => h (eq.trans d)
    exact fb _ (mem_verts.mpr (hi.resolve_left h)) _ (mem_verts.mpr (hj.resolve_left nj)) ne e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem missFree (fa : Repair.Free c g (verts A))
    (miss : ∀ i ∈ verts A, c.color x i ≠ g) :
    Repair.Free c g (verts (join A (one x))) := by
  intro i hi j hj ne
  simp [join,one] at hi hj
  rcases hi with ha|rfl <;> rcases hj with hb|rfl
  · exact fa _ (mem_verts.mpr ha) _ (mem_verts.mpr hb) ne
  · rw [c.symmetric]; exact miss _ (mem_verts.mpr ha)
  · exact miss _ (mem_verts.mpr hb)
  · contradiction

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem missedShorePrice (opt : Optimal c g k (Bip c g) (join A B))
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B))
    (out : join A B x = false) (miss : ∀ i ∈ verts B, c.color x i ≠ g) :
    Repair.contacts c x g (verts (join A B)) ≤ k := by
  apply outsiderPrice opt out
  have e : join (join A B) (one x) = join A (join B (one x)) := by
    funext i
    simp [join,Bool.or_assoc]
  rw [e]
  exact bip_of_parts fa (missFree fb miss)

def dropOne (B : Mask m) (x : Vertex m) : Mask m :=
  fun i => B i && decide (i ≠ x)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem insidePrice (opt : Optimal c g k (Bip c g) B) (mem : B x = true) :
    k < Repair.contacts c x g (verts (dropOne B x)) := by
  have out : dropOne B x x = false := by simp [dropOne]
  have eq : join (dropOne B x) (one x) = B := by
    funext i
    by_cases h : i = x
    · simp [join,dropOne,one,h,mem]
    · simp [join,dropOne,one,h]
  have hopt : Optimal c g k (Bip c g) (join (dropOne B x) (one x)) := eq.symm ▸ opt
  have strict := bip_deletion hopt (addOne out) (by simp)
  have no : Repair.Free c g (verts (one x)) := by
    rw [verts_one]
    intro i hi j hj ne
    exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
  rw [size_one,Nat.mul_one,freeEdges no,Nat.zero_add,cutOne c g out] at strict
  exact strict

end Erdos556.Core
end
