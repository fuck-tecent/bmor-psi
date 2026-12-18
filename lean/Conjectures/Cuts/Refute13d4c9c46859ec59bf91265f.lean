import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Bitwise

/- Independent domination versus a maximal matching, TxGraffiti conjecture 3.

The mathematical counterexample is the previously public 50-vertex cubic
formula graph (see https://github.com/djma/TxGraffiti-conjecture3-counterexample
and K. Afrasyab, https://arxiv.org/abs/2609.10783, Section 2).
Related public formalization efforts (not used as proof dependencies):
https://github.com/google-deepmind/formal-conjectures/pull/7661 and
https://github.com/google-deepmind/formal-conjectures/pull/8632 .
The proof here uses an independent residual-graph certificate for independent
domination, not the enumeration for ordinary domination. Its only reduction
is to choose one vertex y of the closed neighborhood of a pivot x, delete
the closed neighborhood of y, and recurse on the remaining induced graph.
All masks, deleted neighborhoods and branch bounds are checked by the kernel. -/

namespace CubicWitness
open SimpleGraph Finset

abbrev V := Fin 50

def info (x : V) : V × V × V × ℕ :=
  match x.val with
  | 0 => (1, 38, 49, 563224831328259)
  | 1 => (0, 30, 32, 5368709123)
  | 2 => (3, 40, 45, 36283883716620)
  | 3 => (2, 33, 35, 42949672972)
  | 4 => (5, 35, 46, 70403103916080)
  | 5 => (4, 36, 41, 2267742732336)
  | 6 => (7, 31, 42, 4400193994944)
  | 7 => (6, 39, 44, 18141941858496)
  | 8 => (9, 34, 49, 562967133291264)
  | 9 => (8, 36, 38, 343597384448)
  | 10 => (11, 34, 37, 154618825728)
  | 11 => (10, 33, 49, 562958543358976)
  | 12 => (13, 39, 45, 35734127915008)
  | 13 => (12, 43, 44, 26388279078912)
  | 14 => (15, 42, 43, 13194139582464)
  | 15 => (14, 40, 47, 141837000032256)
  | 16 => (17, 32, 36, 73014640640)
  | 17 => (16, 30, 41, 2200097193984)
  | 18 => (19, 31, 48, 281477124980736)
  | 19 => (18, 42, 47, 145135535652864)
  | 20 => (21, 30, 38, 275954794496)
  | 21 => (20, 41, 46, 72567770578944)
  | 22 => (23, 37, 40, 1236963164160)
  | 23 => (22, 47, 48, 422212477648896)
  | 24 => (25, 31, 44, 17594383859712)
  | 25 => (24, 43, 48, 290271120064512)
  | 26 => (27, 32, 46, 70373240471552)
  | 27 => (26, 33, 45, 35193163350016)
  | 28 => (29, 37, 39, 688000073728)
  | 29 => (28, 34, 35, 52344913920)
  | 30 => (1, 17, 20, 1074921474)
  | 31 => (6, 18, 24, 2164523072)
  | 32 => (1, 16, 26, 4362141698)
  | 33 => (3, 11, 27, 8724154376)
  | 34 => (8, 10, 29, 17716741376)
  | 35 => (3, 4, 29, 34896609304)
  | 36 => (5, 9, 16, 68719542816)
  | 37 => (10, 22, 28, 137711584256)
  | 38 => (0, 9, 20, 274878956033)
  | 39 => (7, 12, 28, 550024253568)
  | 40 => (2, 15, 22, 1099515854852)
  | 41 => (5, 17, 21, 2199025483808)
  | 42 => (6, 14, 19, 4398047051840)
  | 43 => (13, 14, 25, 8796126601216)
  | 44 => (7, 13, 24, 17592202829952)
  | 45 => (2, 12, 27, 35184506310660)
  | 46 => (4, 21, 26, 70368813383696)
  | 47 => (15, 19, 23, 140737497300992)
  | 48 => (18, 23, 25, 281475018915840)
  | _ => (0, 8, 11, 562949953423617)

def p (x : V) : V := (info x).1
def q (x : V) : V := (info x).2.1
def r (x : V) : V := (info x).2.2.1
def closed (x : V) : ℕ := (info x).2.2.2
def row (x : V) : Finset V := {p x, q x, r x}

set_option maxHeartbeats 2400000 in
def G : SimpleGraph V where
  Adj x y := y ∈ row x
  symm := by
    have h : ∀ x y : V, y ∈ row x → x ∈ row y := by decide +kernel
    exact ⟨h⟩
  loopless := by
    have h : ∀ x : V, x ∉ row x := by decide +kernel
    exact ⟨h⟩

instance : DecidableRel G.Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ row x))

lemma cubic (x : V) : G.degree x = 3 := by
  have rowcard : ∀ x : V, (row x).card = 3 := by decide +kernel
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset x = row x from ?_]
  · exact rowcard x
  · ext y
    exact G.mem_neighborFinset x y

def paired (i : Fin 15) : Sym2 V :=
  s(⟨2*i.val, by omega⟩, ⟨2*i.val + 1, by omega⟩)

def M : Finset (Sym2 V) := univ.image paired

lemma size : M.card ≤ 15 := by
  exact card_image_le.trans (le_of_eq (card_fin 15))

lemma paired_edge : ∀ e ∈ M, e ∈ G.edgeSet := by
  have h : ∀ i : Fin 15,
      G.Adj ⟨2*i.val, by omega⟩ ⟨2*i.val + 1, by omega⟩ := by decide +kernel
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact G.mem_edgeSet.mpr (h i)

lemma match_disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f := by
  intro e he f hf hne x hx hxf
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  apply hne
  apply congrArg paired
  unfold paired at hx hxf
  rw [Sym2.mem_iff] at hx hxf
  apply Fin.ext
  rcases hx with hx|hx <;> rcases hxf with hxf|hxf <;>
    have h := congrArg Fin.val (hx.symm.trans hxf) <;>
    simp only at h <;> omega

lemma hit_lit (x : V) (hx : x.val < 30) : ∃ f ∈ M, x ∈ f := by
  let i : Fin 15 := ⟨x.val / 2, by omega⟩
  refine ⟨paired i, mem_image_of_mem _ (mem_univ _), ?_⟩
  rw [paired, Sym2.mem_iff]
  have hi : i.val = x.val / 2 := rfl
  by_cases h : x.val = 2 * i.val
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show x.val = 2*i.val + 1 by omega))

set_option maxHeartbeats 2400000 in
lemma hit : ∀ e ∈ G.edgeSet, ∃ f ∈ M, ∃ x : V, x ∈ e ∧ x ∈ f := by
  have h : ∀ x y : V, G.Adj x y → x.val < 30 ∨ y.val < 30 := by decide +kernel
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    rcases h x y (G.mem_edgeSet.mp he) with hx|hy
    · obtain ⟨f,hf,hm⟩ := hit_lit x hx
      exact ⟨f,hf,x,Sym2.mem_mk_left _ _,hm⟩
    · obtain ⟨f,hf,hm⟩ := hit_lit y hy
      exact ⟨f,hf,y,Sym2.mem_mk_right _ _,hm⟩

def present (m : ℕ) (x : V) : Prop := m.testBit x.val = true

def cut (m : ℕ) (x : V) : ℕ := m ^^^ (m &&& closed x)

set_option maxHeartbeats 2400000 in
lemma table : ∀ x y : V, (closed x).testBit y.val = true ↔ y = x ∨ G.Adj x y := by
  decide +kernel

lemma kept (m : ℕ) (x y : V) :
    present (cut m x) y ↔ present m y ∧ y ≠ x ∧ ¬ G.Adj x y := by
  unfold present cut
  rw [Nat.testBit_xor, Nat.testBit_and, ← not_or, ← table]
  cases m.testBit y.val <;> cases (closed x).testBit y.val <;> decide

/-- A certificate for a lower bound on the independent domination
number of an induced subgraph. -/
def Bound (m k : ℕ) : Prop :=
  ∀ D : Finset V, (∀ y ∈ D, present m y) →
    (∀ y ∈ D, ∀ z ∈ D, ¬ G.Adj y z) →
    (∀ z : V, present m z → z ∈ D ∨ ∃ y ∈ D, G.Adj z y) → k ≤ D.card

lemma reduce {m k : ℕ} {D : Finset V}
    (sub : ∀ y ∈ D, present m y)
    (ind : ∀ y ∈ D, ∀ z ∈ D, ¬ G.Adj y z)
    (dom : ∀ z : V, present m z → z ∈ D ∨ ∃ y ∈ D, G.Adj z y)
    (x : V) (hx : x ∈ D) (h : Bound (cut m x) k) : k + 1 ≤ D.card := by
  rw [← card_erase_add_one hx]
  apply Nat.succ_le_succ
  apply h
  · intro y hy
    obtain ⟨hne,hm⟩ := mem_erase.mp hy
    exact (kept m x y).mpr ⟨sub _ hm,hne,ind _ hx _ hm⟩
  · intro y hy z hz
    exact ind _ (mem_of_mem_erase hy) _ (mem_of_mem_erase hz)
  · intro z hz
    obtain ⟨hzm,hne,hna⟩ := (kept m x z).mp hz
    rcases dom z hzm with hd | ⟨y,hy,ha⟩
    · exact Or.inl (mem_erase.mpr ⟨hne,hd⟩)
    · have hny : y ≠ x := fun he => hna (he ▸ ha.symm)
      exact Or.inr ⟨y,mem_erase.mpr ⟨hny,hy⟩,ha⟩

def Child (m k : ℕ) (x : V) : Prop :=
  if m.testBit x.val then Bound (cut m x) k else True

lemma Child.take {m k : ℕ} {x : V} (h : Child m k x) (hx : present m x) :
    Bound (cut m x) k := by
  unfold present at hx
  simpa [Child,hx] using h

lemma branch (m k : ℕ) (x : V) (hx : present m x)
    (a : Bound (cut m x) k) (b : Child m k (p x))
    (c : Child m k (q x)) (d : Child m k (r x)) : Bound m (k+1) := by
  intro D sub ind dom
  rcases dom x hx with h | ⟨y,hy,ha⟩
  · exact reduce sub ind dom x h a
  change y ∈ ({p x,q x,r x} : Finset V) at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact reduce sub ind dom _ hy (b.take (sub _ hy))
  · exact reduce sub ind dom _ hy (c.take (sub _ hy))
  · exact reduce sub ind dom _ hy (d.take (sub _ hy))

lemma lower {m k l : ℕ} (h : Bound m k) (hle : l ≤ k) : Bound m l :=
  fun D s i d => hle.trans (h D s i d)

lemma z : Bound 0 0 :=
  fun _ _ _ _ => Nat.zero_le _

/- The four successors in each row are: choose the pivot itself, or one
of its three neighbors. A neighbor absent from the current mask is not
a permissible choice, as witnessed by the trivial branch. -/

lemma b1 : Bound 1073741824 1 := branch 1073741824 0 30 rfl z trivial trivial trivial
lemma b2 : Bound 1073741826 1 := branch 1073741826 0 1 rfl z trivial z trivial
lemma b3 : Bound 275951648771 2 := branch 275951648771 1 38 rfl b2 b1 trivial trivial
lemma b4 : Bound 1074790400 1 := branch 1074790400 0 20 rfl z trivial z trivial
lemma b5 : Bound 274878955520 1 := branch 274878955520 0 20 rfl z trivial trivial z
lemma b6 : Bound 275952697347 2 := branch 275952697347 1 0 rfl b4 b5 b2 trivial
lemma b7 : Bound 2474978050051 3 := branch 2474978050051 2 41 rfl b6 trivial trivial b3
lemma b8 : Bound 2199023386624 1 := branch 2199023386624 0 17 rfl z trivial trivial z
lemma b9 : Bound 1073872896 1 := branch 1073872896 0 17 rfl z trivial z trivial
lemma b10 : Bound 2199025352704 1 := branch 2199025352704 0 21 rfl z trivial z trivial
lemma b11 : Bound 2200100274176 2 := branch 2200100274176 1 20 rfl b8 b9 b10 trivial
lemma b12 : Bound 274877906944 1 := branch 274877906944 0 38 rfl z trivial trivial trivial
lemma b13 : Bound 274881052672 1 := branch 274881052672 0 21 rfl (lower (l := 0) b12 (by decide)) z trivial trivial
lemma b14 : Bound 2473904439296 2 := branch 2473904439296 1 17 rfl b13 trivial trivial b5
lemma b15 : Bound 2 1 := branch 2 0 1 rfl z trivial trivial trivial
lemma b16 : Bound 1073872898 1 := branch 1073872898 0 17 rfl (lower (l := 0) b15 (by decide)) trivial z trivial
lemma b17 : Bound 2200099225602 2 := branch 2200099225602 1 21 rfl b16 trivial b2 trivial
lemma b18 : Bound 2474978181123 3 := branch 2474978181123 2 0 rfl b11 b14 b17 trivial
lemma b19 : Bound 2543697723395 4 := branch 2543697723395 3 36 rfl b18 trivial trivial b7
lemma b20 : Bound 2200100143104 2 := branch 2200100143104 1 41 rfl b4 trivial trivial b1
lemma b21 : Bound 3145728 1 := branch 3145728 0 20 rfl z z trivial trivial
lemma b22 : Bound 2200100339712 2 := branch 2200100339712 1 16 rfl (lower (l := 1) b20 (by decide)) b21 trivial trivial
lemma b23 : Bound 2268819816960 3 := branch 2268819816960 2 9 rfl b22 trivial b11 trivial
lemma b24 : Bound 65536 1 := branch 65536 0 16 rfl z trivial trivial trivial
lemma b25 : Bound 2199023452160 1 := branch 2199023452160 0 41 rfl (lower (l := 0) b24 (by decide)) trivial z trivial
lemma b26 : Bound 196608 1 := branch 196608 0 17 rfl z z trivial trivial
lemma b27 : Bound 2199026597888 2 := branch 2199026597888 1 20 rfl b25 b26 trivial trivial
lemma b28 : Bound 68719476736 1 := branch 68719476736 0 36 rfl z trivial trivial trivial
lemma b29 : Bound 68719673344 1 := branch 68719673344 0 17 rfl (lower (l := 0) b28 (by decide)) z trivial trivial
lemma b30 : Bound 68719542272 1 := branch 68719542272 0 16 rfl z trivial trivial z
lemma b31 : Bound 2267745026048 2 := branch 2267745026048 1 21 rfl b29 trivial b30 trivial
lemma b32 : Bound 2542623982080 3 := branch 2542623982080 2 9 rfl b27 trivial b14 b31
lemma b33 : Bound 69793415170 2 := branch 69793415170 1 1 rfl b29 trivial b30 trivial
lemma b34 : Bound 69793284098 2 := branch 69793284098 1 16 rfl b2 trivial trivial b2
lemma b35 : Bound 2268818767874 3 := branch 2268818767874 2 21 rfl b33 trivial b34 trivial
lemma b36 : Bound 2543697723907 4 := branch 2543697723907 3 0 rfl b23 b32 b35 trivial
lemma b37 : Bound 2560877593347 5 := branch 2560877593347 4 34 rfl b36 b19 trivial trivial
lemma b38 : Bound 2268819816448 3 := branch 2268819816448 2 36 rfl b11 trivial trivial b20
lemma b39 : Bound 2268819817216 3 := branch 2268819817216 2 8 rfl (lower (l := 2) b38 (by decide)) b22 trivial trivial
lemma b40 : Bound 274877907456 1 := branch 274877907456 0 9 rfl z trivial trivial z
lemma b41 : Bound 343597449728 2 := branch 343597449728 1 16 rfl b40 trivial trivial b12
lemma b42 : Bound 2542622802432 3 := branch 2542622802432 2 21 rfl b41 trivial b41 trivial
lemma b43 : Bound 2543697723906 4 := branch 2543697723906 3 1 rfl b32 trivial b42 trivial
lemma b44 : Bound 565493651145475 4 := branch 565493651145475 3 49 rfl (lower (l := 3) b43 (by decide)) b39 (lower (l := 3) b19 (by decide)) trivial
lemma b45 : Bound 565493651145219 4 := branch 565493651145219 3 49 rfl (lower (l := 3) b43 (by decide)) b23 trivial trivial
lemma b46 : Bound 565510831015683 5 := branch 565510831015683 4 10 rfl b44 trivial b45 trivial
lemma b47 : Bound 565519420952323 6 := branch 565519420952323 5 33 rfl b46 trivial b37 trivial
lemma b48 : Bound 2268819750912 3 := branch 2268819750912 2 36 rfl b11 trivial trivial trivial
lemma b49 : Bound 2273114783744 3 := branch 2273114783744 2 32 rfl (lower (l := 2) b48 (by decide)) trivial b20 trivial
lemma b50 : Bound 2204395307008 3 := branch 2204395307008 2 32 rfl b11 trivial b20 trivial
lemma b51 : Bound 2273114784512 4 := branch 2273114784512 3 8 rfl b49 b50 trivial trivial
lemma b52 : Bound 2200099225600 2 := branch 2200099225600 1 21 rfl b9 trivial b1 trivial
lemma b53 : Bound 2474978181121 3 := branch 2474978181121 2 0 rfl b11 trivial b52 trivial
lemma b54 : Bound 2479273148419 3 := branch 2479273148419 2 32 rfl (lower (l := 2) b53 (by decide)) b14 trivial trivial
lemma b55 : Bound 2547992690691 4 := branch 2547992690691 3 36 rfl b54 trivial trivial b7
lemma b56 : Bound 1074790402 1 := branch 1074790402 0 20 rfl (lower (l := 0) b15 (by decide)) trivial z trivial
lemma b57 : Bound 2200100143106 2 := branch 2200100143106 1 41 rfl b56 trivial trivial b2
lemma b58 : Bound 2204395307010 3 := branch 2204395307010 2 32 rfl b11 b27 b57 trivial
lemma b59 : Bound 2474978181120 2 := branch 2474978181120 1 38 rfl (lower (l := 1) b52 (by decide)) trivial trivial b8
lemma b60 : Bound 2479273148418 3 := branch 2479273148418 2 32 rfl b59 b14 trivial trivial
lemma b61 : Bound 131072 1 := branch 131072 0 17 rfl z trivial trivial trivial
lemma b62 : Bound 5368840194 2 := branch 5368840194 1 32 rfl b9 b61 trivial trivial
lemma b63 : Bound 74088382466 2 := branch 74088382466 1 36 rfl (lower (l := 1) b62 (by decide)) trivial trivial b2
lemma b64 : Bound 73014509568 1 := branch 73014509568 0 32 rfl (lower (l := 0) b28 (by decide)) trivial z trivial
lemma b65 : Bound 74088251394 2 := branch 74088251394 1 30 rfl b64 b30 trivial trivial
lemma b66 : Bound 2273113735170 3 := branch 2273113735170 2 21 rfl b63 trivial b65 trivial
lemma b67 : Bound 2547992691202 4 := branch 2547992691202 3 9 rfl b58 trivial b60 b66
lemma b68 : Bound 565497946112771 5 := branch 565497946112771 4 49 rfl b67 b51 b55 trivial
lemma b69 : Bound 2204395307011 3 := branch 2204395307011 2 0 rfl (lower (l := 2) b50 (by decide)) b27 trivial trivial
lemma b70 : Bound 2547992691203 4 := branch 2547992691203 3 9 rfl b69 trivial b54 b66
lemma b71 : Bound 2565172560643 5 := branch 2565172560643 4 34 rfl b70 b55 trivial trivial
lemma b72 : Bound 2565172561410 5 := branch 2565172561410 4 34 rfl b67 trivial b67 trivial
lemma b73 : Bound 565515125985027 6 := branch 565515125985027 5 11 rfl b71 b68 trivial b72
lemma b74 : Bound 2543697657857 4 := branch 2543697657857 3 36 rfl b53 trivial trivial trivial
lemma b75 : Bound 2268819751424 3 := branch 2268819751424 2 9 rfl b11 trivial b11 trivial
lemma b76 : Bound 2268818702336 3 := branch 2268818702336 2 36 rfl b52 trivial trivial trivial
lemma b77 : Bound 2543697658369 4 := branch 2543697658369 3 0 rfl b75 trivial b76 trivial
lemma b78 : Bound 2560877527809 5 := branch 2560877527809 4 34 rfl b77 b74 trivial trivial
lemma b79 : Bound 2561011745537 6 := branch 2561011745537 5 27 rfl b78 trivial trivial trivial
lemma b80 : Bound 2268819751680 3 := branch 2268819751680 2 8 rfl (lower (l := 2) b48 (by decide)) b11 trivial trivial
lemma b81 : Bound 2543697658368 3 := branch 2543697658368 2 36 rfl b59 trivial b11 trivial
lemma b82 : Bound 565493651079937 4 := branch 565493651079937 3 49 rfl b81 b80 (lower (l := 3) b74 (by decide)) trivial
lemma b83 : Bound 2560877528576 4 := branch 2560877528576 3 34 rfl b81 trivial b81 trivial
lemma b84 : Bound 565510830952193 5 := branch 565510830952193 4 11 rfl (lower (l := 4) b78 (by decide)) b82 trivial b83
lemma b85 : Bound 565493651079681 4 := branch 565493651079681 3 49 rfl b81 b75 trivial trivial
lemma b86 : Bound 565510830950145 5 := branch 565510830950145 4 10 rfl b82 trivial b85 trivial
lemma b87 : Bound 565519555104513 6 := branch 565519555104513 5 33 rfl b86 trivial (lower (l := 5) b79 (by decide)) b84
lemma b88 : Bound 565523917246211 7 := branch 565523917246211 6 26 rfl b47 b73 b87 trivial
lemma b89 : Bound 2267742928928 2 := branch 2267742928928 1 5 rfl b26 trivial b8 b30
lemma b90 : Bound 1073938432 1 := branch 1073938432 0 16 rfl (lower (l := 0) b1 (by decide)) z trivial trivial
lemma b91 : Bound 69793415200 2 := branch 69793415200 1 5 rfl b90 trivial b9 trivial
lemma b92 : Bound 68719542304 1 := branch 68719542304 0 5 rfl (lower (l := 0) b24 (by decide)) trivial z trivial
lemma b93 : Bound 2267744895008 2 := branch 2267744895008 1 21 rfl b92 trivial b30 trivial
lemma b94 : Bound 2268819816480 3 := branch 2268819816480 2 20 rfl b89 b91 b93 trivial
lemma b95 : Bound 68719673376 2 := branch 68719673376 1 5 rfl b26 trivial b61 trivial
lemma b96 : Bound 2267745026080 2 := branch 2267745026080 1 21 rfl (lower (l := 1) b95 (by decide)) trivial b30 trivial
lemma b97 : Bound 2542623981600 3 := branch 2542623981600 2 38 rfl b96 trivial trivial b89
lemma b98 : Bound 2268818767906 3 := branch 2268818767906 2 1 rfl b96 trivial b93 trivial
lemma b99 : Bound 2543697723427 4 := branch 2543697723427 3 0 rfl b94 b97 b98 trivial
lemma b100 : Bound 5368905728 2 := branch 5368905728 1 32 rfl b9 trivial b1 trivial
lemma b101 : Bound 5368905730 2 := branch 5368905730 1 32 rfl b9 b26 b2 trivial
lemma b102 : Bound 280246812675 3 := branch 280246812675 2 38 rfl b101 b100 trivial trivial
lemma b103 : Bound 274877906945 1 := branch 274877906945 0 0 rfl z trivial z trivial
lemma b104 : Bound 279172874243 2 := branch 279172874243 1 32 rfl b103 b12 trivial trivial
lemma b105 : Bound 279172874241 2 := branch 279172874241 1 32 rfl b103 trivial trivial trivial
lemma b106 : Bound 280246747139 3 := branch 280246747139 2 17 rfl b104 trivial b105 trivial
lemma b107 : Bound 348966289443 4 := branch 348966289443 3 5 rfl b102 trivial b106 trivial
lemma b108 : Bound 2199023255584 1 := branch 2199023255584 0 5 rfl z trivial trivial z
lemma b109 : Bound 68719476768 1 := branch 68719476768 0 5 rfl z trivial z trivial
lemma b110 : Bound 2267742863392 2 := branch 2267742863392 1 17 rfl b109 trivial trivial b28
lemma b111 : Bound 2272037896224 2 := branch 2272037896224 1 32 rfl (lower (l := 1) b110 (by decide)) trivial b108 trivial
lemma b112 : Bound 2267742732320 1 := branch 2267742732320 0 41 rfl (lower (l := 0) b28 (by decide)) z trivial trivial
lemma b113 : Bound 2272037765152 2 := branch 2272037765152 1 32 rfl b112 trivial b108 trivial
lemma b114 : Bound 2273112686624 3 := branch 2273112686624 2 20 rfl b111 trivial b113 trivial
lemma b115 : Bound 2542621884448 3 := branch 2542621884448 2 20 rfl b89 trivial trivial b89
lemma b116 : Bound 2200097128448 1 := branch 2200097128448 0 41 rfl (lower (l := 0) b1 (by decide)) trivial z trivial
lemma b117 : Bound 2204392095746 2 := branch 2204392095746 1 32 rfl b116 b8 trivial trivial
lemma b118 : Bound 2273111638050 3 := branch 2273111638050 2 5 rfl b101 trivial b117 b65
lemma b119 : Bound 2547990593571 4 := branch 2547990593571 3 0 rfl b114 b115 b118 trivial
lemma b120 : Bound 72916736868387 5 := branch 72916736868387 4 46 rfl b119 trivial b107 trivial
lemma b121 : Bound 72916938194979 5 := branch 72916938194979 4 27 rfl (lower (l := 4) b120 (by decide)) b99 trivial trivial
lemma b122 : Bound 1077084160 2 := branch 1077084160 1 21 rfl b90 b26 trivial trivial
lemma b123 : Bound 1074855936 2 := branch 1074855936 1 16 rfl b4 trivial trivial trivial
lemma b124 : Bound 2200100339744 3 := branch 2200100339744 2 5 rfl b122 trivial trivial b123
lemma b125 : Bound 2268819816992 3 := branch 2268819816992 2 9 rfl (lower (l := 2) b124 (by decide)) trivial b11 trivial
lemma b126 : Bound 2199023452192 2 := branch 2199023452192 1 5 rfl b26 trivial trivial b24
lemma b127 : Bound 196640 2 := branch 196640 1 5 rfl b26 trivial trivial trivial
lemma b128 : Bound 2199026597920 3 := branch 2199026597920 2 20 rfl b126 b127 trivial trivial
lemma b129 : Bound 2542623982112 3 := branch 2542623982112 2 9 rfl (lower (l := 2) b128 (by decide)) trivial b14 b96
lemma b130 : Bound 2543697723939 4 := branch 2543697723939 3 0 rfl b125 b129 b98 trivial
lemma b131 : Bound 5368905731 2 := branch 5368905731 1 0 rfl (lower (l := 1) b100 (by decide)) b26 trivial trivial
lemma b132 : Bound 280246813187 3 := branch 280246813187 2 9 rfl b131 trivial trivial b101
lemma b133 : Bound 348966289955 4 := branch 348966289955 3 5 rfl b132 trivial b106 trivial
lemma b134 : Bound 2200098045984 2 := branch 2200098045984 1 5 rfl b4 trivial trivial b4
lemma b135 : Bound 1074921472 1 := branch 1074921472 0 20 rfl (lower (l := 0) b61 (by decide)) trivial z trivial
lemma b136 : Bound 2200098177056 2 := branch 2200098177056 1 5 rfl b135 trivial trivial b4
lemma b137 : Bound 2204393209888 3 := branch 2204393209888 2 32 rfl b136 trivial b134 trivial
lemma b138 : Bound 2199023255552 1 := branch 2199023255552 0 41 rfl z trivial trivial trivial
lemma b139 : Bound 2200098177024 2 := branch 2200098177024 1 20 rfl b8 trivial b138 trivial
lemma b140 : Bound 2204393144320 3 := branch 2204393144320 2 32 rfl b139 trivial trivial trivial
lemma b141 : Bound 2273112687136 4 := branch 2273112687136 3 9 rfl b137 trivial b140 trivial
lemma b142 : Bound 2267742929440 2 := branch 2267742929440 1 9 rfl (lower (l := 1) b126 (by decide)) trivial b8 trivial
lemma b143 : Bound 2542621884960 3 := branch 2542621884960 2 20 rfl b142 trivial trivial b89
lemma b144 : Bound 2547990594083 4 := branch 2547990594083 3 0 rfl (lower (l := 3) b141 (by decide)) b143 b118 trivial
lemma b145 : Bound 72916736868899 5 := branch 72916736868899 4 46 rfl b144 trivial b133 trivial
lemma b146 : Bound 72916938195491 5 := branch 72916938195491 4 27 rfl (lower (l := 4) b145 (by decide)) b130 trivial trivial
lemma b147 : Bound 72934118064931 6 := branch 72934118064931 5 34 rfl b146 b121 trivial trivial
lemma b148 : Bound 562955322327043 3 := branch 562955322327043 2 49 rfl b101 b100 trivial trivial
lemma b149 : Bound 562955322327298 3 := branch 562955322327298 2 49 rfl b101 trivial b101 trivial
lemma b150 : Bound 563230200234755 4 := branch 563230200234755 3 9 rfl b148 b102 trivial b149
lemma b151 : Bound 280246747138 3 := branch 280246747138 2 38 rfl b62 trivial trivial trivial
lemma b152 : Bound 563230200168707 4 := branch 563230200168707 3 8 rfl b106 trivial trivial b151
lemma b153 : Bound 563298919711523 5 := branch 563298919711523 4 5 rfl b150 trivial b152 trivial
lemma b154 : Bound 2273112687392 4 := branch 2273112687392 3 8 rfl b114 b137 trivial trivial
lemma b155 : Bound 4294967298 1 := branch 4294967298 0 32 rfl z z trivial trivial
lemma b156 : Bound 4295163906 2 := branch 4295163906 1 17 rfl b155 b15 trivial trivial
lemma b157 : Bound 4295032832 1 := branch 4295032832 0 32 rfl z trivial z trivial
lemma b158 : Bound 5369954306 2 := branch 5369954306 1 20 rfl (lower (l := 1) b156 (by decide)) trivial b157 trivial
lemma b159 : Bound 4295032834 1 := branch 4295032834 0 16 rfl (lower (l := 0) b15 (by decide)) trivial z trivial
lemma b160 : Bound 5369823234 2 := branch 5369823234 1 20 rfl b159 trivial b157 trivial
lemma b161 : Bound 2204393209890 3 := branch 2204393209890 2 5 rfl b158 trivial trivial b160
lemma b162 : Bound 2473902342144 2 := branch 2473902342144 1 20 rfl b8 trivial trivial b8
lemma b163 : Bound 275952697344 1 := branch 275952697344 0 38 rfl (lower (l := 0) b1 (by decide)) trivial trivial z
lemma b164 : Bound 2474976083968 2 := branch 2474976083968 1 41 rfl b163 trivial b5 trivial
lemma b165 : Bound 2479271051266 3 := branch 2479271051266 2 32 rfl b164 b162 trivial trivial
lemma b166 : Bound 2547990594082 4 := branch 2547990594082 3 9 rfl b161 trivial b165 b118
lemma b167 : Bound 565497944015651 5 := branch 565497944015651 4 49 rfl b166 b154 b119 trivial
lemma b168 : Bound 635866690290467 6 := branch 635866690290467 5 46 rfl b167 trivial b153 trivial
lemma b169 : Bound 72933916738339 6 := branch 72933916738339 5 34 rfl b145 b120 trivial trivial
lemma b170 : Bound 280246813186 3 := branch 280246813186 2 9 rfl b101 trivial trivial b101
lemma b171 : Bound 348966289954 4 := branch 348966289954 3 5 rfl b170 trivial b151 trivial
lemma b172 : Bound 72916736868898 5 := branch 72916736868898 4 46 rfl b166 trivial b171 trivial
lemma b173 : Bound 72933916739106 6 := branch 72933916739106 5 34 rfl b172 trivial b172 trivial
lemma b174 : Bound 635883870162723 7 := branch 635883870162723 6 11 rfl b169 b168 trivial b173
lemma b175 : Bound 2268819817248 4 := branch 2268819817248 3 8 rfl b94 b124 trivial trivial
lemma b176 : Bound 274877972992 2 := branch 274877972992 1 16 rfl b40 trivial trivial trivial
lemma b177 : Bound 343597449760 2 := branch 343597449760 1 5 rfl (lower (l := 1) b176 (by decide)) trivial b12 trivial
lemma b178 : Bound 2542622802464 3 := branch 2542622802464 2 21 rfl b177 trivial b41 trivial
lemma b179 : Bound 2543697723938 4 := branch 2543697723938 3 1 rfl b129 trivial b178 trivial
lemma b180 : Bound 565493651145507 5 := branch 565493651145507 4 49 rfl b179 b175 b99 trivial
lemma b181 : Bound 70368744177664 1 := branch 70368744177664 0 46 rfl z trivial trivial trivial
lemma b182 : Bound 70368747323392 1 := branch 70368747323392 0 20 rfl (lower (l := 0) b181 (by decide)) z trivial trivial
lemma b183 : Bound 70368746274816 1 := branch 70368746274816 0 21 rfl z trivial trivial z
lemma b184 : Bound 70369821196288 2 := branch 70369821196288 1 17 rfl b182 trivial b183 trivial
lemma b185 : Bound 72568844451840 2 := branch 72568844451840 1 46 rfl (lower (l := 1) b139 (by decide)) trivial b9 trivial
lemma b186 : Bound 72637563928608 3 := branch 72637563928608 2 36 rfl b185 b184 trivial trivial
lemma b187 : Bound 70369818968064 2 := branch 70369818968064 1 46 rfl b4 trivial trivial trivial
lemma b188 : Bound 72568844451872 3 := branch 72568844451872 2 5 rfl b184 trivial trivial b187
lemma b189 : Bound 72637563929376 4 := branch 72637563929376 3 8 rfl b186 b188 trivial trivial
lemma b190 : Bound 69793349664 2 := branch 69793349664 1 5 rfl b9 trivial b9 trivial
lemma b191 : Bound 2268816605216 2 := branch 2268816605216 1 30 rfl b112 trivial b109 trivial
lemma b192 : Bound 72637562880032 3 := branch 72637562880032 2 46 rfl b191 trivial b190 trivial
lemma b193 : Bound 72912441835553 4 := branch 72912441835553 3 0 rfl b186 trivial b192 trivial
lemma b194 : Bound 343597384224 2 := branch 343597384224 1 5 rfl b40 trivial b12 trivial
lemma b195 : Bound 344671257120 3 := branch 344671257120 2 17 rfl b194 trivial b194 trivial
lemma b196 : Bound 2543695561248 3 := branch 2543695561248 2 9 rfl b136 trivial b164 b191
lemma b197 : Bound 72912441836064 4 := branch 72912441836064 3 46 rfl b196 trivial b195 trivial
lemma b198 : Bound 635862395257633 5 := branch 635862395257633 4 49 rfl b197 b189 b193 trivial
lemma b199 : Bound 635866757399331 6 := branch 635866757399331 5 26 rfl b180 trivial b198 b167
lemma b200 : Bound 72573206593568 4 := branch 72573206593568 3 26 rfl b124 trivial b188 b137
lemma b201 : Bound 72573206528000 3 := branch 72573206528000 2 26 rfl b11 trivial b185 (lower (l := 2) b140 (by decide))
lemma b202 : Bound 72641926070816 4 := branch 72641926070816 3 9 rfl (lower (l := 3) b200 (by decide)) trivial b201 trivial
lemma b203 : Bound 72916803977762 5 := branch 72916803977762 4 26 rfl b179 trivial b197 b166
lemma b204 : Bound 635866757399075 5 := branch 635866757399075 4 49 rfl (lower (l := 4) b203 (by decide)) b202 trivial trivial
lemma b205 : Bound 635883937269539 6 := branch 635883937269539 5 10 rfl (lower (l := 5) b199 (by decide)) trivial b204 trivial
lemma b206 : Bound 635892661423907 7 := branch 635892661423907 6 33 rfl b205 trivial b147 (lower (l := 6) b174 (by decide))
lemma b207 : Bound 635927021162291 8 := branch 635927021162291 7 35 rfl b206 trivial b88 trivial
lemma b208 : Bound 70368744177680 1 := branch 70368744177680 0 4 rfl z trivial trivial z
lemma b209 : Bound 72567767433264 2 := branch 72567767433264 1 41 rfl b208 b181 trivial trivial
lemma b210 : Bound 72567769530416 2 := branch 72567769530416 1 4 rfl b10 b183 trivial b108
lemma b211 : Bound 72568844320816 3 := branch 72568844320816 2 30 rfl b210 trivial trivial b209
lemma b212 : Bound 72568844451856 3 := branch 72568844451856 2 4 rfl b11 trivial trivial b139
lemma b213 : Bound 72637563928624 3 := branch 72637563928624 2 36 rfl (lower (l := 2) b212 (by decide)) b184 trivial trivial
lemma b214 : Bound 72641858961456 4 := branch 72641858961456 3 32 rfl b213 trivial b211 trivial
lemma b215 : Bound 72568844451888 3 := branch 72568844451888 2 4 rfl b11 b184 trivial b136
lemma b216 : Bound 72573139484720 4 := branch 72573139484720 3 32 rfl b215 trivial b211 trivial
lemma b217 : Bound 72641858962224 5 := branch 72641858962224 4 8 rfl b214 b216 trivial trivial
lemma b218 : Bound 5369954304 2 := branch 5369954304 1 32 rfl b135 trivial b4 trivial
lemma b219 : Bound 274879152128 2 := branch 274879152128 1 20 rfl b26 trivial trivial b26
lemma b220 : Bound 280247861251 3 := branch 280247861251 2 0 rfl b218 b219 b101 trivial
lemma b221 : Bound 70648994136067 4 := branch 70648994136067 3 46 rfl b220 trivial b102 trivial
lemma b222 : Bound 72916736868403 5 := branch 72916736868403 4 4 rfl b55 b221 trivial b119
lemma b223 : Bound 70374116229122 3 := branch 70374116229122 2 46 rfl b158 trivial b101 trivial
lemma b224 : Bound 70374115180546 3 := branch 70374115180546 2 21 rfl b101 trivial trivial b101
lemma b225 : Bound 70648994136578 4 := branch 70648994136578 3 9 rfl b223 trivial trivial b224
lemma b226 : Bound 72916736868914 5 := branch 72916736868914 4 4 rfl b67 b225 trivial b166
lemma b227 : Bound 635866690290483 6 := branch 635866690290483 5 49 rfl b226 b217 b222 trivial
lemma b228 : Bound 70369821065216 2 := branch 70369821065216 1 46 rfl b4 trivial b1 trivial
lemma b229 : Bound 70374116229120 3 := branch 70374116229120 2 32 rfl b184 trivial b228 trivial
lemma b230 : Bound 70368747520000 2 := branch 70368747520000 1 17 rfl b182 b182 trivial trivial
lemma b231 : Bound 70374116229123 3 := branch 70374116229123 2 0 rfl (lower (l := 2) b229 (by decide)) b230 trivial trivial
lemma b232 : Bound 70648994136579 4 := branch 70648994136579 3 9 rfl b231 trivial trivial b224
lemma b233 : Bound 72916736868915 5 := branch 72916736868915 4 4 rfl b70 b232 trivial b144
lemma b234 : Bound 72933916738355 6 := branch 72933916738355 5 34 rfl b233 b222 trivial trivial
lemma b235 : Bound 72933916739122 6 := branch 72933916739122 5 34 rfl b226 trivial b226 trivial
lemma b236 : Bound 635883870162739 7 := branch 635883870162739 6 11 rfl b234 b227 trivial b235
lemma b237 : Bound 635918229901115 8 := branch 635918229901115 7 3 rfl b236 trivial trivial b174
lemma b238 : Bound 3 1 := branch 3 0 0 rfl z z trivial trivial
lemma b239 : Bound 562949953421315 1 := branch 562949953421315 0 49 rfl (lower (l := 0) b15 (by decide)) z trivial trivial
lemma b240 : Bound 562949953422083 2 := branch 562949953422083 1 9 rfl b239 b238 trivial trivial
lemma b241 : Bound 563224831329024 2 := branch 563224831329024 1 49 rfl b40 trivial b12 trivial
lemma b242 : Bound 768 1 := branch 768 0 9 rfl z z trivial trivial
lemma b243 : Bound 563224831329025 2 := branch 563224831329025 1 49 rfl b40 b242 b103 trivial
lemma b244 : Bound 563225905070851 3 := branch 563225905070851 2 30 rfl b243 b241 trivial trivial
lemma b245 : Bound 563225908216579 3 := branch 563225908216579 2 21 rfl (lower (l := 2) b244 (by decide)) b240 trivial trivial
lemma b246 : Bound 563224831329027 2 := branch 563224831329027 1 1 rfl (lower (l := 1) b241 (by decide)) b242 trivial trivial
lemma b247 : Bound 563224834474755 3 := branch 563224834474755 2 21 rfl b246 b240 trivial trivial
lemma b248 : Bound 563225908413187 4 := branch 563225908413187 3 16 rfl b245 b247 trivial trivial
lemma b249 : Bound 565493651145523 5 := branch 565493651145523 4 4 rfl b44 b248 trivial trivial
lemma b250 : Bound 72637563929392 4 := branch 72637563929392 3 8 rfl b213 b215 trivial trivial
lemma b251 : Bound 68719476784 1 := branch 68719476784 0 4 rfl (lower (l := 0) b28 (by decide)) z trivial trivial
lemma b252 : Bound 70437465751600 2 := branch 70437465751600 1 21 rfl b251 trivial trivial b109
lemma b253 : Bound 72567769530384 2 := branch 72567769530384 1 4 rfl b10 trivial trivial b138
lemma b254 : Bound 72636489007152 2 := branch 72636489007152 1 36 rfl (lower (l := 1) b253 (by decide)) b183 trivial trivial
lemma b255 : Bound 72637562880048 3 := branch 72637562880048 2 30 rfl b254 trivial b252 trivial
lemma b256 : Bound 72912441835569 4 := branch 72912441835569 3 0 rfl b213 trivial b255 trivial
lemma b257 : Bound 72843722358800 3 := branch 72843722358800 2 4 rfl b59 trivial trivial b164
lemma b258 : Bound 72912441836080 4 := branch 72912441836080 3 9 rfl b215 trivial b257 b255
lemma b259 : Bound 635862395257649 5 := branch 635862395257649 4 49 rfl b258 b250 b256 trivial
lemma b260 : Bound 635866757399347 6 := branch 635866757399347 5 26 rfl b249 trivial b259 b167
lemma b261 : Bound 275954794499 2 := branch 275954794499 1 21 rfl (lower (l := 1) b3 (by decide)) b238 trivial trivial
lemma b262 : Bound 274877906947 1 := branch 274877906947 0 0 rfl z (lower (l := 0) b12 (by decide)) (lower (l := 0) b15 (by decide)) trivial
lemma b263 : Bound 274881052675 2 := branch 274881052675 1 21 rfl b262 b238 trivial trivial
lemma b264 : Bound 275954991107 3 := branch 275954991107 2 16 rfl b261 b263 trivial trivial
lemma b265 : Bound 2543697723443 4 := branch 2543697723443 3 4 rfl (lower (l := 3) b19 (by decide)) b264 trivial trivial
lemma b266 : Bound 72916803977267 5 := branch 72916803977267 4 26 rfl b265 trivial b256 b119
lemma b267 : Bound 3342336 2 := branch 3342336 1 20 rfl b26 b26 trivial trivial
lemma b268 : Bound 1077084163 3 := branch 1077084163 2 0 rfl b122 b267 trivial trivial
lemma b269 : Bound 1073938434 2 := branch 1073938434 1 16 rfl b2 b15 trivial trivial
lemma b270 : Bound 1076035586 3 := branch 1076035586 2 21 rfl b269 trivial trivial trivial
lemma b271 : Bound 275954991619 4 := branch 275954991619 3 9 rfl b268 trivial trivial b270
lemma b272 : Bound 2543697723955 5 := branch 2543697723955 4 4 rfl b36 b271 trivial trivial
lemma b273 : Bound 72637563929136 4 := branch 72637563929136 3 9 rfl b215 trivial b212 trivial
lemma b274 : Bound 72912441836081 4 := branch 72912441836081 3 0 rfl (lower (l := 3) b273 (by decide)) trivial b255 trivial
lemma b275 : Bound 72916803977779 5 := branch 72916803977779 4 26 rfl (lower (l := 4) b272 (by decide)) trivial b274 b144
lemma b276 : Bound 72933983847219 6 := branch 72933983847219 5 34 rfl b275 b266 trivial trivial
lemma b277 : Bound 196610 2 := branch 196610 1 1 rfl b26 trivial trivial trivial
lemma b278 : Bound 1077084162 3 := branch 1077084162 2 21 rfl b269 b277 trivial trivial
lemma b279 : Bound 275954991618 4 := branch 275954991618 3 9 rfl b278 trivial trivial b270
lemma b280 : Bound 2543697723954 5 := branch 2543697723954 4 4 rfl b43 b279 trivial trivial
lemma b281 : Bound 72916803977778 5 := branch 72916803977778 4 26 rfl (lower (l := 4) b280 (by decide)) trivial b258 b166
lemma b282 : Bound 72933983847986 6 := branch 72933983847986 5 34 rfl b281 trivial b281 trivial
lemma b283 : Bound 635883937271603 7 := branch 635883937271603 6 11 rfl b276 b260 trivial b282
lemma b284 : Bound 565515193091843 6 := branch 565515193091843 5 26 rfl b46 trivial b86 trivial
lemma b285 : Bound 635918297007923 7 := branch 635918297007923 6 35 rfl b205 trivial b284 trivial
lemma b286 : Bound 72916803977251 5 := branch 72916803977251 4 26 rfl b99 trivial b193 b119
lemma b287 : Bound 72637563929120 3 := branch 72637563929120 2 9 rfl (lower (l := 2) b188 (by decide)) trivial b185 trivial
lemma b288 : Bound 72912441836065 4 := branch 72912441836065 3 0 rfl b287 trivial b192 trivial
lemma b289 : Bound 72916803977763 5 := branch 72916803977763 4 26 rfl b130 trivial b288 b144
lemma b290 : Bound 72933983847203 6 := branch 72933983847203 5 34 rfl b289 b286 trivial trivial
lemma b291 : Bound 635892527206179 7 := branch 635892527206179 6 33 rfl b205 trivial b290 trivial
lemma b292 : Bound 635926886944571 8 := branch 635926886944571 7 3 rfl b283 trivial b285 b291
lemma b293 : Bound 671111393251131 9 := branch 671111393251131 8 45 rfl b292 trivial trivial b237
lemma b294 : Bound 672210904878911 9 := branch 672210904878911 8 40 rfl (lower (l := 8) b293 (by decide)) b207 trivial trivial
lemma b295 : Bound 671068443578163 8 := branch 671068443578163 7 45 rfl b283 trivial trivial b236
lemma b296 : Bound 671111393251135 9 := branch 671111393251135 8 2 rfl b207 b295 trivial b292
lemma b297 : Bound 672210909073215 10 := branch 672210909073215 9 22 rfl b296 trivial trivial b293
lemma b298 : Bound 812948405817151 10 := branch 812948405817151 9 47 rfl (lower (l := 9) b297 (by decide)) trivial trivial b294
lemma b299 : Bound 672210905665343 10 := branch 672210905665343 9 19 rfl b294 b294 trivial trivial
lemma b300 : Bound 812948397952831 11 := branch 812948397952831 10 47 rfl b297 trivial b297 trivial
lemma b301 : Bound 1094423383314239 11 := branch 1094423383314239 10 48 rfl (lower (l := 10) b300 (by decide)) b298 b299 trivial
lemma b302 : Bound 671111405834047 10 := branch 671111405834047 9 23 rfl b296 b296 trivial trivial
lemma b303 : Bound 671111397445439 10 := branch 671111397445439 9 22 rfl b296 trivial trivial trivial
lemma b304 : Bound 952586382544703 10 := branch 952586382544703 9 48 rfl (lower (l := 9) b303 (by decide)) trivial b296 trivial
lemma b305 : Bound 952586383331135 11 := branch 952586383331135 10 19 rfl b304 b302 trivial trivial
lemma b306 : Bound 1094423383363391 12 := branch 1094423383363391 11 14 rfl b301 b305 trivial trivial
lemma b307 : Bound 635875481551667 7 := branch 635875481551667 6 33 rfl b260 trivial trivial b227
lemma b308 : Bound 635875481551651 7 := branch 635875481551651 6 33 rfl b199 trivial trivial b168
lemma b309 : Bound 635910378160947 8 := branch 635910378160947 7 29 rfl b307 trivial trivial b308
lemma b310 : Bound 72916938194995 5 := branch 72916938194995 4 27 rfl (lower (l := 4) b222 (by decide)) b265 trivial trivial
lemma b311 : Bound 2200100339760 3 := branch 2200100339760 2 4 rfl b22 b122 trivial trivial
lemma b312 : Bound 72573340811312 4 := branch 72573340811312 3 27 rfl (lower (l := 3) b216 (by decide)) b311 trivial trivial
lemma b313 : Bound 2199026597936 3 := branch 2199026597936 2 4 rfl b27 b267 trivial trivial
lemma b314 : Bound 48 1 := branch 48 0 4 rfl z z trivial trivial
lemma b315 : Bound 72567770578992 2 := branch 72567770578992 1 20 rfl (lower (l := 1) b209 (by decide)) b314 trivial trivial
lemma b316 : Bound 70368747323440 2 := branch 70368747323440 1 5 rfl b182 b21 trivial trivial
lemma b317 : Bound 72567770775600 3 := branch 72567770775600 2 16 rfl b315 b316 trivial trivial
lemma b318 : Bound 2199157669920 3 := branch 2199157669920 2 27 rfl b126 trivial trivial trivial
lemma b319 : Bound 2199158718496 4 := branch 2199158718496 3 20 rfl b318 trivial trivial trivial
lemma b320 : Bound 72567972102192 4 := branch 72567972102192 3 26 rfl b313 b317 trivial (lower (l := 3) b319 (by decide))
lemma b321 : Bound 72573340811315 5 := branch 72573340811315 4 0 rfl b312 b320 trivial trivial
lemma b322 : Bound 72916938195763 6 := branch 72916938195763 5 8 rfl b310 b321 trivial trivial
lemma b323 : Bound 72573139484723 4 := branch 72573139484723 3 0 rfl (lower (l := 3) b216 (by decide)) b317 trivial trivial
lemma b324 : Bound 72916736869171 5 := branch 72916736869171 4 8 rfl (lower (l := 4) b222 (by decide)) b323 trivial trivial
lemma b325 : Bound 635866690292531 6 := branch 635866690292531 5 11 rfl b324 trivial trivial b226
lemma b326 : Bound 635875481553715 7 := branch 635875481553715 6 33 rfl b260 trivial b322 b325
lemma b327 : Bound 2543831876097 5 := branch 2543831876097 4 27 rfl b77 trivial trivial trivial
lemma b328 : Bound 2548194017795 5 := branch 2548194017795 4 26 rfl b36 b70 (lower (l := 4) b327 (by decide)) trivial
lemma b329 : Bound 565498013221379 5 := branch 565498013221379 4 26 rfl b45 trivial b85 trivial
lemma b330 : Bound 2548059800066 4 := branch 2548059800066 3 26 rfl (lower (l := 3) b43 (by decide)) trivial b81 trivial
lemma b331 : Bound 2556783952386 5 := branch 2556783952386 4 33 rfl b330 trivial trivial b67
lemma b332 : Bound 565506737375747 6 := branch 565506737375747 5 11 rfl b328 trivial b329 b331
lemma b333 : Bound 72925528130082 6 := branch 72925528130082 5 33 rfl b203 trivial trivial b172
lemma b334 : Bound 635875481553443 6 := branch 635875481553443 5 11 rfl b146 trivial b204 (lower (l := 5) b333 (by decide))
lemma b335 : Bound 635909841291827 7 := branch 635909841291827 6 35 rfl b334 trivial b332 trivial
lemma b336 : Bound 72925528131619 6 := branch 72925528131619 5 11 rfl b121 trivial b286 trivial
lemma b337 : Bound 635892661422883 7 := branch 635892661422883 6 34 rfl b334 b336 trivial trivial
lemma b338 : Bound 635927558032179 8 := branch 635927558032179 7 29 rfl b326 trivial b335 b337
lemma b339 : Bound 636064996986675 9 := branch 636064996986675 8 37 rfl b338 b309 trivial trivial
lemma b340 : Bound 636004129247027 7 := branch 636004129247027 6 37 rfl b325 b227 trivial trivial
lemma b341 : Bound 635866690292275 6 := branch 635866690292275 5 11 rfl b233 trivial trivial b226
lemma b342 : Bound 636004129245747 7 := branch 636004129245747 6 37 rfl b341 trivial trivial trivial
lemma b343 : Bound 636021845987123 8 := branch 636021845987123 7 29 rfl b340 trivial b342 trivial
lemma b344 : Bound 72933916738082 6 := branch 72933916738082 5 34 rfl b172 trivial trivial trivial
lemma b345 : Bound 635883870161699 7 := branch 635883870161699 6 11 rfl b169 trivial trivial b344
lemma b346 : Bound 636021309116195 7 := branch 636021309116195 6 37 rfl (lower (l := 6) b345 (by decide)) b168 trivial trivial
lemma b347 : Bound 636056205725499 8 := branch 636056205725499 7 3 rfl (lower (l := 7) b343 (by decide)) trivial trivial b346
lemma b348 : Bound 635867294270259 7 := branch 635867294270259 6 29 rfl b260 trivial trivial trivial
lemma b349 : Bound 635901654008627 7 := branch 635901654008627 6 29 rfl b260 trivial trivial b199
lemma b350 : Bound 635910243943227 8 := branch 635910243943227 7 33 rfl b349 b348 trivial trivial
lemma b351 : Bound 72573206593584 4 := branch 72573206593584 3 26 rfl b311 trivial b215 b137
lemma b352 : Bound 2199024500768 3 := branch 2199024500768 2 20 rfl b126 trivial trivial trivial
lemma b353 : Bound 72567837884464 4 := branch 72567837884464 3 26 rfl b313 trivial trivial b352
lemma b354 : Bound 72573206593587 5 := branch 72573206593587 4 0 rfl b351 b353 trivial trivial
lemma b355 : Bound 72916803978035 6 := branch 72916803978035 5 8 rfl b266 b354 trivial trivial
lemma b356 : Bound 635866757401395 6 := branch 635866757401395 5 11 rfl (lower (l := 5) b355 (by decide)) trivial trivial b281
lemma b357 : Bound 635866757401139 6 := branch 635866757401139 5 11 rfl b275 trivial trivial b281
lemma b358 : Bound 635884474141491 7 := branch 635884474141491 6 29 rfl b356 trivial b357 trivial
lemma b359 : Bound 72934520718131 6 := branch 72934520718131 5 29 rfl (lower (l := 5) b355 (by decide)) trivial b275 trivial
lemma b360 : Bound 72968880456507 7 := branch 72968880456507 6 3 rfl b359 trivial trivial b290
lemma b361 : Bound 635901117137459 6 := branch 635901117137459 5 35 rfl b204 trivial b329 trivial
lemma b362 : Bound 635883937268515 6 := branch 635883937268515 5 34 rfl b204 b286 trivial trivial
lemma b363 : Bound 635918833877811 7 := branch 635918833877811 6 29 rfl b260 trivial b361 b362
lemma b364 : Bound 635927423814459 8 := branch 635927423814459 7 33 rfl b363 b358 b360 trivial
lemma b365 : Bound 636064862768955 9 := branch 636064862768955 8 37 rfl b364 b350 trivial trivial
lemma b366 : Bound 671249369075515 9 := branch 671249369075515 8 45 rfl (lower (l := 8) b365 (by decide)) trivial trivial b347
lemma b367 : Bound 672348880703295 10 := branch 672348880703295 9 40 rfl b366 b339 trivial trivial
lemma b368 : Bound 635875481554739 7 := branch 635875481554739 6 10 rfl (lower (l := 6) b307 (by decide)) b322 trivial trivial
lemma b369 : Bound 635927558033203 8 := branch 635927558033203 7 29 rfl b368 trivial b335 b206
lemma b370 : Bound 636065001180979 9 := branch 636065001180979 8 22 rfl b369 trivial b338 trivial
lemma b371 : Bound 671051263705907 7 := branch 671051263705907 6 45 rfl b260 trivial trivial b227
lemma b372 : Bound 671051129488183 7 := branch 671051129488183 6 2 rfl b260 trivial trivial b260
lemma b373 : Bound 671059853640511 8 := branch 671059853640511 7 3 rfl b371 b307 b372 trivial
lemma b374 : Bound 108101310284595 6 := branch 108101310284595 5 45 rfl (lower (l := 5) b355 (by decide)) trivial trivial b324
lemma b375 : Bound 108101310284607 7 := branch 108101310284607 6 3 rfl b374 b322 trivial trivial
lemma b376 : Bound 671059853643583 8 := branch 671059853643583 7 10 rfl (lower (l := 7) b373 (by decide)) b375 trivial trivial
lemma b377 : Bound 72951297933875 6 := branch 72951297933875 5 35 rfl b146 trivial b328 trivial
lemma b378 : Bound 108101310284339 6 := branch 108101310284339 5 45 rfl b275 trivial trivial b233
lemma b379 : Bound 108101310284327 6 := branch 108101310284327 5 2 rfl b146 trivial trivial b289
lemma b380 : Bound 108135670022719 7 := branch 108135670022719 6 3 rfl b378 b377 trivial b379
lemma b381 : Bound 671085489226295 7 := branch 671085489226295 6 2 rfl b361 trivial trivial b361
lemma b382 : Bound 108101310284338 6 := branch 108101310284338 5 45 rfl b281 trivial trivial b226
lemma b383 : Bound 72951096607282 5 := branch 72951096607282 4 35 rfl (lower (l := 4) b172 (by decide)) trivial b67 trivial
lemma b384 : Bound 72951096607294 6 := branch 72951096607294 5 2 rfl b383 b226 trivial trivial
lemma b385 : Bound 72951163716146 5 := branch 72951163716146 4 35 rfl (lower (l := 4) b203 (by decide)) trivial b330 trivial
lemma b386 : Bound 108135535804982 6 := branch 108135535804982 5 2 rfl b385 trivial trivial b385
lemma b387 : Bound 108144259957310 7 := branch 108144259957310 6 33 rfl b386 b382 trivial b384
lemma b388 : Bound 671094213380671 8 := branch 671094213380671 7 11 rfl b380 trivial b381 b387
lemma b389 : Bound 671077033512743 8 := branch 671077033512743 7 2 rfl b206 trivial trivial b291
lemma b390 : Bound 671111930122047 9 := branch 671111930122047 8 29 rfl b376 trivial b388 b389
lemma b391 : Bound 672348884897599 10 := branch 672348884897599 9 40 rfl b366 b370 trivial b390
lemma b392 : Bound 813086381641535 11 := branch 813086381641535 10 47 rfl b391 trivial trivial b367
lemma b393 : Bound 672348881489727 11 := branch 672348881489727 10 19 rfl b367 b367 trivial trivial
lemma b394 : Bound 813086373777215 11 := branch 813086373777215 10 47 rfl b391 trivial b391 trivial
lemma b395 : Bound 1094561359138623 12 := branch 1094561359138623 11 48 rfl b394 b392 b393 trivial
lemma b396 : Bound 635866690290471 7 := branch 635866690290471 6 2 rfl b168 trivial trivial trivial
lemma b397 : Bound 671051129488167 7 := branch 671051129488167 6 2 rfl b199 trivial trivial b199
lemma b398 : Bound 671059853640487 8 := branch 671059853640487 7 33 rfl b397 trivial trivial b396
lemma b399 : Bound 671094750249791 9 := branch 671094750249791 8 29 rfl b373 trivial trivial b398
lemma b400 : Bound 671051263707955 7 := branch 671051263707955 6 11 rfl b374 trivial trivial b382
lemma b401 : Bound 671059853642559 8 := branch 671059853642559 7 3 rfl b400 b326 b372 trivial
lemma b402 : Bound 635892527205155 7 := branch 635892527205155 6 33 rfl b362 trivial b290 trivial
lemma b403 : Bound 671077033511719 8 := branch 671077033511719 7 2 rfl b337 trivial trivial b402
lemma b404 : Bound 671111930121023 9 := branch 671111930121023 8 29 rfl b401 trivial b388 b403
lemma b405 : Bound 671249369075519 10 := branch 671249369075519 9 37 rfl b404 b399 trivial trivial
lemma b406 : Bound 671249381658431 10 := branch 671249381658431 9 23 rfl (lower (l := 9) b405 (by decide)) b390 trivial trivial
lemma b407 : Bound 671249373269823 10 := branch 671249373269823 9 22 rfl b390 trivial b404 trivial
lemma b408 : Bound 952724358369087 11 := branch 952724358369087 10 48 rfl b407 trivial b405 trivial
lemma b409 : Bound 952724359155519 11 := branch 952724359155519 10 19 rfl (lower (l := 10) b408 (by decide)) b406 trivial trivial
lemma b410 : Bound 1094561359187775 12 := branch 1094561359187775 11 14 rfl (lower (l := 11) b395 (by decide)) b409 trivial trivial
lemma b411 : Bound 1095111383437119 13 := branch 1095111383437119 12 39 rfl b410 trivial trivial b306
lemma b412 : Bound 636012920508211 8 := branch 636012920508211 7 37 rfl b326 b307 trivial trivial
lemma b413 : Bound 636065265422131 9 := branch 636065265422131 8 28 rfl b207 b412 b338 trivial
lemma b414 : Bound 635866891617075 6 := branch 635866891617075 5 27 rfl (lower (l := 5) b227 (by decide)) b249 trivial trivial
lemma b415 : Bound 72916938195507 6 := branch 72916938195507 5 27 rfl b233 b272 trivial trivial
lemma b416 : Bound 72934118064947 6 := branch 72934118064947 5 34 rfl (lower (l := 5) b415 (by decide)) b310 trivial trivial
lemma b417 : Bound 72916938195506 6 := branch 72916938195506 5 27 rfl b226 b280 trivial trivial
lemma b418 : Bound 72934118065714 7 := branch 72934118065714 6 34 rfl b417 trivial b417 trivial
lemma b419 : Bound 635884071489331 7 := branch 635884071489331 6 11 rfl b416 b414 trivial (lower (l := 6) b418 (by decide))
lemma b420 : Bound 635927021162299 8 := branch 635927021162299 7 3 rfl b419 trivial b285 b206
lemma b421 : Bound 635866891619123 7 := branch 635866891619123 6 11 rfl b322 trivial trivial b417
lemma b422 : Bound 636004330573619 7 := branch 636004330573619 6 37 rfl (lower (l := 6) b421 (by decide)) b414 trivial trivial
lemma b423 : Bound 636004196353843 7 := branch 636004196353843 6 10 rfl b260 trivial trivial b260
lemma b424 : Bound 636012920508219 8 := branch 636012920508219 7 3 rfl b422 trivial b423 trivial
lemma b425 : Bound 635875481553723 7 := branch 635875481553723 6 3 rfl (lower (l := 6) b421 (by decide)) trivial b260 trivial
lemma b426 : Bound 72951297933883 6 := branch 72951297933883 5 3 rfl (lower (l := 5) b415 (by decide)) trivial trivial b146
lemma b427 : Bound 72951096607290 6 := branch 72951096607290 5 3 rfl b226 trivial trivial b172
lemma b428 : Bound 72959887868474 6 := branch 72959887868474 5 33 rfl b385 (lower (l := 5) b417 (by decide)) trivial (lower (l := 5) b427 (by decide))
lemma b429 : Bound 635909841291835 7 := branch 635909841291835 6 11 rfl b426 trivial b361 b428
lemma b430 : Bound 635927558032187 8 := branch 635927558032187 7 29 rfl b425 trivial b429 b337
lemma b431 : Bound 636065265422139 9 := branch 636065265422139 8 28 rfl b420 b424 b430 trivial
lemma b432 : Bound 637164777049919 10 := branch 637164777049919 9 40 rfl b431 b413 trivial trivial
lemma b433 : Bound 635927826468659 8 := branch 635927826468659 7 28 rfl (lower (l := 7) b207 (by decide)) b368 trivial trivial
lemma b434 : Bound 636065269616435 9 := branch 636065269616435 8 22 rfl b433 trivial b338 trivial
lemma b435 : Bound 635927021162303 8 := branch 635927021162303 7 2 rfl (lower (l := 7) b207 (by decide)) b419 trivial trivial
lemma b436 : Bound 635866891620147 7 := branch 635866891620147 6 10 rfl b414 b322 trivial trivial
lemma b437 : Bound 635875481554751 8 := branch 635875481554751 7 2 rfl b368 b436 trivial trivial
lemma b438 : Bound 635927826468671 9 := branch 635927826468671 8 28 rfl b435 b437 trivial trivial
lemma b439 : Bound 637164781244223 10 := branch 637164781244223 9 40 rfl b431 b434 trivial b438
lemma b440 : Bound 777902277988159 11 := branch 777902277988159 10 47 rfl b439 trivial trivial b432
lemma b441 : Bound 637164777836351 11 := branch 637164777836351 10 19 rfl b432 b432 trivial trivial
lemma b442 : Bound 777902270123839 11 := branch 777902270123839 10 47 rfl b439 trivial b439 trivial
lemma b443 : Bound 1059377255485247 12 := branch 1059377255485247 11 48 rfl b442 b440 b441 trivial
lemma b444 : Bound 1095111383387967 12 := branch 1095111383387967 11 39 rfl (lower (l := 11) b395 (by decide)) trivial trivial b301
lemma b445 : Bound 1095111383400255 13 := branch 1095111383400255 12 13 rfl b444 b443 trivial trivial
lemma b446 : Bound 671111393255231 9 := branch 671111393255231 8 12 rfl b435 trivial trivial b292
lemma b447 : Bound 671609609461567 9 := branch 671609609461567 8 39 rfl b376 trivial b437 trivial
lemma b448 : Bound 671661954375487 10 := branch 671661954375487 9 28 rfl b446 b447 trivial b390
lemma b449 : Bound 635866891618867 7 := branch 635866891618867 6 11 rfl b415 trivial trivial b417
lemma b450 : Bound 635884608359219 8 := branch 635884608359219 7 29 rfl b421 trivial b449 trivial
lemma b451 : Bound 636022315749171 8 := branch 636022315749171 7 28 rfl b419 b422 (lower (l := 7) b450 (by decide)) trivial
lemma b452 : Bound 636065265422143 9 := branch 636065265422143 8 2 rfl (lower (l := 8) b413 (by decide)) b451 trivial trivial
lemma b453 : Bound 636614887018299 9 := branch 636614887018299 8 39 rfl (lower (l := 8) b365 (by decide)) trivial trivial b292
lemma b454 : Bound 671799393328959 10 := branch 671799393328959 9 12 rfl b452 trivial (lower (l := 9) b405 (by decide)) b453
lemma b455 : Bound 671799405911871 11 := branch 671799405911871 10 23 rfl b454 b448 trivial trivial
lemma b456 : Bound 671799393328955 10 := branch 671799393328955 9 12 rfl b431 trivial b366 b453
lemma b457 : Bound 672898904989503 11 := branch 672898904989503 10 15 rfl b454 trivial b456 trivial
lemma b458 : Bound 636615025434419 10 := branch 636615025434419 9 12 rfl b434 trivial b370 trivial
lemma b459 : Bound 672898909151039 11 := branch 672898909151039 10 40 rfl b456 b458 trivial b448
lemma b460 : Bound 813636405927743 12 := branch 813636405927743 11 47 rfl b459 b455 trivial b457
lemma b461 : Bound 672898905775935 12 := branch 672898905775935 11 19 rfl b457 b457 trivial trivial
lemma b462 : Bound 635927558032191 9 := branch 635927558032191 8 2 rfl b338 b450 trivial trivial
lemma b463 : Bound 671661685939007 10 := branch 671661685939007 9 39 rfl b404 trivial b462 trivial
lemma b464 : Bound 671799397523263 11 := branch 671799397523263 10 22 rfl b448 trivial b463 trivial
lemma b465 : Bound 672898909183807 11 := branch 672898909183807 10 15 rfl (lower (l := 10) b464 (by decide)) trivial b456 trivial
lemma b466 : Bound 813636398063423 12 := branch 813636398063423 11 19 rfl b465 trivial trivial b459
lemma b467 : Bound 1095111383424831 13 := branch 1095111383424831 12 48 rfl b466 b460 b461 trivial
lemma b468 : Bound 1103907476471615 14 := branch 1103907476471615 13 43 rfl b467 b411 b445 trivial
lemma b469 : Bound 812948405866303 11 := branch 812948405866303 10 14 rfl b298 b302 trivial trivial
lemma b470 : Bound 813086381690687 11 := branch 813086381690687 10 14 rfl (lower (l := 10) b392 (by decide)) b406 trivial trivial
lemma b471 : Bound 813636405940031 12 := branch 813636405940031 11 39 rfl b470 trivial trivial b469
lemma b472 : Bound 672210917461823 10 := branch 672210917461823 9 23 rfl b294 b296 trivial trivial
lemma b473 : Bound 672348893286207 10 := branch 672348893286207 9 23 rfl (lower (l := 9) b367 (by decide)) b390 trivial trivial
lemma b474 : Bound 672898917535551 11 := branch 672898917535551 10 39 rfl b473 trivial trivial b472
lemma b475 : Bound 671661954371391 10 := branch 671661954371391 9 39 rfl b390 trivial trivial b296
lemma b476 : Bound 671799393324863 10 := branch 671799393324863 9 39 rfl (lower (l := 9) b405 (by decide)) trivial trivial b296
lemma b477 : Bound 671799405907775 11 := branch 671799405907775 10 23 rfl b476 b475 trivial trivial
lemma b478 : Bound 672898917584703 12 := branch 672898917584703 11 14 rfl b474 b477 trivial trivial
lemma b479 : Bound 813636406726463 13 := branch 813636406726463 12 18 rfl b471 b478 trivial trivial
lemma b480 : Bound 636615021240115 10 := branch 636615021240115 9 12 rfl b413 trivial b339 trivial
lemma b481 : Bound 672898904956735 11 := branch 672898904956735 10 40 rfl b456 b480 trivial trivial
lemma b482 : Bound 813636405894975 12 := branch 813636405894975 11 47 rfl b459 trivial trivial b481
lemma b483 : Bound 813636405944127 12 := branch 813636405944127 11 14 rfl (lower (l := 11) b482 (by decide)) b455 trivial trivial
lemma b484 : Bound 672898917539647 11 := branch 672898917539647 10 23 rfl (lower (l := 10) b481 (by decide)) b448 trivial trivial
lemma b485 : Bound 672898917588799 12 := branch 672898917588799 11 14 rfl b484 b455 trivial trivial
lemma b486 : Bound 813636406730559 13 := branch 813636406730559 12 18 rfl b483 b485 trivial trivial
lemma b487 : Bound 831228592783167 14 := branch 831228592783167 13 44 rfl b486 trivial b479 trivial
lemma b488 : Bound 813636406681407 12 := branch 813636406681407 11 18 rfl (lower (l := 11) b482 (by decide)) b484 trivial trivial
lemma b489 : Bound 813636398030655 12 := branch 813636398030655 11 47 rfl b459 trivial b459 trivial
lemma b490 : Bound 1095111416946495 13 := branch 1095111416946495 12 25 rfl b488 trivial trivial b489
lemma b491 : Bound 1103907510017855 14 := branch 1103907510017855 13 43 rfl b467 trivial b490 b486
lemma b492 : Bound 1121499712847679 15 := branch 1121499712847679 14 24 rfl b468 b487 trivial b491
lemma b493 : Bound 636065265434419 10 := branch 636065265434419 9 12 rfl b413 b413 trivial trivial
lemma b494 : Bound 635884407032627 7 := branch 635884407032627 6 29 rfl b325 trivial b341 trivial
lemma b495 : Bound 636022114422579 8 := branch 636022114422579 7 28 rfl b236 b340 b494 trivial
lemma b496 : Bound 636021577551651 8 := branch 636021577551651 7 28 rfl b174 trivial b345 trivial
lemma b497 : Bound 636056474160955 9 := branch 636056474160955 8 3 rfl b495 trivial trivial b496
lemma b498 : Bound 636004196355891 7 := branch 636004196355891 6 37 rfl b356 b260 trivial trivial
lemma b499 : Bound 636012786290491 8 := branch 636012786290491 7 3 rfl b498 trivial b423 trivial
lemma b500 : Bound 636065131204411 9 := branch 636065131204411 8 28 rfl b292 b499 b364 trivial
lemma b501 : Bound 671249637510971 10 := branch 671249637510971 9 45 rfl b500 trivial trivial b497
lemma b502 : Bound 671249637523259 10 := branch 671249637523259 9 13 rfl (lower (l := 9) b501 (by decide)) b431 trivial trivial
lemma b503 : Bound 672349149151039 11 := branch 672349149151039 10 40 rfl b502 b493 trivial trivial
lemma b504 : Bound 671112198557503 9 := branch 671112198557503 8 28 rfl (lower (l := 8) b296 (by decide)) b376 trivial trivial
lemma b505 : Bound 672349153333055 10 := branch 672349153333055 9 40 rfl (lower (l := 9) b501 (by decide)) b434 trivial b504
lemma b506 : Bound 672349153345343 11 := branch 672349153345343 10 13 rfl b505 b439 trivial trivial
lemma b507 : Bound 813086650089279 12 := branch 813086650089279 11 47 rfl b506 trivial trivial b503
lemma b508 : Bound 671197292597055 9 := branch 671197292597055 8 37 rfl b401 b373 trivial trivial
lemma b509 : Bound 671249637510975 10 := branch 671249637510975 9 28 rfl b296 b508 b404 trivial
lemma b510 : Bound 671249650093887 10 := branch 671249650093887 9 23 rfl (lower (l := 9) b509 (by decide)) b504 trivial trivial
lemma b511 : Bound 672349149171519 11 := branch 672349149171519 10 15 rfl b509 trivial b501 trivial
lemma b512 : Bound 813086650109759 11 := branch 813086650109759 10 47 rfl b505 b510 trivial (lower (l := 10) b511 (by decide))
lemma b513 : Bound 636065278005055 10 := branch 636065278005055 9 23 rfl b452 b438 trivial trivial
lemma b514 : Bound 637164777082687 10 := branch 637164777082687 9 15 rfl b452 trivial b431 trivial
lemma b515 : Bound 777902278020927 11 := branch 777902278020927 10 47 rfl b439 b513 trivial b514
lemma b516 : Bound 635866757402419 7 := branch 635866757402419 6 10 rfl b260 b355 trivial trivial
lemma b517 : Bound 635866757400371 7 := branch 635866757400371 6 10 rfl b260 trivial trivial trivial
lemma b518 : Bound 635875347337019 8 := branch 635875347337019 7 3 rfl b516 trivial b517 trivial
lemma b519 : Bound 635927692250939 9 := branch 635927692250939 8 28 rfl b292 b518 trivial trivial
lemma b520 : Bound 636065143787323 10 := branch 636065143787323 9 23 rfl b500 b519 trivial trivial
lemma b521 : Bound 637164642864955 10 := branch 637164642864955 9 40 rfl b500 trivial b500 trivial
lemma b522 : Bound 637164647026491 10 := branch 637164647026491 9 40 rfl b500 trivial trivial b519
lemma b523 : Bound 777902143803195 11 := branch 777902143803195 10 47 rfl b522 b520 trivial b521
lemma b524 : Bound 813086650113855 12 := branch 813086650113855 11 12 rfl b515 trivial trivial b523
lemma b525 : Bound 821882743144255 12 := branch 821882743144255 11 43 rfl (lower (l := 11) b524 (by decide)) b512 trivial trivial
lemma b526 : Bound 826280789671743 13 := branch 826280789671743 12 42 rfl b525 trivial b507 trivial
lemma b527 : Bound 813086650122047 12 := branch 813086650122047 11 13 rfl b512 b515 trivial trivial
lemma b528 : Bound 817484696649535 13 := branch 817484696649535 12 42 rfl b527 trivial b507 trivial
lemma b529 : Bound 826280840003391 14 := branch 826280840003391 13 24 rfl b526 b528 trivial trivial
lemma b530 : Bound 671249637515071 10 := branch 671249637515071 9 12 rfl b452 trivial trivial b500
lemma b531 : Bound 671249637515067 10 := branch 671249637515067 9 12 rfl b431 trivial trivial b500
lemma b532 : Bound 672349149175615 11 := branch 672349149175615 10 15 rfl b530 trivial b531 trivial
lemma b533 : Bound 681145242206015 12 := branch 681145242206015 11 43 rfl b532 b511 trivial trivial
lemma b534 : Bound 685543288733503 12 := branch 685543288733503 11 42 rfl (lower (l := 11) b533 (by decide)) trivial b503 trivial
lemma b535 : Bound 672349149138751 10 := branch 672349149138751 9 40 rfl (lower (l := 9) b501 (by decide)) b413 trivial trivial
lemma b536 : Bound 672349149187903 11 := branch 672349149187903 10 14 rfl b535 b509 trivial trivial
lemma b537 : Bound 681145242222399 12 := branch 681145242222399 11 43 rfl b532 b536 b503 trivial
lemma b538 : Bound 685543289519935 13 := branch 685543289519935 12 18 rfl b534 b537 trivial trivial
lemma b539 : Bound 671249641705279 10 := branch 671249641705279 9 22 rfl b504 trivial b404 trivial
lemma b540 : Bound 672349153382207 11 := branch 672349153382207 10 14 rfl b505 b539 trivial trivial
lemma b541 : Bound 813086641721151 11 := branch 813086641721151 10 47 rfl b505 b539 trivial trivial
lemma b542 : Bound 676747199860543 11 := branch 676747199860543 10 42 rfl b505 trivial b505 trivial
lemma b543 : Bound 817484688772927 12 := branch 817484688772927 11 19 rfl b540 trivial b541 b542
lemma b544 : Bound 813086642224959 12 := branch 813086642224959 11 47 rfl b506 trivial b506 trivial
lemma b545 : Bound 635884876795699 8 := branch 635884876795699 7 28 rfl b419 b436 trivial trivial
lemma b546 : Bound 636022319943475 9 := branch 636022319943475 8 22 rfl b545 trivial b450 trivial
lemma b547 : Bound 636065269616447 10 := branch 636065269616447 9 2 rfl b434 b546 trivial trivial
lemma b548 : Bound 636065135398715 9 := branch 636065135398715 8 22 rfl (lower (l := 8) b519 (by decide)) trivial b364 trivial
lemma b549 : Bound 671249641709375 10 := branch 671249641709375 9 12 rfl (lower (l := 9) b547 (by decide)) trivial trivial b548
lemma b550 : Bound 672349153369919 11 := branch 672349153369919 10 15 rfl b549 trivial b531 trivial
lemma b551 : Bound 672349153337151 11 := branch 672349153337151 10 12 rfl b439 trivial trivial b522
lemma b552 : Bound 813086641725247 11 := branch 813086641725247 10 47 rfl (lower (l := 10) b551 (by decide)) b549 trivial trivial
lemma b553 : Bound 817484688760639 12 := branch 817484688760639 11 42 rfl b552 trivial trivial b550
lemma b554 : Bound 826280781807423 13 := branch 826280781807423 12 43 rfl b553 b543 b544 trivial
lemma b555 : Bound 1107755767168831 14 := branch 1107755767168831 13 48 rfl b554 b526 b538 trivial
lemma b556 : Bound 671249637523263 10 := branch 671249637523263 9 13 rfl (lower (l := 9) b509 (by decide)) b452 trivial trivial
lemma b557 : Bound 672349149200191 11 := branch 672349149200191 10 14 rfl (lower (l := 10) b503 (by decide)) b556 trivial trivial
lemma b558 : Bound 681145275776831 12 := branch 681145275776831 11 25 rfl b557 trivial b532 trivial
lemma b559 : Bound 672349149183807 11 := branch 672349149183807 10 15 rfl b556 trivial b502 trivial
lemma b560 : Bound 681145275760447 12 := branch 681145275760447 11 25 rfl b559 trivial b532 trivial
lemma b561 : Bound 685543322812223 13 := branch 685543322812223 12 19 rfl b558 trivial b560 trivial
lemma b562 : Bound 637164789632831 10 := branch 637164789632831 9 23 rfl (lower (l := 9) b432 (by decide)) b438 trivial trivial
lemma b563 : Bound 777902278512447 11 := branch 777902278512447 10 19 rfl b562 trivial trivial b439
lemma b564 : Bound 637164789681983 11 := branch 637164789681983 10 14 rfl b562 b513 trivial trivial
lemma b565 : Bound 782300325072703 12 := branch 782300325072703 11 42 rfl b515 trivial b563 b564
lemma b566 : Bound 672349161721663 10 := branch 672349161721663 9 23 rfl (lower (l := 9) b535 (by decide)) b504 trivial trivial
lemma b567 : Bound 813086650601279 11 := branch 813086650601279 10 19 rfl b566 trivial trivial b505
lemma b568 : Bound 672349161770815 11 := branch 672349161770815 10 14 rfl b566 b510 trivial trivial
lemma b569 : Bound 817484697161535 12 := branch 817484697161535 11 42 rfl b512 trivial b567 b568
lemma b570 : Bound 817484697173823 13 := branch 817484697173823 12 13 rfl b569 b565 trivial trivial
lemma b571 : Bound 1107755800461119 14 := branch 1107755800461119 13 48 rfl b554 trivial b561 b570
lemma b572 : Bound 1107757964984127 15 := branch 1107757964984127 14 31 rfl b571 trivial b529 b555
lemma b573 : Bound 672348880736063 10 := branch 672348880736063 9 15 rfl (lower (l := 9) b405 (by decide)) trivial b366 trivial
lemma b574 : Bound 813086381674303 11 := branch 813086381674303 10 47 rfl b391 b406 trivial b573
lemma b575 : Bound 813086373285695 11 := branch 813086373285695 10 47 rfl b391 b407 trivial trivial
lemma b576 : Bound 1094561358647103 12 := branch 1094561358647103 11 18 rfl b574 trivial trivial b575
lemma b577 : Bound 1098959405698943 13 := branch 1098959405698943 12 6 rfl b410 trivial trivial b576
lemma b578 : Bound 672348893335359 11 := branch 672348893335359 10 14 rfl b473 b406 trivial trivial
lemma b579 : Bound 813086382477119 12 := branch 813086382477119 11 18 rfl b470 b578 trivial trivial
lemma b580 : Bound 817484428201855 12 := branch 817484428201855 11 6 rfl b470 trivial trivial b574
lemma b581 : Bound 813086382165823 11 := branch 813086382165823 10 19 rfl b473 trivial trivial b391
lemma b582 : Bound 817484428726079 12 := branch 817484428726079 11 42 rfl b574 trivial b581 b578
lemma b583 : Bound 817486576471935 13 := branch 817486576471935 12 31 rfl b582 b579 b580 trivial
lemma b584 : Bound 672348884946751 11 := branch 672348884946751 10 14 rfl b391 b407 trivial trivial
lemma b585 : Bound 676746931425087 11 := branch 676746931425087 10 42 rfl b391 trivial b391 trivial
lemma b586 : Bound 817484420337471 12 := branch 817484420337471 11 19 rfl b584 trivial b575 b585
lemma b587 : Bound 1098959438991167 13 := branch 1098959438991167 12 25 rfl b582 trivial trivial b586
lemma b588 : Bound 1098961603514239 14 := branch 1098961603514239 13 24 rfl b577 b583 b587 trivial
lemma b589 : Bound 672348881522495 11 := branch 672348881522495 10 19 rfl b573 b573 trivial trivial
lemma b590 : Bound 672348884930367 10 := branch 672348884930367 9 15 rfl (lower (l := 9) b407 (by decide)) trivial b366 trivial
lemma b591 : Bound 813086373809983 11 := branch 813086373809983 10 19 rfl b590 trivial trivial b391
lemma b592 : Bound 1094561359171391 12 := branch 1094561359171391 11 48 rfl b591 b574 b589 trivial
lemma b593 : Bound 1098959405682559 13 := branch 1098959405682559 12 6 rfl b592 trivial trivial b576
lemma b594 : Bound 1107755498729343 14 := branch 1107755498729343 13 13 rfl b577 trivial b593 trivial
lemma b595 : Bound 813086382427967 11 := branch 813086382427967 10 18 rfl (lower (l := 10) b392 (by decide)) b473 trivial trivial
lemma b596 : Bound 813086381641599 12 := branch 813086381641599 11 6 rfl b392 trivial trivial trivial
lemma b597 : Bound 813088529911679 12 := branch 813088529911679 11 31 rfl b581 b595 (lower (l := 11) b596 (by decide)) trivial
lemma b598 : Bound 813088521260927 12 := branch 813088521260927 11 31 rfl b394 b394 trivial trivial
lemma b599 : Bound 1094563540176767 13 := branch 1094563540176767 12 25 rfl b597 trivial trivial b598
lemma b600 : Bound 817484428185471 12 := branch 817484428185471 11 42 rfl b574 b574 trivial trivial
lemma b601 : Bound 676746927771455 11 := branch 676746927771455 10 19 rfl b573 trivial b573 trivial
lemma b602 : Bound 817484420321087 11 := branch 817484420321087 10 42 rfl (lower (l := 10) b575 (by decide)) trivial trivial b590
lemma b603 : Bound 1098959405420351 12 := branch 1098959405420351 11 48 rfl b602 trivial b601 trivial
lemma b604 : Bound 1098961553166207 13 := branch 1098961553166207 12 31 rfl b603 b592 b600 trivial
lemma b605 : Bound 1107757679759231 14 := branch 1107757679759231 13 43 rfl b604 trivial b599 b583
lemma b606 : Bound 1125349882589055 15 := branch 1125349882589055 14 44 rfl b605 trivial b588 b594
lemma b607 : Bound 813636405895039 13 := branch 813636405895039 12 6 rfl b482 trivial trivial trivial
lemma b608 : Bound 813636406419263 12 := branch 813636406419263 11 19 rfl b484 trivial trivial b459
lemma b609 : Bound 813638554165119 13 := branch 813638554165119 12 31 rfl b608 b488 (lower (l := 12) b607 (by decide)) trivial
lemma b610 : Bound 813638545514367 13 := branch 813638545514367 12 31 rfl b489 b489 trivial trivial
lemma b611 : Bound 1095113564430207 14 := branch 1095113564430207 13 25 rfl b609 trivial trivial b610
lemma b612 : Bound 818034452455295 13 := branch 818034452455295 12 6 rfl b483 trivial trivial b460
lemma b613 : Bound 818034452979519 13 := branch 818034452979519 12 42 rfl b460 trivial b608 b485
lemma b614 : Bound 818036600725375 14 := branch 818036600725375 13 31 rfl b613 b486 b612 trivial
lemma b615 : Bound 818034452438911 13 := branch 818034452438911 12 42 rfl b460 b460 trivial trivial
lemma b616 : Bound 677296952024895 12 := branch 677296952024895 11 19 rfl b457 trivial b457 trivial
lemma b617 : Bound 813636397539135 12 := branch 813636397539135 11 47 rfl b459 b464 trivial trivial
lemma b618 : Bound 818034444574527 12 := branch 818034444574527 11 42 rfl (lower (l := 11) b617 (by decide)) trivial trivial b465
lemma b619 : Bound 1099509429673791 13 := branch 1099509429673791 12 48 rfl b618 trivial b616 trivial
lemma b620 : Bound 1099511577419647 14 := branch 1099511577419647 13 31 rfl b619 b467 b615 trivial
lemma b621 : Bound 1108307704012671 15 := branch 1108307704012671 14 43 rfl b620 trivial b611 b614
lemma b622 : Bound 1125899906842623 16 := branch 1125899906842623 15 7 rfl b572 b492 b606 b621

lemma full (x : V) : present (2^50-1) x := by
  unfold present
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true x.isLt

end CubicWitness

open CubicWitness in
theorem Conjectures.Cuts.Refute13d4c9c46859ec59bf91265f : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ), (∀ x, G.degree x = r) → 1 ≤ r →
    ∀ M : Finset (Sym2 V), (∀ e ∈ M, e ∈ G.edgeSet) → (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f) → (∀ e ∈ G.edgeSet, ∃ f ∈ M, ∃ x : V, x ∈ e ∧ x ∈ f) → ∃ D : Finset V, D.card ≤ M.card ∧ (∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y) ∧ ∀ x : V, x ∈ D ∨ ∃ y ∈ D, G.Adj x y) := by
  intro claim
  obtain ⟨D,hsize,hind,hdom⟩ := claim V G 3 cubic (by decide) M paired_edge match_disj hit
  have hlo : 16 ≤ D.card :=
    (show Bound (2^50-1) 16 from b622) D (fun x _ => full x) hind (fun x _ => hdom x)
  have hhi := hsize.trans size
  exact Nat.not_succ_le_self 15 (hlo.trans hhi)
