import Conjectures.ArxivProblems.UniqueModulus.FormalLayersLayers
import Conjectures.ArxivProblems.UniqueModulus.FormalLayersData
import Conjectures.ArxivProblems.UniqueModulus.FormalLayersTailCenters

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalLayers.Buckets
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {n s x y k : ℕ}

def xySet (n s : ℕ) :=
  (range (n-s+2) ×ˢ range (n+1)).filter fun p =>
    0 < p.1 + p.2 ∧ p.1+p.2 ≤ n ∧ (s = 2 → p.1 = 1 ∧ p.2 = 0)

lemma xySet_iff : (x,y) ∈ xySet n s ↔ x ≤ n-s+1 ∧ 0 < x+y ∧ x+y ≤ n ∧
    (s=2 → x=1 ∧ y=0) := by
  simp only [xySet,mem_filter,mem_product,mem_range]
  omega

def minUsed (s x y : ℕ) := x+(s-2)+(if 2 ≤ x+y then 1 else 0)

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {z : G}

def xy (A : Finset G) (s : ℕ) (z : G) := ((plain A s z).card,(triple A s z).card)

lemma xy_mem (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    xy A s z ∈ xySet A.card s ↔ (labels A s z).Nonempty := by
  rw [xy,xySet_iff,← card_pos,labels_card hv]
  refine ⟨fun h => h.2.1,fun h => ⟨bound_plain hv hd hs hs' z,h,labels_bound hv s z,?_⟩⟩
  rintro rfl
  exact small_pivots hd z (card_pos.mp (by rwa [labels_card hv]))

lemma xy_zero (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (h : xy A s z ∉ xySet A.card s) : xy A s z = (0,0) := by
  rw [xy_mem hv hd hs hs',← card_pos,labels_card hv] at h
  exact Prod.ext (show (plain A s z).card = 0 by omega) (show (triple A s z).card = 0 by omega)

variable [Fintype G]

def tailCount (A : Finset G) (s a b : ℕ) :=
  ((repeated A s).filter fun z => a ≤ (plain A s z).card ∧ b ≤ (triple A s z).card).card

def bucketSum (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ p ∈ xySet A.card s, f p.1 p.2 * (bucket A s p.1 p.2).card

lemma bucket_eq (A : Finset G) (s : ℕ) (p : ℕ × ℕ) :
    bucket A s p.1 p.2 = (repeated A s).filter fun z => xy A s z = p := by
  rcases p with ⟨x,y⟩
  simp only [bucket,xy,Prod.mk.injEq]

lemma bucket_reindex (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    bucketSum A s f =
      ∑ z ∈ repeated A s with xy A s z ∈ xySet A.card s, f (xy A s z).1 (xy A s z).2 := by
  unfold bucketSum
  rw [← sum_fiberwise_eq_sum_filter' _ _ (xy A s) (fun p => f p.1 p.2)]
  exact sum_congr rfl fun p _ => by rw [bucket_eq,sum_const,smul_eq_mul,mul_comm]

lemma bucket_total (A : Finset G) (s : ℕ) :
    bucketSum A s (fun _ _ => 1) ≤ (repeated A s).card := by
  rw [bucket_reindex,sum_const,smul_eq_mul,mul_one]
  exact card_filter_le ..

lemma bucket_moment (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0) :
    bucketSum A s f = ∑ z ∈ repeated A s, f (plain A s z).card (triple A s z).card := by
  rw [bucket_reindex]
  refine sum_subset (filter_subset ..) fun z h h' => ?_
  have eq := xy_zero hv hd hs hs' (fun k => h' (mem_filter.mpr ⟨h,k⟩))
  rw [eq]
  exact hz

lemma bucket_tail (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) {a b : ℕ} (h : 0 < a+b) :
    bucketSum A s (fun x y => if a ≤ x ∧ b ≤ y then 1 else 0) = tailCount A s a b := by
  rw [bucket_moment hv hd hs hs' _ (by split <;> omega),tailCount,card_filter]

lemma vacancy_bucket (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hx : 1 ≤ x) :
    vacancyNum A s x +
      bucketSum A s (fun i j => if i=x then minUsed s i j else 0) ≤
      bucketSum A s (fun i _ => if i=x then A.card else 0) := by
  rw [bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),
      bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),vacancyNum,sum_filter,
      ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases he : (plain A s z).card = x
  · have hh := many_used hv hd hs (z:=z) (card_pos.mp (by rw [labels_card hv]; omega))
    rw [labels_card hv] at hh
    have hu := used_unused A s z
    rw [ite_eq_left he,ite_eq_left he,ite_eq_left he]
    unfold minUsed
    omega
  · simp [he]

lemma vacancy_weighted (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    (∑ x ∈ xSet A.card s, x * vacancyNum A s x) = unusedNum A (s-1) := by
  rw [unusedNum_eq hv,Nat.sub_add_cancel (by omega)]
  unfold vacancyNum
  simp only [mul_sum]
  calc
    _ = ∑ x ∈ xSet A.card s, ∑ z ∈ repeated A s with (plain A s z).card = x,
        (plain A s z).card * (unused A s z).card := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter _ _ (fun z => (plain A s z).card)]
      refine sum_subset (filter_subset ..) fun z hz h => ?_
      have hb := bound_plain hv hd hs hs' z
      have hzero : (plain A s z).card = 0 := by
        by_contra! hne
        exact h (mem_filter.mpr ⟨hz,xSet_iff.mpr ⟨by omega,hb⟩⟩)
      rw [hzero,zero_mul]

lemma vacancy_le (A : Finset G) (s x : ℕ) :
    vacancyNum A s x ≤ A.card * Fintype.card G := by
  calc
    _ ≤ ∑ _z ∈ (repeated A s).filter (fun z => (plain A s z).card = x), A.card :=
      sum_le_sum fun z _ => card_filter_le ..
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_univ _)

end

end FormalLayers
end

section
-- FormalLayers.TailEmbedding
namespace FormalLayers
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n s a b k : ℕ} {A W : Finset (ZMod M)} {c u v : ZMod M}
variable {E : Graph} {I : Finset ℕ} {B : Finset (Finset ℕ)}

structure GraphAt (A : Finset (ZMod M)) (c : ZMod M) (n : ℕ) (E : Graph)
    (f : ℕ → ZMod M) : Prop where
  inside : ∀ i ∈ range n, f i ∈ A
  inj : Set.InjOn f (range n)
  arrows : ∀ e ∈ E, e.1 ∈ range n ∧ step c (f e.1) = f e.2

lemma center_mask (hu : u ∈ W) (he : step c v = u) (hs : W.card + 1 = s) :
    dblStamp v (W.erase u) = (c + W.val.sum,s) := by
  have hh : u ::ₘ (W.erase u).val = W.val := by rw [erase_val,Multiset.cons_erase hu]
  have hc : 0 < W.card := card_pos.mpr ⟨u,hu⟩
  apply Prod.ext
  · change (W.erase u).val.sum + (v+v) = c + W.val.sum
    conv => rhs; rw [← hh,Multiset.sum_cons]
    unfold step at he
    linear_combination he
  · change (W.erase u).card + 2 = s
    rw [card_erase_of_mem hu]
    omega

lemma no_loop (hc : c ∉ A) (hv : v ∈ A) : v ≠ step c v := by
  intro he
  have eq : c = v := by unfold step at he; linear_combination he
  exact hc (eq.symm ▸ hv)

variable {f : ℕ → ZMod M}

lemma GraphAt.sub (h : GraphAt A c n E f) (hi : I ⊆ range n) : I.image f ⊆ A := by
  intro x hx
  obtain ⟨i,hj,rfl⟩ := mem_image.mp hx
  exact h.inside _ (hi hj)

lemma GraphAt.size (h : GraphAt A c n E f) (hi : I ⊆ range n) :
    (I.image f).card = I.card :=
  card_image_of_injOn (h.inj.mono (show (I:Set ℕ) ⊆ range n from hi))

lemma GraphAt.source (h : GraphAt A c n E f) {i : ℕ} (hi : i ∈ inputs E I) :
    i ∈ range n ∧ f i ∈ A ∧ step c (f i) ∈ I.image f := by
  obtain ⟨⟨j,l⟩,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨he,hj⟩ := mem_filter.mp hp
  obtain ⟨hj',e⟩ := h.arrows (j,l) he
  exact ⟨hj',h.inside _ hj',e.symm ▸ mem_image_of_mem f hj⟩

lemma GraphAt.plain (h : GraphAt A c n E f) (hi : I ⊆ range n)
    (hs : I.card + 1 = s) :
    (inputs E I \ I).card ≤ (plain A s (c+(I.image f).val.sum)).card := by
  refine card_le_card_of_injOn f ?_ (h.inj.mono ?_)
  · intro i hx
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hx
    obtain ⟨hr,ha,hu⟩ := h.source hin
    refine plain_iff.mpr ⟨ha,_,(erase_subset ..).trans (h.sub hi),?_,
      center_mask hu rfl (by rw [h.size hi,hs])⟩
    intro hy
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_erase.mp hy).2
    exact hout ((h.inj (hi hj) hr e) ▸ hj)
  · exact fun _ hx => (h.source (mem_sdiff.mp hx).1).1

lemma GraphAt.triple (h : GraphAt A c n E f) (hc : c ∉ A) (hi : I ⊆ range n)
    (hs : I.card + 1 = s) :
    (inputs E I ∩ I).card ≤ (triple A s (c+(I.image f).val.sum)).card := by
  refine card_le_card_of_injOn f ?_ (h.inj.mono ?_)
  · intro i hx
    obtain ⟨hin,hI⟩ := mem_inter.mp hx
    obtain ⟨_,ha,hu⟩ := h.source hin
    exact triple_iff.mpr ⟨ha,_,(erase_subset ..).trans (h.sub hi),
      mem_erase.mpr ⟨no_loop hc ha,mem_image_of_mem f hI⟩,
      center_mask hu rfl (by rw [h.size hi,hs])⟩
  · exact fun _ hx => hi (mem_inter.mp hx).2

variable [NeZero M]

theorem GraphAt.tail (h : GraphAt A c n E f) (board : Board A) (hc : c ∉ A)
    (hw : witnessesTail E n s a b k B) (hpos : 0 < a+b) :
    k ≤ tailCount A s a b := by
  have hv : UniqueSums A := unique_of_valid board.valid
  obtain ⟨hcard,hmem⟩ := hw
  refine hcard.trans (card_le_card_of_injOn (fun I : Finset ℕ => c + (I.image f).val.sum) ?_ ?_)
  · intro I hI
    obtain ⟨hi,hs,ha,hb⟩ := hmem I hI
    have hx := ha.trans (h.plain hi hs)
    have hy := hb.trans (h.triple hc hi hs)
    refine mem_filter.mpr ⟨?_,hx,hy⟩
    have hn : (labels A s (c+(I.image f).val.sum)).Nonempty :=
      card_pos.mp (by rw [labels_card hv]; omega)
    obtain ⟨v,hv'⟩ := hn
    obtain ⟨hv',U,hu,e⟩ := labels_iff.mp hv'
    exact repeated_of_mask hv hv' hu e
  · intro I hI J hJ he
    obtain ⟨hi,hs,_,_⟩ := hmem I hI
    obtain ⟨hj,ht,_,_⟩ := hmem J hJ
    have heq : I.image f = J.image f :=
      same_subset hv (h.sub hi) (h.sub hj) (Prod.ext (add_left_cancel he)
        (show (I.image f).card = (J.image f).card by rw [h.size hi,h.size hj]; omega))
    exact image_injOn_powerset_of_injOn h.inj (mem_powerset.mpr hi) (mem_powerset.mpr hj) heq

end

end FormalLayers
end

section
-- FormalLayers.LabelOrder
namespace FormalLayers
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n : ℕ} {A : Finset (ZMod M)} {c v : ZMod M}
variable {E : Graph} {H T L : List (ZMod M)}

def inner (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c

def outer (A : Finset (ZMod M)) (c : ZMod M) := domain A c \ inner A c

def orderBlock (c : ZMod M) (H T : List (ZMod M)) :=
  H ++ T ++ T.map (step c)

lemma inner_sub (A : Finset (ZMod M)) (c : ZMod M) : inner A c ⊆ domain A c := filter_subset ..

lemma outer_iff : v ∈ outer A c ↔ v ∈ domain A c ∧ step c v ∉ domain A c := by
  simp only [outer,inner,mem_sdiff,mem_filter]
  tauto

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..

lemma block_eq (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c) :
    (orderBlock c H T).toFinset = domain A c ∪ (outer A c).image (step c) := by
  have he : (T.map (step c)).toFinset = (outer A c).image (step c) := by
    rw [← hT]
    ext x
    simp
  rw [orderBlock,List.toFinset_append,List.toFinset_append,he,hH,hT,outer,
    union_sdiff_of_subset (inner_sub ..)]

lemma block_data (board : Board A) (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c)
    (ld : H.length = (inner A c).card) (lt : T.length = (outer A c).card) :
    (orderBlock c H T).toFinset ⊆ A ∧
    (orderBlock c H T).toFinset.card = (orderBlock c H T).length := by
  rw [block_eq hH hT]
  constructor
  · apply union_subset (domain_sub ..)
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact (mem_domain.mp (outer_iff.mp hb).1).2
  · have hd : Disjoint (domain A c) ((outer A c).image (step c)) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx'
      exact (outer_iff.mp hb).2 hx
    have hi : Set.InjOn (step c) (outer A c) := by
      intro x hx y hy he
      exact step_inj board (domain_sub A c (outer_iff.mp hx).1)
        (domain_sub A c (outer_iff.mp hy).1) he
    have hc : (outer A c).card + (inner A c).card = (domain A c).card :=
      card_sdiff_add_card_eq_card (inner_sub ..)
    rw [card_union_of_disjoint hd,card_image_of_injOn hi,orderBlock,List.length_append,
      List.length_append,List.length_map,ld,lt]
    omega

def arranged (c : ZMod M) (E : Graph) (L : List (ZMod M)) : Prop :=
  ∀ e ∈ E, e.1 < L.length ∧ e.2 < L.length ∧
    step c (L[e.1]?.getD 0) = L[e.2]?.getD 0

lemma graph_of_list (hA : A.card = n) (hL : L.toFinset ⊆ A)
    (hc : L.toFinset.card = L.length) (hE : arranged c E L) :
    ∃ f, GraphAt A c n E f := by
  let R := (A \ L.toFinset).toList
  let D := L ++ R
  have hD : D.toFinset = A := by
    rw [show D = L ++ (A \ L.toFinset).toList from rfl, List.toFinset_append,
      toList_toFinset,union_sdiff_of_subset hL]
  have hl : D.length = n := by
    rw [show D = L ++ (A \ L.toFinset).toList from rfl,List.length_append,length_toList,
      ← hc,add_comm,card_sdiff_add_card_eq_card hL,hA]
  have hd : D.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(D:Multiset (ZMod M)))).mp
    change D.toFinset.card = D.length
    rw [hD,hl,hA]
  let f := fun i : ℕ => D[i]?.getD 0
  have hf (i : ℕ) (hi : i < D.length) : f i = D[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have hL' (i : ℕ) (hi : i < L.length) : f i = L[i]?.getD 0 := by
    simp only [f,D,List.getElem?_append_left hi]
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    have hi' : i < D.length := by rw [hl]; exact mem_range.mp hi
    rw [← hD,hf i hi',List.mem_toFinset]
    exact List.getElem_mem hi'
  · intro i hi j hj he
    have hi' : i < D.length := by rw [hl]; exact mem_range.mp hi
    have hj' : j < D.length := by rw [hl]; exact mem_range.mp hj
    rw [hf i hi',hf j hj'] at he
    have h : (⟨i,hi'⟩ : Fin D.length) = ⟨j,hj'⟩ :=
      List.nodup_iff_injective_getElem.mp hd he
    exact congrArg Fin.val h
  · intro e he
    obtain ⟨h₁,h₂,h₃⟩ := hE e he
    have hh : L.length ≤ n := by rw [← hl,show D = L ++ R from rfl,List.length_append]; omega
    exact ⟨mem_range.mpr (h₁.trans_le hh),by rw [hL' _ h₁,hL' _ h₂,h₃]⟩

lemma graph_of_block (board : Board A) (hA : A.card = n)
    (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c)
    (ld : H.length = (inner A c).card) (lt : T.length = (outer A c).card)
    (hE : arranged c E (orderBlock c H T)) : ∃ f, GraphAt A c n E f := by
  obtain ⟨hL,hc⟩ := block_data board hH hT ld lt
  exact graph_of_list hA hL hc hE

end

end FormalLayers
end

section
-- FormalLayers.TailWitnesses
namespace FormalLayers

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def sevenX : Finset (Finset ℕ) :=
  {{0,5,6},{1,5,6},{2,5,6}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sevenX_ok : witnessesTail triangleGraph 7 4 3 0 3 sevenX := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def sevenY : Finset (Finset ℕ) :=
  {{0,1,2}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sevenY_ok : witnessesTail triangleGraph 7 4 0 3 1 sevenY := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def tenA : Finset (Finset ℕ) :=
  {{2,3,8,9},{2,7,8,9},{3,6,8,9},{6,7,8,9}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem tenA_ok : witnessesTail twoGraph 10 5 4 0 4 tenA := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def tenB : Finset (Finset ℕ) :=
  {{2,3,6,8},{2,3,6,9},{2,3,7,8},{2,3,7,9},{2,6,7,8},
   {2,6,7,9},{2,6,8,9},{3,6,7,8},{3,6,7,9},{3,7,8,9}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem tenB_ok : witnessesTail twoGraph 10 5 3 1 10 tenB := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def tenC : Finset (Finset ℕ) :=
  {{0,3,6,8,9},{0,6,7,8,9},{1,2,7,8,9},{1,6,7,8,9},{2,3,6,8,9},
   {2,3,7,8,9},{2,6,7,8,9},{3,6,7,8,9}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem tenC_ok : witnessesTail twoGraph 10 6 4 0 8 tenC := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def twelveZero : Finset (Finset ℕ) :=
  {{0,7,8,9,10},{0,7,8,9,11},{0,7,8,10,11},{0,7,9,10,11},{0,8,9,10,11},
   {1,6,8,9,10},{1,6,8,9,11},{1,6,8,10,11},{1,6,9,10,11},{1,8,9,10,11},
   {2,6,7,9,10},{2,6,7,9,11},{2,6,7,10,11},{2,6,9,10,11},{2,7,9,10,11},
   {3,6,7,8,10},{3,6,7,8,11},{3,6,7,10,11},{3,6,8,10,11},{3,7,8,10,11},
   {4,6,7,8,9},{4,6,7,8,11},{4,6,7,9,11},{4,6,8,9,11},{4,7,8,9,11},
   {5,6,7,8,9},{5,6,7,8,10},{5,6,7,9,10},{5,6,8,9,10},{5,7,8,9,10},
   {6,7,8,9,10},{6,7,8,9,11},{6,7,8,10,11},{6,7,9,10,11},{6,8,9,10,11},
   {7,8,9,10,11}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem twelveZero_ok : witnessesTail zeroGraph 12 6 4 0 36 twelveZero := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def twelveOne : Finset (Finset ℕ) :=
  {{0,6,7,8,9},{0,6,7,8,10},{0,6,7,9,10},{0,6,8,9,10},{0,7,8,9,10},
   {1,2,8,9,10},{1,3,7,9,10},{1,4,7,8,10},{1,5,7,8,9},{1,6,7,8,9},
   {1,6,7,8,10},{1,6,7,9,10},{1,6,8,9,10},{1,7,8,9,10},{1,7,8,9,11},
   {1,7,8,10,11},{1,7,9,10,11},{1,8,9,10,11},{2,6,8,9,10},{3,6,7,9,10},
   {4,6,7,8,10},{5,6,7,8,9},{6,7,8,9,10},{6,7,8,9,11},{6,7,8,10,11},
   {6,7,9,10,11},{6,8,9,10,11},{7,8,9,10,11}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem twelveOne_ok : witnessesTail oneGraph 12 6 4 0 28 twelveOne := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def twelveTwo : Finset (Finset ℕ) :=
  {{0,3,6,8,9},{0,6,7,8,9},{1,2,7,8,9},{1,6,7,8,9},{2,3,6,8,9},
   {2,3,7,8,9},{2,3,8,9,10},{2,3,8,9,11},{2,6,7,8,9},{2,7,8,9,10},
   {2,7,8,9,11},{3,6,7,8,9},{3,6,8,9,10},{3,6,8,9,11},{6,7,8,9,10},
   {6,7,8,9,11}}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem twelveTwo_ok : witnessesTail twoGraph 12 6 4 0 16 twelveTwo := by
  decide +kernel

end FormalLayers
end

section
-- FormalLayers.Patterns
namespace FormalLayers
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n p : ℕ} {A : Finset (ZMod M)} {c v : ZMod M}

private lemma listFour {α : Type*} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a,b,c,d] := by
  obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,u,rfl,hu⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp hu
  exact ⟨a,b,c,d,rfl⟩

private lemma listSix {α : Type*} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a,b,c,d,e,f] := by
  obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,u,rfl,hu⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨c,d,e,f,rfl⟩ := listFour hu
  exact ⟨a,b,c,d,e,f,rfl⟩

lemma triangle_order (board : Board A) (hn : A.card = 7) (hs : (domain A c).card = 5)
    (ht : (triangles A c).card = 3)
    (hall : ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c) :
    ∃ f, GraphAt A c 7 triangleGraph f := by
  have heq : inner A c = triangles A c := by
    ext x
    exact ⟨fun h => hall x (mem_filter.mp h).1 (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩⟩
  have hI : (inner A c).card = 3 := heq.symm ▸ ht
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (triangles A c).card by omega)
  obtain ⟨hb,h₁,h₂,h₃,hne⟩ := mem_filter.mp hb
  have hn₂ : step c (step c b) ≠ step c b :=
    fun e => hne (step_inj board (domain_sub A c h₁) (domain_sub A c hb) e)
  have hn₃ : step c (step c b) ≠ b := by
    intro e
    have e' := congrArg (step c) e
    exact hne (e'.symm.trans h₃)
  let H := [b,step c b,step c (step c b)]
  have he : H.toFinset = inner A c := by
    apply eq_of_subset_of_card_le
    · have h₀ : b ∈ inner A c := mem_filter.mpr ⟨hb,h₁⟩
      have h₁' : step c b ∈ inner A c := mem_filter.mpr ⟨h₁,h₂⟩
      have h₂' : step c (step c b) ∈ inner A c := mem_filter.mpr ⟨h₂,by rwa [h₃]⟩
      simp only [H,List.toFinset_cons,List.toFinset_nil]
      exact insert_subset h₀ (insert_subset h₁' (insert_subset h₂' (empty_subset ..)))
    · have hd : H.Nodup := by simp [H,hne.symm,hn₂.symm,hn₃.symm]
      rw [List.toFinset_card_of_nodup hd,hI]
      exact le_rfl
  have ho : (outer A c).toList.length = 2 := by
    rw [length_toList,outer,card_sdiff_of_subset (inner_sub ..),hs,hI]
  refine graph_of_block board hn he (toList_toFinset _) hI.symm (length_toList _) ?_
  obtain ⟨x,y,hxy⟩ := List.length_eq_two.mp ho
  simp [arranged,triangleGraph,orderBlock,H,hxy,h₃]

def pathGraph (p : ℕ) := if p = 0 then zeroGraph else if p = 1 then oneGraph else twoGraph

lemma paths_arranged (c : ZMod M) {H R : List (ZMod M)} (h : H.length = p)
    (hr : R.length = 6 - 2*p) (hp : p ≤ 2) :
    arranged c (pathGraph p) (orderBlock c H (H.map (step c) ++ R)) := by
  interval_cases p
  · have hE := List.length_eq_zero_iff.mp h
    obtain ⟨a,b,d,e,f,g,rfl⟩ := listSix hr
    simp [arranged,orderBlock,hE,pathGraph,zeroGraph]
  · obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
    rw [List.length_eq_zero_iff.mp ht]
    obtain ⟨b,d,e,f,rfl⟩ := listFour hr
    simp [arranged,orderBlock,pathGraph,oneGraph]
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
    obtain ⟨d,e,rfl⟩ := List.length_eq_two.mp hr
    simp [arranged,orderBlock,pathGraph,twoGraph]

lemma paths_order (board : Board A) (hn : A.card = n) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = p) (hp : p ≤ 2) :
    ∃ f, GraphAt A c n (pathGraph p) f := by
  let H := (inner A c).toList
  let D := (inner A c).image (step c)
  let R := (outer A c \ D).toList
  have hd : D ⊆ outer A c := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    exact outer_iff.mpr ⟨hz,hend y hy hz⟩
  have hD : D.card = p := by
    refine (card_image_of_injOn ?_).trans hI
    intro x hx y hy he
    exact step_inj board (domain_sub A c (inner_sub A c hx))
      (domain_sub A c (inner_sub A c hy)) he
  have hR : R.length = 6 - 2*p := by
    rw [show R = (outer A c \ D).toList from rfl,length_toList,card_sdiff_of_subset hd,
      outer,card_sdiff_of_subset (inner_sub ..),hs,hI,hD]
    omega
  have hH : H.length = p := (length_toList _).trans hI
  have hT : (H.map (step c) ++ R).toFinset = outer A c := by
    have e : (H.map (step c)).toFinset = D := by
      ext x
      simp [H,D]
    rw [List.toFinset_append,e,show R = (outer A c \ D).toList from rfl,toList_toFinset,
      union_sdiff_of_subset hd]
  refine graph_of_block board hn (toList_toFinset _) hT (length_toList _) ?_
    (paths_arranged c hH hR hp)
  rw [List.length_append,List.length_map,hH,hR,outer,card_sdiff_of_subset (inner_sub ..),hs,hI]
  omega

variable [NeZero M]

theorem tail_triangle (board : Board A) (hn : A.card = 7) (hs : (domain A c).card = 5)
    (ht : (triangles A c).card = 3)
    (hall : ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c) :
    3 ≤ tailCount A 4 3 0 ∧ 1 ≤ tailCount A 4 0 3 := by
  obtain ⟨_,hg⟩ := triangle_order board hn hs ht hall
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  exact ⟨hg.tail board hc sevenX_ok (by decide),hg.tail board hc sevenY_ok (by decide)⟩

theorem tail_ten (board : Board A) (hn : A.card = 10) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = 2) :
    4 ≤ tailCount A 5 4 0 ∧ 10 ≤ tailCount A 5 3 1 ∧ 8 ≤ tailCount A 6 4 0 := by
  obtain ⟨_,hg⟩ := paths_order board hn hs hend hI le_rfl
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  exact ⟨hg.tail board hc tenA_ok (by decide),hg.tail board hc tenB_ok (by decide),
    hg.tail board hc tenC_ok (by decide)⟩

theorem tail_twelve (board : Board A) (hn : A.card = 12) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = p) (hp : p ≤ 2) :
    36 ≤ tailCount A 6 4 0 + 10*p := by
  obtain ⟨_,hg⟩ := paths_order board hn hs hend hI hp
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  interval_cases p
  · have h := hg.tail board hc twelveZero_ok (by decide)
    omega
  · have h := hg.tail board hc twelveOne_ok (by decide)
    omega
  · have h := hg.tail board hc twelveTwo_ok (by decide)
    omega

end

end FormalLayers
end

section
-- FormalLayers.Sampling
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S T : Finset G} {a b : G} {n k : ℕ}

lemma sample_choose (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n * (n-1).choose (k-1) * (n-k) := by
  have h := Nat.choose_mul_succ_eq (n-2) (k-1)
  rw [show n-2+1 = n-1 by omega,show n-1-(k-1)=n-k by omega] at h
  rw [sampleSize,mul_assoc,mul_comm (n-1),h,mul_assoc]

lemma sample_card (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n.choose k * (k * (n-k)) := by
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega),Nat.sub_add_cancel hk] at h
  rw [sample_choose hk hn,h,mul_assoc]

lemma sample_pos (hk : 1 ≤ k) (hn : k < n) : 0 < sampleSize n k := by
  rw [sample_card hk hn]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.mul_pos hk (by omega))

lemma sample_symm (hk : 1 ≤ k) (hn : k < n) : sampleSize n (n-k) = sampleSize n k := by
  rw [sample_card (by omega) (by omega),sample_card hk hn,Nat.choose_symm (by omega : k ≤ n),
    Nat.sub_sub_self (by omega),mul_comm (n-k)]

lemma sample_ratio (hk : 2 ≤ k) (hn : k < n) :
    (n-k)*sampleSize n (k-1) = (k-1)*sampleSize n k := by
  have h := Nat.choose_succ_right_eq (n-2) (k-2)
  rw [show k-2+1=k-1 by omega,show n-2-(k-2)=n-k by omega] at h
  unfold sampleSize
  rw [show k-1-1=k-2 by omega,← mul_assoc,mul_comm (n-k),mul_assoc,mul_comm (n-k),← h]
  ac_rfl

def samples (A : Finset G) (b a : G) (k : ℕ) :=
  (A.powersetCard k).filter (fun S => b ∈ S ∧ a ∉ S)

lemma mem_samples : S ∈ samples A b a k ↔ S ⊆ A ∧ S.card = k ∧ b ∈ S ∧ a ∉ S := by
  rw [samples,mem_filter,mem_powersetCard]
  tauto

def cutSum (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ S ∈ samples A b a k, f b a S

lemma cutSum_eq (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k f = ∑ S ∈ A.powersetCard k, ∑ b ∈ S, ∑ a ∈ A\S, f b a S := by
  unfold cutSum samples
  simp only [sum_filter,sum_comm (s:=A.erase _) (t:=A.powersetCard k)]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  have h := (mem_powersetCard.mp hs).1
  calc
    _ = ∑ b ∈ S, ∑ a ∈ A.erase b, if b ∈ S ∧ a ∉ S then f b a S else 0 := by
      exact (sum_subset h fun b _ hb => by simp [hb]).symm
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      have he : (A.erase b).filter (fun a => a ∉ S) = A\S := by
        ext a
        simp only [mem_filter,mem_erase,mem_sdiff]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e.symm ▸ hb),h.1⟩,h.2⟩⟩
      simp only [hb,true_and,← sum_filter,he]

lemma total_samples (hk : 1 ≤ k) (hn : k < A.card) :
    cutSum A k (fun _ _ _ => 1) = sampleSize A.card k := by
  rw [cutSum_eq,sample_card hk hn,← card_powersetCard,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_sdiff_of_subset hs,hc,mul_one]

lemma complement_samples (hb : b ∈ A) (ha : a ∈ A) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, f (A\S)) = ∑ T ∈ samples A a b (A.card-k), f T := by
  refine sum_bij' (fun S _ => A\S) (fun T _ => A\T) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hs
    obtain ⟨hS,hc,hb,ha'⟩ := mem_samples.mp hs
    exact mem_samples.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hS,hc],
      mem_sdiff.mpr ⟨ha,ha'⟩,fun h => (mem_sdiff.mp h).2 hb⟩
  · intro T ht
    obtain ⟨hT,hc,ha',hb⟩ := mem_samples.mp ht
    refine mem_samples.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hT,hc,Nat.sub_sub_self hn],
      mem_sdiff.mpr ⟨?_,hb⟩,fun h => (mem_sdiff.mp h).2 ha'⟩
    assumption
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1

lemma cutSum_complement (hn : k ≤ A.card) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f a b (A\S)) = cutSum A (A.card-k) f := by
  unfold cutSum
  calc
    _ = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ T ∈ samples A a b (A.card-k), f a b T := by
      refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
      exact complement_samples hb (mem_erase.mp ha).2 hn (f a b)
    _ = _ := by
      rw [sum_sigma' A,sum_sigma' A]
      refine sum_bij' (fun p _ => ⟨p.2,p.1⟩) (fun p _ => ⟨p.2,p.1⟩) ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      all_goals
        intro p hp
        obtain ⟨h,h'⟩ := mem_sigma.mp hp
        obtain ⟨hne,h''⟩ := mem_erase.mp h'
        exact mem_sigma.mpr ⟨h'',mem_erase.mpr ⟨hne.symm,h⟩⟩

variable [AddCommGroup G]

def unusedFlag (A : Finset G) (b a : G) (S : Finset G) :=
  if Used A a (stamp S b) then 0 else 1

lemma subset_used (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ S) :
    Used A a (stamp S b) := by
  rw [stamp,← val_cons_word]
  exact used_of_mem ((FormalCuts.Supported.of_sub hs).cons (hs hb)) (by simp [ha])

lemma unusedFlag_sum (A : Finset G) (k : ℕ) :
    cutSum A k (unusedFlag A) = unusedNum A k := by
  rw [cutSum_eq,unusedNum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun b hb => ?_
  obtain ⟨hS,hc⟩ := mem_powersetCard.mp hs
  have he : (A\S).filter (fun a => ¬ Used A a (stamp S b)) =
      unused A (k+1) (stamp S b).1 := by
    ext a
    rw [unused,mem_filter,mem_filter,mem_sdiff,← stamp_pair b hc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun k => h.2 (subset_used hS hb k)⟩,h.2⟩⟩
  rw [← he,card_filter]
  exact sum_congr rfl fun a _ => by simp [unusedFlag]

lemma unusedNum_le (hk : 1 ≤ k) (hn : k < A.card) : unusedNum A k ≤ sampleSize A.card k := by
  rw [← unusedFlag_sum,← total_samples hk hn]
  unfold cutSum
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => sum_le_sum fun S _ => ?_
  unfold unusedFlag
  split <;> simp

end

end FormalLayers
end

section
-- FormalLayers.Deletion
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S T : Finset G} {a b u : G} {k : ℕ}

lemma delete_count (ha : a ∈ A) (hk : 1 ≤ k) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, ∑ u ∈ S.erase b, f (S.erase u)) =
      (A.card-k) * ∑ T ∈ samples A b a (k-1), f T := by
  calc
    _ = ∑ T ∈ samples A b a (k-1), ∑ _u ∈ (A\T).erase a, f T := by
      rw [sum_sigma',sum_sigma' (samples A b a (k-1))]
      refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S,u⟩ h
        obtain ⟨hs,hu⟩ := mem_sigma.mp h
        obtain ⟨hs,hc,hb,ha'⟩ := mem_samples.mp hs
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨(erase_subset ..).trans hs,
          by rw [card_erase_of_mem hu,hc],mem_erase.mpr ⟨hne.symm,hb⟩,
          fun h => ha' (mem_erase.mp h).2⟩,
          mem_erase.mpr ⟨fun h => ha' (h ▸ hu),
          mem_sdiff.mpr ⟨hs hu,notMem_erase u S⟩⟩⟩
      · rintro ⟨T,u⟩ h
        obtain ⟨ht,hu⟩ := mem_sigma.mp h
        obtain ⟨ht,hc,hb,ha'⟩ := mem_samples.mp ht
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨insert_subset hu ht,
          by rw [card_insert_of_notMem hout,hc,Nat.sub_add_cancel hk],mem_insert_of_mem hb,
          by simp [hne.symm,ha']⟩,
          mem_erase.mpr ⟨fun h => hout (h.symm ▸ hb),mem_insert_self ..⟩⟩
      · rintro ⟨S,u⟩ h
        have h' := (mem_erase.mp (mem_sigma.mp h).2).2
        change Sigma.mk (β:=fun _ : Finset G => G) (insert u (S.erase u)) u = ⟨S,u⟩
        rw [insert_erase h']
      · rintro ⟨T,u⟩ h
        have h' := (mem_sdiff.mp (mem_erase.mp (mem_sigma.mp h).2).2).2
        change Sigma.mk (β:=fun _ : Finset G => G) ((insert u T).erase u) u = ⟨T,u⟩
        rw [erase_insert h']
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun T ht => ?_
      obtain ⟨ht,hc,_,ha'⟩ := mem_samples.mp ht
      rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_sdiff.mpr ⟨ha,ha'⟩),
        card_sdiff_of_subset ht,hc,show A.card-(k-1)-1=A.card-k by omega]

variable [AddCommGroup G]

def deletedCount (A : Finset G) (b a : G) (S : Finset G) :=
  ∑ u ∈ S.erase b, unusedFlag A b a (S.erase u)

theorem deletion_sum (hk : 1 ≤ k) (hn : k ≤ A.card) :
    cutSum A k (deletedCount A) = (A.card-k) * unusedNum A (k-1) := by
  rw [← unusedFlag_sum]
  unfold cutSum
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => delete_count (mem_erase.mp ha).2 hk hn (unusedFlag A b a)

lemma stamp_erase (hu : u ∈ S) (b : G) :
    stamp (S.erase u) b + (u,1) = stamp S b := by
  unfold stamp
  rw [add_right_comm,← val_cons_word,erase_val,Multiset.cons_erase hu]

lemma used_after (hs : S ⊆ A) (hu : u ∈ S) (h : Used A a (stamp (S.erase u) b)) :
    Used A a (stamp S b) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨u ::ₘ w,hw.cons (hs hu),?_⟩
  rw [Multiset.cons_swap,val_cons_word,he,stamp_erase hu]

lemma deleted_at_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hu : u ∈ S)
    (ht : T ⊆ A) (hout : u ∉ T) (he : stamp T a = stamp S b) :
    ¬ Used A a (stamp (S.erase u) b) := by
  rintro ⟨w,hw,e⟩
  have eq : wordVal T.val = wordVal (u ::ₘ w) := by
    apply add_right_cancel (b:=(a,1))
    change stamp T a = _
    rw [he,← stamp_erase hu,← e,val_cons_word,val_cons_word,add_right_comm]
  have h := hv (val_le_iff.mpr ht) (hw.cons (hs hu)) eq
  apply hout
  change u ∈ T.val
  rw [h]
  exact Multiset.mem_cons_self ..

lemma unused_deletes (hs : S ⊆ A) (hb : b ∈ S) (hc : S.card = k) :
    (k-1)*unusedFlag A b a S ≤ deletedCount A b a S := by
  by_cases h : Used A a (stamp S b)
  · simp [unusedFlag,h]
  rw [deletedCount,unusedFlag,ite_eq_right h,mul_one]
  calc
    _ = ∑ _u ∈ S.erase b, 1 := by rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hb,hc]
    _ ≤ _ := sum_le_sum fun u hu => by
      rw [unusedFlag,ite_eq_right (fun e => h (used_after hs (mem_erase.mp hu).2 e))]

end

end FormalLayers
end

section
-- FormalLayers.SecondMoments
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G}

def fullRank (b a : G) (m : Finset G × Finset G) :=
  (rowType b a m.1 m.2,m.1.card)

lemma fullAt_eq (A : Finset G) (b a : G) (tr : ℕ × ℕ) :
    fullAt A b a tr.1 tr.2 = (full A b a).filter (fun m => fullRank b a m = tr) := by
  rcases tr with ⟨t,r⟩
  simp only [fullAt,fullRank,Prod.mk.injEq]

lemma fullRank_mem (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A)
    (ha : a ∈ A) (hne : a ≠ b) :
    ∀ p ∈ full A b a, fullRank b a p ∈ (ranks A.card).toFinset := by
  intro p hp
  have h := mem_full.mp hp
  exact ranks_iff.mpr ⟨rowType_le ..,h.positive hd hb ha hne,h.size hv hb ha hne⟩

lemma fullRank_sum (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (f : ℕ × ℕ → ℕ) :
    (∑ p ∈ full A b a, f (fullRank b a p)) =
      ∑ tr ∈ (ranks A.card).toFinset, (fullAt A b a tr.1 tr.2).card * f tr := by
  rw [← sum_fiberwise_of_maps_to' (fullRank_mem hv hd hb ha hne) f]
  exact sum_congr rfl fun tr _ => by rw [fullAt_eq,sum_const,smul_eq_mul]

lemma fullCount_sum (A : Finset G) (f : ℕ × ℕ → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, ∑ tr ∈ (ranks A.card).toFinset,
      (fullAt A b a tr.1 tr.2).card * f tr) =
      ∑ tr ∈ (ranks A.card).toFinset, fullCount A tr.1 tr.2 * f tr := by
  simp only [sum_comm (s:=A.erase _) (t:=(ranks A.card).toFinset)]
  rw [sum_comm]
  simp only [fullCount,sum_mul]

variable [Fintype G]

theorem second_moments (hv : UniqueSums A) (hd : Doubling A) (s i : ℕ) :
    2 * (∑ z ∈ repeated A s, localMoment i (plain A s z).card (triple A s z).card) =
      ∑ tr ∈ (ranks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i := by
  rw [← local_second hv,← fullCount_sum A (fun tr => restorations A.card s tr.1 tr.2 i)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rw [coincidence hv hb ha hne,witnesses,card_sigma,
    ← fullRank_sum hv hd hb ha hne (fun tr => restorations A.card s tr.1 tr.2 i)]
  exact sum_congr rfl fun p hp => restored_card (mem_full.mp hp) hv hb ha hne s i

end

end FormalLayers
end
