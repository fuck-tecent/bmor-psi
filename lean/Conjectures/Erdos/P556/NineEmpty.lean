import Conjectures.Erdos.P556.OddLower
import Conjectures.Erdos.P556.OddSmallRange
import Conjectures.Erdos.P556.OddTeenGrowth
import Conjectures.Erdos.P556.OddTeenSeed
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- OddEarlyMany
section
namespace Erdos556.OddEarly
open OddSmall.Low (Bip)
section Leaf
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddBlock OddLower
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T A B : Finset V} {x y z : V} {s : V → Bool} {k : ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rev {L : List V} (h : Route G S x y L) :
    Route G S y x L.reverse := by
  refine ⟨by simpa using h.stop,by simpa using h.head,
    fun _ hx => h.inside _ (List.mem_reverse.mp hx),by simpa using h.nd,?_⟩
  exact List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm)

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem ends {n : ℕ} {w : ℕ → V} (sub : ({x,y} : Finset V) ⊆ S)
    (p : OddEar.Ear G S {x,y} n w) :
    ∃ L : List V, Route G S x y L ∧ L.length = n+2 := by
  let f := fun i : Fin (n+2) => w i.val
  let L := List.ofFn f
  have size : L.length = n+2 := by simp [L]
  have rt : Route G S (w 0) (w (n+1)) L := by
    constructor
    · simp [L,f]
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      simp only [L,List.getElem_ofFn,List.length_ofFn,f,show n+2-1=n+1 by omega]
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_ofFn.mp ha
      change w i.val ∈ S
      by_cases a : i.val = 0
      · rw [a]; exact sub p.start
      by_cases b : i.val = n+1
      · rw [b]; exact sub p.stop
      exact (mem_sdiff.mp (p.internal _ (by omega) (by omega))).1
    · apply List.nodup_iff_injective_get.mpr
      intro i j eq
      simp only [L,List.get_ofFn,f,Fin.val_cast] at eq
      exact Fin.ext (p.inj _ _ (by omega) (by omega) eq)
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      simpa only [L,List.getElem_ofFn,f] using p.edge i (by omega)
  have h := p.start
  have t := p.stop
  have ne : w 0 ≠ w (n+1) := fun e => by have := p.inj _ _ (by omega) le_rfl e;omega
  simp only [mem_insert,mem_singleton] at h t
  rcases h with h|h <;> rcases t with t|t <;> rw [h,t] at rt ne
  · exact absurd rfl ne
  · exact ⟨L,rt,size⟩
  · exact ⟨_,rev rt,by simpa using size⟩
  · exact absurd rfl ne

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem inPiece (hk : 5 ≤ k) (st : strict G k S)
    (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (yt : y ∈ T) (ne : x ≠ y) :
    ∃ L : List V, Route G T x y L ∧ k+2 ≤ L.length := by
  let D : Finset V := {x,y}
  have sub : D ⊆ T := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  have size : #D = 2 := by simp [D,ne]
  have lo := card_le_card sub
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have lost := EvenCore.peel G sub
  have cost : (∑ x ∈ D, d G T x) ≤ #T * #D := cross_bound G D T
  rw [size] at cost
  have ord := size_floor G (transfer G st pc) (by omega)
  have dense : (k-2)*(#(T \ D)-1) < edges G (T \ D) := by
    rw [card_sdiff_of_subset sub,size,show #T-2-1 = #T-3 by omega]
    have h := Nat.mul_le_mul_left k (show 3 ≤ #T by omega)
    have hkT := Nat.mul_le_mul_right #T hk
    rw [Nat.sub_mul, Nat.mul_sub]
    omega
  obtain ⟨n,le,w,p⟩ := earOfDensity nc sub (by omega) (Subset.refl _)
    (by omega : 0 < k-2) (by omega : k ≤ k-2+2) dense
  obtain ⟨L,rt,len⟩ := ends sub p
  exact ⟨L,rt,by omega⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem noOdd (b : Bip G S s) (sub : T ⊆ S) : ¬ OddIn G T :=
  OddSmall.Low.Bip.noOdd (s:=s) (fun _ ha _ hc e => b _ (sub ha) _ (sub hc) e)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem closed_big (st : strict G k S) (b : Bip G S s) (sub : A ⊆ S)
    (nz : A.Nonempty) (closed : ∀ a ∈ A, ∀ y ∈ S, G.Adj a y → y ∈ A) :
    4*k < #A := by
  have c := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr nz
  have small : S \ A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun h => by rw [h] at c;omega⟩
  have zero : ∑ x ∈ A, d G (S \ A) x = 0 := by
    refine sum_eq_zero (fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_))
    intro y hy
    obtain ⟨p,e⟩ := mem_filter.mp hy
    obtain ⟨v,w⟩ := mem_sdiff.mp p
    exact w (closed x hx y v e)
  have l := st _ small
  rw [split_edges G sub,zero,←c,Nat.mul_add] at l
  have e := Nat.mul_lt_mul_of_pos_left (show k*#A < edges G A by omega) (by decide : 0 < 4)
  rw [←Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_right (e.trans_le (mantel G (noOdd b sub)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem reach (st : strict G k S) (b : Bip G S s) (size : #S ≤ 8*k)
    (pc : Piece G S T z) (ys : y ∈ S) (out : y ∉ T) :
    ∃ L, Route G (S \ T.erase z) z y L := by
  classical
  let Q := S \ T.erase z
  let U := restricted G Q
  have zq : z ∈ Q := mem_sdiff.mpr ⟨pc.1 pc.2.1,by simp⟩
  have yq : y ∈ Q := mem_sdiff.mpr ⟨ys,fun h => out (mem_of_mem_erase h)⟩
  suffices h : U.Reachable z y by
    obtain ⟨L,d,i,e,f,l⟩ := connectedPath (R:=G) zq h
    exact ⟨L,f,l,i,d,e⟩
  by_contra no
  let A := Q.filter fun x => U.Reachable x y
  have ya : y ∈ A := mem_filter.mpr ⟨yq,Reachable.rfl⟩
  have za : z ∉ A := fun hz => no (mem_filter.mp hz).2
  have asub : A ⊆ S := (filter_subset ..).trans sdiff_subset
  have closed (x) (hx : x ∈ A) (v) (hv : v ∈ S) (e : G.Adj x v) : v ∈ A := by
    obtain ⟨xq,xy⟩ := mem_filter.mp hx
    have vq : v ∈ Q := by
      refine mem_sdiff.mpr ⟨hv,fun h => ?_⟩
      obtain ⟨ne,m⟩ := mem_erase.mp h
      have xt := pc.2.2 _ m ne _ (asub hx) e.symm
      have xz : x ≠ z := fun eq => za (eq ▸ hx)
      exact (mem_sdiff.mp xq).2 (mem_erase.mpr ⟨xz,xt⟩)
    have adj : U.Adj v x := ⟨e.symm,vq,xq⟩
    exact mem_filter.mpr ⟨vq,adj.reachable.trans xy⟩
  have a := closed_big st b asub ⟨_,ya⟩ closed
  have r := closed_big (A:=S \ A) st b sdiff_subset
    ⟨z,mem_sdiff.mpr ⟨pc.1 pc.2.1,za⟩⟩ (by
      intro u hu v hv e
      have h := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hv,fun va => h.2 (closed v va u h.1 e.symm)⟩)
  have := card_sdiff_add_card_eq_card asub
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fromLeaf (hk : 5 ≤ k) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (xz : x ≠ z) (ys : y ∈ S) (ne : x ≠ y) :
    ∃ Q : List V, PathOn G S x y Q ∧ k+2 ≤ Q.length := by
  by_cases yt : y ∈ T
  · obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt yt ne
    exact ⟨L,⟨u.nd,fun a ha => pc.1 (u.inside a ha),u.chain,u.head,u.stop⟩,h⟩
  obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt pc.2.1 xz
  obtain ⟨R,r⟩ := reach st b size pc ys yt
  let A := (T.erase z).erase x
  have asub : A ⊆ S := (erase_subset ..).trans ((erase_subset ..).trans pc.1)
  have e : insert x (insert z A) = T := by
    ext a
    simp only [A,mem_insert,mem_erase]
    have hx : a = x → a ∈ T := fun eq => eq.symm ▸ xt
    have hz : a = z → a ∈ T := fun eq => eq.symm ▸ pc.2.1
    tauto
  have eq : S.erase x \ A = S \ T.erase z := by
    ext a
    simp only [A,mem_sdiff,mem_erase]
    have hx : a = x → a ∈ T ∧ a ≠ z := by rintro rfl;exact ⟨xt,xz⟩
    tauto
  obtain ⟨Q,q,l⟩ := routeJoin (x:=x) (y:=y) (z:=z) (L:=L) (R:=R) asub
    (pc.1 xt) (pc.1 pc.2.1) (by rw [e];exact u) (by rw [eq];exact r)
  exact ⟨Q,⟨q.nd,q.inside,q.chain,q.head,q.stop⟩,h.trans l⟩

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem leaf (pc : Piece G S T z) (non : 2 ≤ #T) :
    ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
  induction T using Finset.strongInductionOn generalizing z with
  | _ T ih =>
    by_cases nc : NoCut G T
    · exact ⟨_,_,pc,nc,non,Subset.rfl⟩
    unfold NoCut at nc
    push Not at nc
    obtain ⟨w,wt,A,B,na,nb,dis,cover,no⟩ := nc
    have lift (I J : Finset V) (ni : I.Nonempty) (nj : J.Nonempty) (d : Disjoint I J)
        (e : I ∪ J = T.erase w) (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) (zi : z ∉ I) :
        ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
      have it : I ⊆ T.erase w := by rw [←e]; exact subset_union_left
      have wi : w ∉ I := fun h => (mem_erase.mp (it h)).1 rfl
      have inn := card_pos.mpr ni
      have jnn := card_pos.mpr nj
      have eq := congrArg Finset.card e
      rw [card_union_of_disjoint d,card_erase_of_mem wt] at eq
      have sz := card_insert_of_notMem wi
      have sub : insert w I ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨insert_subset wt (it.trans (erase_subset ..)),fun h => ?_⟩
        rw [h] at sz;omega
      have u := subpiece G pc wt e block (.inl zi)
      obtain ⟨U,v,h,n,r,t⟩ := ih _ sub u (by omega)
      refine ⟨U,v,h,n,r,fun a ha => ?_⟩
      have ht := mem_erase.mp (t ha)
      have ia := (mem_insert.mp ht.2).resolve_left ht.1
      exact mem_erase.mpr ⟨fun hz => zi (hz ▸ ia),(mem_erase.mp (it ia)).2⟩
    by_cases q : z ∈ A
    · exact lift B A nb na dis.symm ((union_comm B A).trans cover)
        (fun b hb a ha e => no a ha b hb e.symm) (disjoint_left.mp dis q)
    exact lift A B na nb dis cover no q

def Good (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x : V) : Prop :=
  ∀ y ∈ S, x ≠ y → ∃ Q : List V, PathOn G S x y Q ∧ (if 8 ≤ k then 8 else 4) ≤ Q.length

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem many (hk : 5 ≤ k) (up : k ≤ 9) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) :
    (∀ x ∈ S, Good G S k x) ∨
    (8*k ≤ #S+1 ∧ ∃ W ⊆ S, #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S k x) := by
  have start : (if 8 ≤ k then 8 else 4) ≤ k+2 := by
    rcases show 8 ≤ k ∨ k ≤ 7 by omega with high|low
    · rw [if_pos high]
      rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> decide
    rw [if_neg (by omega)]
    omega
  by_cases nc : NoCut G S
  · left
    intro x hx y hy ne
    have pc : Piece G S S x := ⟨Subset.rfl,hx,fun _ _ _ _ h _ => h⟩
    obtain ⟨L,l,h⟩ := inPiece hk st pc nc hx hy ne
    exact ⟨L,⟨l.nd,l.inside,l.chain,l.head,l.stop⟩,start.trans h⟩
  right
  unfold NoCut at nc
  push Not at nc
  obtain ⟨z,hz,A,B,na,nb,dis,cover,no⟩ := nc
  have shrink (I J : Finset V) (ni : I.Nonempty) (e : I ∪ J = S.erase z)
      (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) :
      4*k ≤ #I+1 ∧ ∃ W ⊆ I, 4*k ≤ #W+1 ∧ ∀ x ∈ W, Good G S k x := by
    have t : Piece G S S z := ⟨Subset.rfl,hz,fun _ _ _ _ h _ => h⟩
    have pc := subpiece G t hz e block (Or.inr rfl)
    have iz : z ∉ I := by intro h;have := mem_union_left J h;rw [e] at this;simp at this
    have l := card_insert_of_notMem iz
    have non := card_pos.mpr ni
    obtain ⟨U,w,u,nc,big,sub⟩ := leaf pc (by omega)
    have le := large_or_odd G st u big (noOdd b u.1)
    rw [erase_insert iz] at sub
    have a := card_le_card sub
    rw [card_erase_of_mem u.2.1] at a
    refine ⟨by omega,U.erase w,sub,by rw [card_erase_of_mem u.2.1];omega,?_⟩
    intro x hx y hy ne
    obtain ⟨xw,xu⟩ := mem_erase.mp hx
    obtain ⟨Q,q,l⟩ := fromLeaf hk st b size u nc xu xw hy ne
    exact ⟨Q,q,start.trans l⟩
  obtain ⟨a,L,la,ll,lg⟩ := shrink A B na cover no
  obtain ⟨d,R,rb,rr,rg⟩ := shrink B A nb ((union_comm B A).trans cover)
    (fun i hi j hj e => no j hj i hi e.symm)
  have eq := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem hz] at eq
  have bound : L ∪ R ⊆ S :=
    (union_subset_union la rb).trans (by rw [cover]; exact erase_subset ..)
  refine ⟨by omega,L ∪ R,bound,?_,fun x hx => ?_⟩
  · rw [card_sdiff_of_subset bound,card_union_of_disjoint (dis.mono la rb)]
    omega
  exact (mem_union.mp hx).elim (lg x) (rg x)

end Leaf
end Erdos556.OddEarly
end

-- OddEarlySeed
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {k ℓ : Nat} {P : List V}

structure Seed (G : SimpleGraph V) (S : Finset V) (x y : V) (ℓ : Nat) (P : List V) : Prop where
  path : PathOn G S x y P
  long : ℓ ≤ P.length
  least : ∀ R : List V, PathOn G S x y R → ℓ ≤ R.length → P.length ≤ R.length

namespace Seed
omit [DecidableRel G.Adj] [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cut (p : Seed G S x y ℓ P) {i j : Fin P.length} (lt : i.val < j.val)
    {R : List V} (nd : R.Nodup) (sub : ∀ z ∈ R, z ∈ S)
    (out : ∀ z ∈ R, z ∉ P) (ch : R.IsChain G.Adj)
    (a : ∀ z ∈ R.head?, G.Adj (P.get i) z) (b : ∀ z ∈ R.getLast?, G.Adj z (P.get j))
    (direct : R = [] → G.Adj (P.get i) (P.get j)) :
    j.val ≤ i.val+1+R.length ∨ P.length+R.length+2 ≤ j.val-i.val+ℓ := by
  obtain ⟨np,ins,path,head,last⟩ := p.path
  let A := P.take (i.val+1)
  let B := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mb : B ⊆ P := fun _ t => List.mem_of_mem_drop t
  have dis : A.Disjoint B := by
    intro z h k
    obtain ⟨u,hu,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨v,hv,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hu e
    unfold B at hv f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nb : B.Nodup := np.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fb : B.head? = some (P.get j) := by simp [B,List.head?_drop]
  have link : (A ++ R).IsChain G.Adj :=
    List.isChain_append.mpr ⟨path.take _,ch,by simpa [la] using a⟩
  have way : PathOn G S x y (A ++ R ++ B) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply (na.append nd (fun _ h k => out _ k (ma h))).append nb
      intro z h k
      rcases List.mem_append.mp h with t|t
      · exact dis t k
      · exact out _ t (mb k)
    · intro z hz
      rcases List.mem_append.mp hz with t|t
      · rcases List.mem_append.mp t with h|h
        · exact ins _ (ma h)
        · exact sub _ h
      · exact ins _ (mb t)
    · refine List.isChain_append.mpr ⟨link,path.drop _,?_⟩
      by_cases h : R = []
      · simpa [h,la,fb] using direct h
      simpa [List.getLast?_append_of_ne_nil _ h,fb] using b
    · simp [List.head?_append,A,List.head?_take,head]
    · simp [List.getLast?_append,B,List.getLast?_drop,last,show ¬P.length ≤ j.val by omega]
  have l := p.least _ way
  simp only [A,B,List.length_append,List.length_take,List.length_drop] at l
  omega

private def slots (ℓ b : ℕ) :=
  ((range (ℓ-2)) ×ˢ (range (ℓ-2))).filter fun z => z.1 + z.2 + 3 ≤ ℓ ∧ (z.1 + z.2) % 2 = b

def limit (ℓ L : ℕ) :=
  if ℓ=4 then 2 else if L % 2=0 then 9 else 12

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem slotsBound {L : ℕ} (cut : ℓ=4 ∨ ℓ=8) : #(slots ℓ (L % 2)) ≤ limit ℓ L := by
  have r : L % 2 = 0 ∨ L % 2 = 1 := by omega
  unfold limit
  rcases cut with rfl|rfl <;> rcases r with h|h <;> rw [h] <;> decide +kernel

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem odd (p : Seed G S x y ℓ P) (b : Bip G S s)
    {i j : Fin P.length} (e : G.Adj (P.get i) (P.get j)) : i.val % 2 ≠ j.val % 2 := by
  obtain ⟨_,sub,ch,f,_⟩ := p.path
  have u := Erdos556.OddSmall.Low.rangeParity b sub ch f i
  have v := Erdos556.OddSmall.Low.rangeParity b sub ch f j
  have h := b _ (sub _ (P.get_mem _)) _ (sub _ (P.get_mem _)) e
  revert h u v
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem internal (p : Seed G S x y ℓ P) (b : Bip G S s) (cut : ℓ=4 ∨ ℓ=8) :
    edges G P.toFinset ≤ P.length-1+limit ℓ P.length ∧
    (ℓ=4 → P.length=11 → edges G P.toFinset=12 →
      ∀ i j : Fin P.length, i.val=1 → j.val=10 → G.Adj (P.get i) (P.get j)) := by
  let f := fun i : ℕ => P[i]?.getD x
  have fv (i : Fin P.length) : f i.val = P.get i := by simp [f]
  let A := (range (P.length-1)).image fun i => (f i, f (i+1))
  let B := (slots ℓ (P.length % 2)).image fun z => (f z.1,f (P.length-1-z.2))
  let D := A ∪ B
  have front {i j : Fin P.length} (lt : i.val < j.val) (e : G.Adj (P.get i) (P.get j)) :
      (P.get i,P.get j) ∈ D := by
    have cap := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e)
    simp only [List.length_nil,Nat.add_zero] at cap
    rcases cap with le|far
    · apply mem_union_left
      exact mem_image.mpr ⟨i.val,mem_range.mpr (by omega),by simp only [show i.val+1=j.val by omega,fv]⟩
    have o := p.odd b e
    apply mem_union_right
    refine mem_image.mpr ⟨(i.val,P.length-1-j.val),?_,?_⟩
    · simp only [slots,mem_filter,mem_product,mem_range]
      omega
    · simp only [show P.length-1-(P.length-1-j.val) = j.val by omega,fv]
  let C := P.toFinset
  let E := (C ×ˢ C).filter fun z => G.Adj z.1 z.2
  have count : #E = 2*edges G C := by
    rw [←hand]
    unfold E
    rw [card_filter,sum_product]
    simp only [d,N,card_filter]
  have sub : E ⊆ D ∪ D.image Prod.swap := by
    rintro ⟨u,v⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp l)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact mem_union_left _ (front lt e)
    · have := Fin.ext eq
      subst i
      exact absurd rfl e.ne
    exact mem_union_right _ (mem_image.mpr ⟨_,front gt e.symm,rfl⟩)
  have ac : #A ≤ P.length-1 := card_image_le.trans (card_range _).le
  have bc : #B ≤ limit ℓ P.length := card_image_le.trans (slotsBound cut)
  have dc : #D ≤ #A + #B := card_union_le ..
  have ec := (card_le_card sub).trans (card_union_le ..)
  have ic : #(D.image Prod.swap) ≤ #D := card_image_le
  constructor
  · change edges G C ≤ _
    omega
  intro e v s i j hi hj
  change edges G C = 12 at s
  have eq : E = D ∪ D.image Prod.swap := by
    apply eq_of_subset_of_card_le sub
    have z := card_union_le D (D.image Prod.swap)
    rw [limit,if_pos e] at bc
    omega
  have m : (P.get i,P.get j) ∈ E := by
    rw [eq]
    refine mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(i.val,0),?_,?_⟩))
    · simp [slots,e,v,hi]
    simp only [fv,show P.length-1-0=j.val by omega]
  exact (mem_filter.mp m).2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem window (p : Seed G S x y ℓ P) (b : Bip G S s) (cut : ℓ=4 ∨ ℓ=8) (long : 11 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-(ℓ-5))).toFinset z ≤ 2 := by
  let T := P.take (P.length-(ℓ-5))
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-(ℓ-5) ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length+3 ≤ j.val-i.val+ℓ := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,sub,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := sub _ (P.get_mem i)
      have mj := sub _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  change #C ≤ 2
  by_cases h : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-(ℓ-5)
  have hj : J.Nonempty := by
    obtain ⟨u,m⟩ := h
    obtain ⟨i,hi,rfl⟩ := pos _ m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m,hi⟩⟩
  obtain ⟨i,mi,min⟩ := exists_min_image J Fin.val hj
  have ci := (mem_filter.mp mi).2.1
  have rest : #(C.erase (P.get i)) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vj,vp⟩ := mem_erase.mp hv
    obtain ⟨wj,wp⟩ := mem_erase.mp hw
    obtain ⟨j,jb,rfl⟩ := pos _ vp
    obtain ⟨k,kb,rfl⟩ := pos _ wp
    have ij : i.val < j.val := lt_of_le_of_ne (min j (mem_filter.mpr ⟨mem_univ _,vp,jb⟩))
      (fun e => vj (congrArg P.get (Fin.ext e.symm)))
    have ik : i.val < k.val := lt_of_le_of_ne (min k (mem_filter.mpr ⟨mem_univ _,wp,kb⟩))
      (fun e => wj (congrArg P.get (Fin.ext e.symm)))
    have a := space ci vp ij
    have d := space ci wp ik
    rcases Nat.lt_trichotomy j.val k.val with lt|e|gt
    · have := space vp wp lt; omega
    · exact congrArg P.get (Fin.ext e)
    · have := space wp vp gt; omega
  have := card_erase_add_one ci
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem charge (p : Seed G S x y ℓ P) (b : Bip G S s) (st : strict G k S)
    (cut : ℓ=4 ∨ ℓ=8) (long : 11 ≤ P.length) :
    k*(P.length-(ℓ-5)) < P.length-1+limit ℓ P.length + 2*(#S-P.length) := by
  let C := P.toFinset
  let W := (P.take (P.length-(ℓ-5))).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-(ℓ-5) := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.window b cut long hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := Erdos556.OddSmall.Low.Initial.costRange st cs wc (by omega)
  have e : edges G C ≤ _ := (p.internal b cut).1
  rw [ws] at a
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem saturate (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (n : #S ≤ 33) (l : P.length=11) :
    edges G P.toFinset = 12 ∧ ∀ z ∈ S \ P.toFinset, d G P.toFinset z = 2 := by
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have eq : #C = 11 := (List.toFinset_card_of_nodup p.path.1).trans l
  have us : #U ≤ 22 := by
    unfold U;rw [card_sdiff_of_subset cs,eq];omega
  have low (z : V) (hz : z ∈ U) : d G C z ≤ 2 := by
    simpa only [show 4-5=0 by decide,Nat.sub_zero,List.take_length] using
      p.window b (Or.inl rfl) l.ge hz
  have ext := sum_le_sum low
  rw [sum_const,smul_eq_mul] at ext
  have a := Erdos556.OddSmall.Low.Initial.costRange st cs (Subset.refl C) (by omega)
  have e : edges G C ≤ 12 := by
    have t := (p.internal b (Or.inl rfl)).1
    rw [l] at t
    exact t
  change edges G C = 12 ∧ ∀ z ∈ U, d G C z = 2
  change 5 * #C + _ < _ + ∑ z ∈ U, d G C z at a
  refine ⟨by omega,?_⟩
  intro z hz
  have x := low z hz
  have t := sum_le_sum (s:=U.erase z) fun w hw => low w (mem_erase.mp hw).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at t
  have r := sum_erase_add _ (d G C) hz
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem eleven (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (n : #S ≤ 33) (l : P.length=11) : False := by
  let i : Fin P.length := ⟨0,by omega⟩
  let j : Fin P.length := ⟨1,by omega⟩
  let r : Fin P.length := ⟨2,by omega⟩
  let t : Fin P.length := ⟨10,by omega⟩
  have iv : i.val = 0 := rfl
  have jv : j.val = 1 := rfl
  have rv : r.val = 2 := rfl
  have tv : t.val = 10 := rfl
  have ins (a : Fin P.length) : P.get a ∈ S := p.path.2.1 _ (P.get_mem a)
  have inj : Function.Injective P.get := fun _ _ => p.path.1.get_inj_iff.mp
  obtain ⟨e,all⟩ := p.saturate b st n l
  have chord := (p.internal b (Or.inl rfl)).2 rfl l e j t jv tv
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have off (z) (hz : z ∈ U) : z ∉ P := fun m => (mem_sdiff.mp hz).2 (List.mem_toFinset.mpr m)
  have ext (a) (ha : a ∈ S) (lo : d G C a ≤ 5) : ∃ z ∈ U, G.Adj a z := by
    have h := strict_degree G st a ha
    rw [split_d G cs] at h
    have pos : 0 < #(N G U a) := by change 0 < d G (S \ C) a;omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    exact ⟨z,mem_filter.mp hz⟩
  have few : d G C (P.get i) ≤ 5 := by
    let u : Fin P.length := ⟨9,by omega⟩
    have uv : u.val=9 := rfl
    have sub : N G C (P.get i) ⊆ {P.get j,P.get u,P.get t} := by
      intro v hv
      obtain ⟨m,ed⟩ := mem_filter.mp hv
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
      have ne := ed.ne
      have lt : i.val < a.val := by
        by_contra! h; exact ne (congrArg P.get (Fin.ext (by omega)))
      have ch := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (fun _ => ed)
      simp only [List.length_nil] at ch
      rcases show a=j ∨ a=u ∨ a=t by
        have : a.val=j.val ∨ a.val=u.val ∨ a.val=t.val := by omega
        exact this.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext) with rfl|rfl|rfl <;> simp
    have z := card_insert_le (P.get j) {P.get u,P.get t}
    have h := card_insert_le (P.get u) {P.get t}
    rw [card_singleton] at h
    exact (card_le_card sub).trans (by omega)
  obtain ⟨z,hz,iz⟩ := ext _ (ins i) few
  have nz := off z hz
  have zs := (mem_sdiff.mp hz).1
  have two : #({P.get i} : Finset V) < #(N G C z) := by
    rw [card_singleton];change 1 < d G P.toFinset z;rw [all z hz];decide
  obtain ⟨a,ha,miss⟩ := exists_mem_notMem_of_card_lt_card two
  obtain ⟨ma,za⟩ := mem_filter.mp ha
  obtain ⟨h,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ma)
  have lt : i.val < h.val := by
    by_contra! small
    exact miss (mem_singleton.mpr (congrArg P.get (Fin.ext (by omega))))
  have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
    (by simpa using iz) (by simpa using za) (by simp)
  simp only [List.length_cons,List.length_nil] at cap
  have same : s (P.get h) = s (P.get i) := by
    have x := b _ zs _ (ins i) iz.symm
    have y := b _ zs _ (ins h) za
    revert x y
    cases s z <;> cases s (P.get h) <;> cases s (P.get i) <;> simp
  have ev : h.val % 2 = 0 := by
    have a := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1
    exact (a h).mp (same.trans ((a i).mpr (by omega)))
  by_cases close : h.val = 2
  · have hr : h = r := Fin.ext close
    subst h
    have e₁ : G.Adj (P.get j) (P.get r) := p.path.2.2.1.getElem 1 (by omega)
    have hd : P.get i = x := by
      have a := p.path.2.2.2.1
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at a
      exact Option.some.inj a
    have tl : P.get t = y := by
      have a := p.path.2.2.2.2
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at a
      exact (congrArg P.get (show t=⟨P.length-1,by omega⟩ from Fin.ext (by simp;omega))).trans
        (Option.some.inj a)
    have out (a : Fin P.length) : z ≠ P.get a := fun e => nz (e ▸ P.get_mem a)
    have nd : [P.get i,z,P.get r,P.get j,P.get t].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
        inj.eq_iff,not_false_eq_true]
      have ne (a b : Fin P.length) (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)
      grind
    have small := p.least [P.get i,z,P.get r,P.get j,P.get t]
      ⟨nd,by
        intro u hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl <;> first | exact zs | exact ins _
      ,by
        simp only [List.isChain_cons_cons]
        exact ⟨iz,za,e₁.symm,chord,by simp⟩
      ,congrArg some hd,congrArg some tl⟩ (by simp)
    simp [l] at small
  have ht : h = t := Fin.ext (by omega)
  subst h
  obtain ⟨w,hw,zw⟩ := ext z zs (by change d G P.toFinset z ≤ 5;rw [all z hz];decide)
  have nw := off w hw
  have ws := (mem_sdiff.mp hw).1
  have ww : 0 < #(N G P.toFinset w) := by change 0 < d G P.toFinset w;rw [all w hw];decide
  obtain ⟨v,m⟩ := card_pos.mp ww
  obtain ⟨mv,wv⟩ := mem_filter.mp m
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mv)
  by_cases far : 4 ≤ a.val
  · have f := p.cut (i:=i) (j:=a) (by omega) (R:=[z,w]) (by simp [zw.ne])
      (by simp [zs,ws]) (by simp [nz,nw]) (by simp [zw])
      (by simpa using iz) (by simpa using wv) (by simp)
    simp only [List.length_cons,List.length_nil] at f
    omega
  have f := p.cut (i:=a) (j:=t) (by omega) (R:=[w,z]) (by simp [zw.ne.symm])
    (by simp [zs,ws]) (by simp [nz,nw]) (by simp [zw.symm])
    (by simpa using wv.symm) (by simpa using za) (by simp)
  simp only [List.length_cons,List.length_nil] at f
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem even (p : Seed G S x y ℓ P) (b : Bip G S s) (d : s x ≠ s y) :
    P.length % 2 = 0 := by
  obtain ⟨_,sub,ch,hd,last⟩ := p.path
  have pos : 0 < P.length := by
    cases P with
    | nil => simp at hd
    | cons => simp
  have pr := Erdos556.OddSmall.Low.rangeParity b sub ch hd ⟨P.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
  simp only [List.get_eq_getElem,last] at pr
  have t := mt pr.mpr (Ne.symm d)
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem leastSeed (start : ∃ Q : List V, PathOn G S x y Q ∧ ℓ ≤ Q.length) :
    ∃ P, Seed G S x y ℓ P := by
  classical
  let good := fun n => ∃ P, PathOn G S x y P ∧ ℓ ≤ P.length ∧ P.length=n
  have ex : ∃ n, good n := by obtain ⟨Q,q,l⟩ := start; exact ⟨_,Q,q,l,rfl⟩
  obtain ⟨P,pp,len,e⟩ := Nat.find_spec ex
  refine ⟨P,pp,len,?_⟩
  intro R path large
  rw [e]
  exact Nat.find_min' ex ⟨R,path,large,rfl⟩

end Seed

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shortSeed (b : Bip G S s) (st : strict G k S)
    (cases : (8 ≤ k ∧ k ≤ 9 ∧ ℓ=8 ∧ (#S ≤ 7*k+1 ∨ #S ≤ 8*k ∧ s x ≠ s y)) ∨
      (5 ≤ k ∧ k ≤ 9 ∧ #S ≤ 8*k-7 ∧ ℓ=4))
    (start : ∃ Q : List V, PathOn G S x y Q ∧ ℓ ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ ℓ ≤ P.length ∧ P.length ≤ 2*k := by
  obtain ⟨P,p⟩ := Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  have pay := p.charge b st (by omega) (by omega)
  unfold Seed.limit at pay
  rcases cases with ⟨lo,hi,rfl,h⟩|⟨lo,hi,sz,rfl⟩
  · have par : #S ≤ 7*k+1 ∨ #S ≤ 8*k ∧ P.length % 2=0 :=
      h.imp_right (fun d => ⟨d.1,p.even b d.2⟩)
    rcases show k=8 ∨ k=9 by omega with rfl|rfl <;>
      simp only [show ¬8=4 by decide,ite_false] at pay <;> split at pay <;> omega
  rw [if_pos rfl] at pay
  rcases show k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega with rfl|rfl|rfl|rfl|rfl
  · exact p.eleven b st (by omega) (by omega)
  all_goals omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shortSeedTight (b : Bip G S s) (st : strict G k S)
    (hk : 8 ≤ k) (up : k ≤ 9) (size : #S ≤ 6*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 2*k-4 := by
  obtain ⟨P,p⟩ := Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  have pay := p.charge b st (Or.inl rfl) (by omega)
  rw [Seed.limit,if_pos rfl] at pay
  rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> omega

end Erdos556.OddEarly
end

-- OddPanFinish
section
namespace Erdos556.OddPanFinish
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddMid (need weakBound)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def w (k r : ℕ) := 9*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 18*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 18*need k l r
def table (k l r : ℕ) :=
  12*target r + k < need k l r ∧
  testAt k l r 13 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem verify : ∀ i : Fin 3, ∀ j : Fin 14, ∀ s : Fin 15,
    2*(20+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(20+i.val) →
    table (20+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert (hk : 20 ≤ k) (up : k ≤ 22) (hl : 17 ≤ l) (odd : l % 2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 16) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-20,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 20+(k-20)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem interpolate {m n : ℕ} (ma : 13 ≤ m) (mn : m ≤ n)
    (a : testAt k l r 13 t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-13) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem margin {m a h : ℕ} (hk : 20 ≤ k) (hi : r ≤ 16)
    (ma : 13 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 9*(k+2*(k*t)) + 9*a + 9*(target r*a) <
      9*(k*a) + k*h + 9*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) k
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+18*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+18*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 9*target r+9 = 9*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem mixed (hk : 20 ≤ k) (low : 25 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    9 * OddGeneral.contacts G C U + 9*edges G U + k*#H ≤
      9*edges G L + l*#U + 9*(k*#H + #L + k + k*t) := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      9*d G C x ≤ W x + 9 + 9*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 9 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      9*d G C x + 9*d G U x + k ≤ W x + 9*k + 9*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 9 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have := Nat.mul_le_mul_right (d G U x) b
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 9 * (∑ x ∈ U, d G C x) + 9*edges G U + k*#H ≤
    9*edges G L + l*#U + 9*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exterior20 (hk : 20 ≤ k) (up : k ≤ 22) (lo : 2 ≤ r) (hi : r ≤ 16)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (ht : t ≤ 1) (att : t=1 → #S ≤ 4*k+2) (st : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l % 2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  have tk := Nat.mul_le_mul_left k ht
  rw [mul_one] at tk
  by_cases small : #U ≤ 12
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 12 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk (by omega : 25 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 9 * OddGeneral.contacts G C U + 9*edges G U + k*#H ≤
    9*edges G L + l*#U + 9*(k*#H + #L + k + k*t) at d
  have num := margin hk hi (show 13 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem smallPan (hk : 20 ≤ k) (up : k ≤ 22) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (o : OddBlock.OddIn G S) (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 17 ≤ l ∧ l % 2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-16)) ≤
        pairs (min l (2*k-16)) + peelCost l := by
  have long := OddLong.long G hk weak o nc
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  refine ⟨l,C,sub,hl,odd,hu,hC,cycle,missing,?_⟩
  obtain ⟨D,dc,δ,dense⟩ := adaptive G C
  rw [hC] at dense
  have dl := (card_le_card dc).trans hC.le
  by_cases little : #D ≤ 2*k-16
  · have cost := price_mono (d:=#D) (n:=min l (2*k-16)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r = 2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have rt : r ≤ 16 := by omega
  have card : #(S \ C)+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have aa := (demands G h sub (by omega)).2
  have credit : k * #(S \ C) + need k l r ≤
      OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t := by
    rw [← card,Nat.mul_add] at aa
    unfold need
    rw [show 2*k+1-r = #D by omega]
    have fee : peelCost l ≤ peelCost #D + k * (l-#D) := by
      suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
        from this l dl le_rfl
      intro i le
      induction i, le using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro small
        have := ih (by omega)
        rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
        omega
    have kd := Nat.mul_le_mul_left k dl
    rw [Nat.mul_sub] at fee
    have cost : pairs #D ≤ k * #D := by
      unfold pairs
      have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
      omega
    omega
  have full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0 := by
    intro big
    have h0 := weakBound h ht weak
    have := attached
    by_cases z : t=1
    · have := attached z;omega
    omega
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior20 hk up lo rt size (by omega) ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := OddPan.short14 e (by omega) (Or.inr ⟨hk,rt⟩) sd count cap weak full
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)

def charge (k l m : ℕ) :=
  (l*m + k*m + k*(l-(k+1)) - k*k) / (k+1)

def price (k l m g : ℕ) :=
  let d := min l (2*k-16)
  pairs d + peelCost l + charge k l (m-l) ≤ peelCost d + k*l + g

def certLoss (k l : ℕ) :=
  let d := min l (2*k-16)
  price k l (8*k+1) 85 ∧ price k l (8*k+1-17) 35 ∧ price k l (8*k+1-34) 0 ∧
  pairs d + peelCost l + charge k l (4*k+2-l) + k ≤ peelCost d + k*l ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-l) ≤ k*l

instance (k l : ℕ) : Decidable (certLoss k l) := by unfold certLoss price;infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lossTable : ∀ i : Fin 3, ∀ j : Fin 14, 17+2*j.val < 2*(20+i.val) →
    certLoss (20+i.val) (17+2*j.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lossCheck (hk : 20 ≤ k) (up : k ≤ 22)
    (hl : 17 ≤ l) (odd : l % 2=1) (hu : l+1 ≤ 2*k) : certLoss k l := by
  have h := lossTable ⟨k-20,by omega⟩ ⟨(l-17)/2,by omega⟩
  simp only [show 20+(k-20)=k by omega,show 17+2*((l-17)/2)=l by omega] at h
  exact h (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem contactCharge (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 2*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  change #U ≤ m at um
  have pay := singleton (k:=k) hm (counts_le.trans um)
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega

open OddBlock
variable {H : Finset V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem unattached (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 20 ≤ k) (ku : k ≤ 22) (global : #H ≤ 8*k+1) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ l, ∃ C ⊆ H, 17 ≤ l ∧ l % 2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G H (l+2) ∧ edges G C + peelCost (min l (2*k-16)) ≤
        pairs (min l (2*k-16)) + peelCost l := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) (by omega) free
  have low := at_most_one G st pc
  have nc := no_cut G global (by omega) st pc least occ
  by_cases eq : S = H
  · subst S
    exact smallPan hk ku (by decide : 0 ≤ 1) lo global (by simp) (strict_block G st)
      low nc occ free
  have cap := small_piece G global st pc least eq
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ :=
    smallPan hk ku le_rfl lo (by omega) (fun _ => cap) bl low nc occ free
  have lim := (lossCheck hk ku hl o hu).2.2.2.1
  have um : #(S \ C) ≤ 4*k+2-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G bl sub (by omega)).1
  rw [hC,mul_one] at d
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem single (hk : 20 ≤ k) (ku : k ≤ 22) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1))
    (x : V) (_hx : x ∈ H) (miss : ¬OddIn G (H.erase x)) : ¬OddIn G H := by
  intro odd
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,_⟩ := unattached G hk ku size st odd avoid
  have cx : x ∈ C := by
    by_contra no
    obtain ⟨f,fi,fm,fe⟩ := cycle
    exact miss ⟨l,by omega,o,f,fi,fun i =>
      mem_erase.mpr ⟨by intro h; exact no (h ▸ fm i),sub (fm i)⟩,fe⟩
  have sm : ¬OddIn G (C.erase x) := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact miss ⟨j,hj,jo,f,fi,fun i => erase_subset_erase _ sub (fm i),fe⟩
  have cost := mantel G sm
  rw [card_erase_of_mem cx,hC] at cost
  have cut := split_edges G (singleton_subset_iff.mpr cx)
  have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  rw [one,sdiff_singleton_eq_erase,sum_singleton] at cut
  have le : d G (C.erase x) x ≤ l-1 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_erase_of_mem cx,hC]
  have um : #(H \ C) ≤ 8*k+1-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G (strict_block G st) sub (by omega)).1
  rw [hC,mul_zero] at d
  have lim := (lossCheck hk ku hl o hu).2.2.2.2
  omega

def budget (k m : ℕ) :=
  if m+34 ≤ 8*k+1 then 0 else if m+17 ≤ 8*k+1 then 35 else 120

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem step (hk : 20 ≤ k) (ku : k ≤ 22) (size : #S ≤ 8*k+1)
    (st : strict G k S) (avoid : ¬Occurs G S (2*k+1)) (oddS : OddIn G S) :
    ∃ R ⊆ S, #R+17 ≤ #S ∧
      edges G S + k*#R + budget k #R ≤ edges G R + k*#S + budget k #S := by
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ := unattached G hk ku size st oddS avoid
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  refine ⟨R,rs,by omega,?_⟩
  obtain ⟨big,mid,small,_⟩ := lossCheck hk ku hl o hu
  have pay {m g : ℕ} (cap : #S ≤ m) (min : 2*k ≤ m-l) (e : price k l m g) :
      edges G S + k*#R ≤ edges G R + k*#S + g := by
    have ch := contactCharge hl hu hC sub cycle missing min (show #U ≤ m-l by omega)
    unfold price at e
    rw [hC] at sep
    change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l (m-l) at ch
    omega
  unfold budget
  by_cases s : #S+34 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-34) (by omega) small
    split_ifs <;> omega
  by_cases t : #S+17 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-17) (by omega) mid
    split_ifs <;> omega
  have := pay size (by omega) big
  split_ifs <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem gain (hk : 20 ≤ k) (ku : k ≤ 22) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ B : Finset V, ¬ OddIn G B ∧ edges G H + k*#B ≤ edges G B + k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases odd : OddIn G H
    · obtain ⟨R,rs,sm,credit⟩ := step hk ku size st avoid odd
      obtain ⟨T,tr,tg,best⟩ := optimize G R k
      have le := card_le_card tr
      have th := tr.trans rs
      have price : budget k #T ≤ budget k #R := by unfold budget; split_ifs <;> omega
      have no : ¬ Occurs G T (2*k+1) := by
        rintro ⟨f,fi,fm,fe⟩
        exact avoid ⟨f,fi,fun i => th (fm i),fe⟩
      obtain ⟨B,b0,bp⟩ := ih T ⟨th,fun h => by have := card_le_card h;omega⟩ (by omega) tg no
      exact ⟨B,b0,by omega⟩
    exact ⟨H,odd,by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_odd20 (n : ℕ) (hn : 41 ≤ n) (odd : n % 2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 47 ≤ n
  · exact OddMid.ramsey_odd23 n high odd
  intro c
  let k := n/2
  have hk : 20 ≤ k := by unfold k;omega
  have up : k ≤ 22 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have limit (H : Finset (Vertex (4*n-3))) : #H ≤ 8*k+1 :=
    (card_le_univ _).trans (by simp [eq])
  have none (g : Color) (H : Finset (Vertex (4*n-3))) :
      ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  apply OddSmallRound.ofGain (by omega) up eq avoid
  · intro g H st
    obtain ⟨B,b0,be⟩ := gain hk up (limit H) st (none g H)
    have pay : budget k #H ≤ 15*k-142 := by unfold budget; split_ifs <;> omega
    exact ⟨B,b0,by omega⟩
  intro g H st
  exact single hk up (limit H) st (none g H)

end Erdos556.OddPanFinish
end

-- OddSmallEar
section
namespace Erdos556.OddSmallEar
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddMid (need weakBound)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

def w (k r : ℕ) := 7*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) (k+5)
def testAt (k l r m t : ℕ) :=
  2*l*m + 20 + 14*(k+2*(k*t)) + 4*(w k r-min (w k r) (k+5)) <
    alpha k r*m + 14*need k l r
def table (k l r : ℕ) :=
  9*target r + k < need k l r ∧
  testAt k l r 10 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem verify : ∀ i : Fin 4, ∀ j : Fin 11, ∀ s : Fin 13,
    2*(16+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(16+i.val) →
    table (16+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert (hk : 16 ≤ k) (up : k ≤ 19) (hl : 17 ≤ l) (odd : l % 2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 14) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-16,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 16+(k-16)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem interpolate {m n : ℕ} (ma : 10 ≤ m) (mn : m ≤ n)
    (a : testAt k l r 10 t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-10) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem margin {m a h : ℕ} (hk : 16 ≤ k) (hi : r ≤ 14)
    (ma : 10 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 10 + 7*(k+2*(k*t)) + 7*a + 7*(target r*a) <
      7*(k*a) + (k+5)*h + 7*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) (k+5)
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k+5 by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+20+14*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+14*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm (k+5)] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 7*target r+7 = 7*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem mixed (hk : 16 ≤ k) (ht : t ≤ 1) (low : 19 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    7 * OddGeneral.contacts G C U + 7*edges G U + (k+5)*#H ≤
      7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10 := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      7*d G C x ≤ W x + 7 + 7*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 7 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      7*d G C x + 7*d G U x + (k+5) ≤ W x + 7*k + 7*(d G C x-k) +
        (if k < d G C x then 5 else 0) + (if d G S x ≤ k then 5 else 0) := by
    have a := (mem_filter.mp hx).2
    have b : 7 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have base := Nat.mul_le_mul_right (d G U x) b
    by_cases hi : k < d G C x
    · rw [if_pos hi];omega
    rw [if_neg hi]
    by_cases weak : d G S x ≤ k
    · rw [if_pos weak];omega
    rw [if_neg weak]
    rw [split_d G sub x] at weak
    have p : 1 ≤ d G U x := by unfold U;omega
    have w := Nat.mul_le_mul_left (d G C x-7) p
    rw [Nat.mul_one,Nat.sub_mul] at w
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have rare : #(H.filter fun x => k < d G C x) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,xa⟩ := mem_filter.mp hx
    obtain ⟨b,ya⟩ := mem_filter.mp hy
    by_contra ne
    have := pair_cap G (by omega) hC sub cycle avoid x (hs a) y (hs b) ne
    omega
  have rare' : #(H.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (hs.trans sdiff_subset))).trans
      (weak.trans ht)
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 7 * (∑ x ∈ U, d G C x) + 7*edges G U + (k+5)*#H ≤
    7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10
  rw [Nat.mul_comm #H k] at q
  rw [Nat.add_mul (k) 5]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exterior16 (hk : 16 ≤ k) (up : k ≤ 19) (lo : 2 ≤ r) (hi : r ≤ 14)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (ht : t ≤ 1) (att : t=1 → #S ≤ 4*k+2) (st : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l % 2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  have tk := Nat.mul_le_mul_left k ht
  rw [mul_one] at tk
  by_cases small : #U ≤ 9
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 9 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk ht (by omega : 19 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 7 * OddGeneral.contacts G C U + 7*edges G U + (k+5)*#H ≤
    7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10 at d
  have num := margin hk hi (show 10 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutoff (hk : 16 ≤ k) (up : k ≤ 19) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1) (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S) (avoid : ¬Occurs G S (2*k+1))
    (hl : 17 ≤ l) (odd : l % 2=1) (hu : l+1 ≤ 2*k) (hC : #C=l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (missing : ¬Occurs G S (l+2)) :
    edges G C + peelCost (min l (2*k-14)) ≤ pairs (min l (2*k-14)) + peelCost l := by
  obtain ⟨D,dc,δ,price⟩ := adaptive G C
  have dl := (card_le_card dc).trans hC.le
  rw [hC] at price
  by_cases small : #D ≤ 2*k-14
  · have a := price_mono (d:=#D) (n:=min l (2*k-14)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r=2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have hi : r ≤ 14 := by omega
  have card : #(S \ C)+l=#S := by rw [← hC];exact card_sdiff_add_card_eq_card sub
  have debt := (demands G h sub (by omega)).2
  rw [← card,Nat.mul_add] at debt
  have credit : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) +
      edges G (S \ C) + k*t := by
    unfold need
    rw [show 2*k+1-r=#D by omega]
    have lower := debt
    have z := Nat.mul_le_mul_left k dl
    have b : pairs #D ≤ k * #D := by
      unfold pairs
      have y := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at y
      omega
    have p : peelCost l ≤ peelCost #D + k * (l-#D) := by
      suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
        from this l dl le_rfl
      intro i le
      induction i, le using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro small
        have := ih (by omega)
        rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
        omega
    rw [Nat.mul_sub] at p
    omega
  have sd := dc.trans sub
  obtain ⟨L,ls,pay⟩ := exterior16 hk up lo hi size cap ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := OddPan.short14 e hk (Or.inl hi) sd count cap weak (by
    intro wide
    have bound := weakBound h ht weak
    by_cases t1 : t = 1
    · have := attached t1;omega
    omega)
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)

end Erdos556.OddSmallEar
end

-- NineEmpty
section
namespace Erdos556.Nine.Gap

open Finset Detour

variable {V : Type} [DecidableEq V] {S U : Finset V} {a : V → Nat}
  {w : V → V → Nat} {ℓ : Nat} {P M : List V} {x y : V}

structure Short (U : Finset V) (w : V → V → Nat) (a : V → Nat) (ℓ : Nat) : Prop where
  sym : ∀ x y, w x y = w y x
  loop : ∀ x, w x x = 0
  weight : ∀ x y, 0 < w x y → w x y ≤ a x + a y
  pack : ∀ P, Walk U w P → (P.map a).sum ≤ ℓ

namespace Short

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem endSum (s : Short U w a ℓ) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length) (hd : P.head? = some x) :
    ∑ z ∈ S, w x z = (P.map (w x)).sum := by
  rw [←List.sum_toFinset _ p.nd]
  symm
  apply Finset.sum_subset (fun _ m => p.sub _ (List.mem_toFinset.mp m))
  intro z mz out
  by_contra! bad
  have ext : Walk S w (z::P) := by
    refine ⟨?_,List.nodup_cons.mpr ⟨fun m => out (List.mem_toFinset.mpr m),p.nd⟩,
      List.isChain_cons.mpr ⟨?_,p.chain⟩⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl|t
      · exact mz
      · exact p.sub _ t
    · rw [hd]
      simpa [s.sym z x] using Nat.pos_of_ne_zero bad
  have := maximal _ ext
  simp at this

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem closedSum (s : Short U w a ℓ) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length)
    (hd : P.head? = some x) (tl : P.getLast? = some y) (e : 0 < w y x)
    (z : V) (m : z ∈ P) : ∑ t ∈ S, w z t = (P.map (w z)).sum := by
  obtain ⟨A,D,rfl⟩ := List.mem_iff_append.mp m
  by_cases empty : A = []
  · subst A; exact s.endSum p maximal rfl
  have h : A.head? = some x := by rwa [List.head?_append_of_ne_nil _ empty] at hd
  have t : (z :: D).getLast? = some y := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at tl
  have perm : (A ++ z::D).Perm (z::D ++ A) := List.perm_append_comm
  have path : Walk S w (z::D ++ A) := by
    obtain ⟨l,r,_⟩ := List.isChain_append.mp p.chain
    exact ⟨fun i n => p.sub _ (perm.mem_iff.mpr n),perm.nodup p.nd,
      List.isChain_append.mpr ⟨r,l,by simpa [h,t] using e⟩⟩
  rw [(perm.map _).sum_eq]
  exact s.endSum path (fun _ q => (maximal _ q).trans perm.length_eq.le) rfl

private def Best (S : Finset V) (w : V → V → Nat) (a : V → Nat)
    (P : List V) (x y : V) : Prop :=
  Walk S w P ∧ P.head? = some x ∧ P.getLast? = some y ∧
    (∀ Q, Walk S w Q → Q.length ≤ P.length) ∧
    ∀ Q i j, Walk S w Q → Q.head? = some i → Q.getLast? = some j →
      Q.length = P.length → a x + a y ≤ a i + a j

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem existsBest (S : Finset V) (w : V → V → Nat) (a : V → Nat)
    (ne : S.Nonempty) : ∃ P x y, Best S w a P x y := by
  classical
  let F := fun n => ∃ P, Walk S w P ∧ P.length = n
  obtain ⟨z,m⟩ := ne
  have one : F 1 := ⟨[z],⟨by simpa,by simp,by simp⟩,rfl⟩
  have bd := card_pos.mpr (show S.Nonempty from ⟨z,m⟩)
  let k := Nat.findGreatest F S.card
  obtain ⟨P,p,e⟩ := Nat.findGreatest_spec bd one
  have pos : 1 ≤ k := Nat.le_findGreatest bd one
  have np : P ≠ [] := by rintro rfl; exact Nat.ne_of_lt pos e
  let good := fun n => ∃ Q x y, Walk S w Q ∧ Q.head? = some x ∧ Q.getLast? = some y ∧
    Q.length = k ∧ a x + a y = n
  have ex : ∃ n, good n := ⟨_,P,_,_,p,List.head?_eq_some_head np,List.getLast?_eq_some_getLast np,e,rfl⟩
  obtain ⟨Q,x,y,q,hd,tl,len,val⟩ := Nat.find_spec ex
  refine ⟨Q,x,y,q,hd,tl,?_,?_⟩
  · intro R r
    rw [len]
    exact Nat.le_findGreatest r.bound ⟨R,r,rfl⟩
  · intro R i j r l t h
    rw [val]
    exact Nat.find_min' ex ⟨R,i,j,r,l,t,h.trans len,rfl⟩

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem flip (s : Short U w a ℓ) (p : Best S w a P x y) :
    Best S w a P.reverse y x := by
  obtain ⟨p,l,t,m,e⟩ := p
  refine ⟨p.reverse s.sym,by simpa using t,by simpa using l,by simpa,?_⟩
  intro Q i j q h k n
  rw [Nat.add_comm]
  exact e _ _ _ q h k (by simpa using n)

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rotate (s : Short U w a ℓ) (best : Best S w a P x y)
    {A D : List V} {u v : V} (eq : P = (A ++ [u]) ++ (v::D))
    (link : 0 < w x v) : a x ≤ a u ∧
      ∃ Q, Walk S w Q ∧ Q.head? = some u ∧ Q.getLast? = some y ∧ Q.length = P.length := by
  subst P
  obtain ⟨p,hd,tl,_,min⟩ := best
  let H := A ++ [u]
  have nh : H ≠ [] := by simp [H]
  have h : H.head? = some x := by rw [List.head?_append_of_ne_nil _ nh] at hd; exact hd
  have t : (v :: D).getLast? = some y := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at tl
  have perm : (H.reverse ++ v::D).Perm (H ++ v::D) :=
    List.Perm.append_right _ (List.reverse_perm _)
  have q : Walk S w (H.reverse ++ v::D) := by
    obtain ⟨l,r,_⟩ := List.isChain_append.mp p.chain
    have ch : H.reverse.IsChain (fun i j => 0 < w i j) :=
      List.isChain_reverse.mpr (l.imp fun i j z => by rw [s.sym]; exact z)
    exact ⟨fun _ m => p.sub _ (perm.mem_iff.mp m),perm.symm.nodup p.nd,
      List.isChain_append.mpr ⟨ch,r,by simpa [h] using link⟩⟩
  have l : (H.reverse ++ v::D).head? = some u := by simp [H]
  have r : (H.reverse ++ v::D).getLast? = some y := by
    rw [List.getLast?_append_of_ne_nil _ (by simp),t]
  exact ⟨Nat.le_of_add_le_add_right (min _ _ _ q l r perm.length_eq),
    _,q,l,r,perm.length_eq⟩

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem telescope {x y z t : V} (P : List V)
    (hd : P.head? = some z) (tl : P.getLast? = some t)
    (charge : ∀ (A D : List V) i j, P = (A ++ [i]) ++ (j::D) →
      w x j + w y i ≤ a i + a j) :
    (P.map (w x)).sum + (P.map (w y)).sum + a z + a t ≤
      2*(P.map a).sum + w x z + w y t := by
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hd
  induction Q generalizing z with
  | nil =>
    have h : z = t := Option.some.inj tl
    simp [h]
    omega
  | cons i Q ih =>
    have pair := charge [] Q z i rfl
    have k := ih (z := i) rfl (by simpa using tl) (by
      intro A D u v e
      exact charge (z::A) D u v (by rw [e];rfl))
    simp only [List.map_cons,List.sum_cons] at k ⊢
    omega

private def Ring (S : Finset V) (w : V → V → Nat) (k : Nat) :=
  ∃ P i j, Walk S w P ∧ P.head? = some i ∧ P.getLast? = some j ∧
    P.length = k ∧ 0 < w j i

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cheap (s : Short U w a ℓ) (sub : S ⊆ U) (p : Best S w a P x y)
    (open' : ¬ Ring S w P.length) : ∃ z ∈ S, a z + ∑ t ∈ S, w z t ≤ ℓ := by
  have charge : ∀ (A D : List V) i j, P = (A ++ [i]) ++ (j::D) →
      w x j + w y i ≤ a i + a j := by
    intro A D i j e
    by_cases first : 0 < w x j
    · obtain ⟨le,Q,q,h,t,len⟩ := s.rotate p e first
      have no : ¬0 < w y i := fun k => open' ⟨Q,i,y,q,h,t,len,k⟩
      have b := s.weight _ _ first
      omega
    by_cases last : 0 < w y i
    · have eq : P.reverse = (D.reverse ++ [j]) ++ (i::A.reverse) := by simp [e]
      have le := (s.rotate (s.flip p) eq last).1
      have b := s.weight _ _ last
      omega
    omega
  obtain ⟨path,hd,tl,max,_⟩ := p
  have c := telescope P hd tl charge
  rw [s.loop,s.loop] at c
  have start := s.endSum path max hd
  have stop := s.endSum (path.reverse s.sym) (by simpa) (x := y) (by simpa using tl)
  rw [List.map_reverse,List.sum_reverse] at stop
  have cost := s.pack _ (path.mono sub)
  by_cases low : a x + ∑ t ∈ S, w x t ≤ ℓ
  · exact ⟨x,path.sub _ (List.mem_of_mem_head? hd),low⟩
  · exact ⟨y,path.sub _ (List.mem_of_mem_getLast? tl),by omega⟩

def weightSum (w : V → V → Nat) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, w x y
def score (a : V → Nat) (w : V → V → Nat) (S : Finset V) :=
  2*(∑ x ∈ S, a x) + weightSum w S S

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem symSum (s : Short U w a ℓ) (S T : Finset V) :
    weightSum w S T = weightSum w T S := by
  unfold weightSum
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => s.sym _ _))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem merge (s : Short U w a ℓ) {T : Finset V} (dis : Disjoint S T) :
    score a w (S ∪ T) = score a w S + score a w T + 2*weightSum w S T := by
  have sum (X : Finset V) : weightSum w (S ∪ T) X = weightSum w S X + weightSum w T X :=
    Finset.sum_union dis
  unfold score
  rw [Finset.sum_union dis,sum,s.symSum S (S ∪ T),s.symSum T (S ∪ T),sum,sum,s.symSum T S]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem scoreBound (s : Short U w a ℓ) (S : Finset V) :
    score a w S ≤ 2*S.card*(∑ z ∈ S, a z) := by
  have pt : ∀ z ∈ S, 2*a z + ∑ t ∈ S, w z t ≤ S.card * a z + ∑ t ∈ S, a t := by
    intro z m
    rw [←smul_eq_mul S.card (a z),←sum_const,←sum_add_distrib]
    rw [←add_sum_erase _ (w z) m,←add_sum_erase _ (fun t => a z + a t) m,
      s.loop,Nat.zero_add,two_mul]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro t _
    by_cases pos : 0 < w z t
    · exact s.weight _ _ pos
    · omega
  have b := Finset.sum_le_sum pt
  simp only [sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at b
  unfold score weightSum
  rw [Nat.mul_assoc,two_mul (S.card * _)]
  exact b

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem weighted (s : Short U w a ℓ) (sub : S ⊆ U) : score a w S ≤ 2*ℓ*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨P,x,y,p⟩ := existsBest S w a ne
      by_cases closed : Ring S w P.length
      · obtain ⟨Q,i,j,q,hd,tl,n,e⟩ := closed
        let T := Q.toFinset
        have ts : T ⊆ S := fun _ m => q.sub _ (List.mem_toFinset.mp m)
        have tn : T.Nonempty := ⟨i,List.mem_toFinset.mpr (List.mem_of_mem_head? hd)⟩
        have dis : Disjoint T (S \ T) := Finset.disjoint_sdiff
        have eq : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset ts
        have cs := Finset.card_union_of_disjoint dis
        rw [eq] at cs
        have max : ∀ R, Walk S w R → R.length ≤ Q.length := fun R r =>
          (p.2.2.2.1 _ r).trans n.ge
        have vanish : weightSum w T (S \ T) = 0 := by
          apply Finset.sum_eq_zero
          intro z m
          have b := s.closedSum q max hd tl e z (List.mem_toFinset.mp m)
          rw [←List.sum_toFinset _ q.nd] at b
          change (∑ t ∈ S, w z t) = ∑ t ∈ T, w z t at b
          have l := Finset.sum_union (f := w z) dis
          rw [eq,b] at l
          omega
        have sum := s.merge dis
        rw [eq,vanish] at sum
        have cap : (∑ z ∈ T, a z) ≤ ℓ := by
          rw [List.sum_toFinset _ q.nd]
          exact s.pack _ (q.mono sub)
        have b := (s.scoreBound T).trans (Nat.mul_le_mul_left _ cap)
        have pos := Finset.card_pos.mpr tn
        have smaller := ih (S \ T) (Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset,fun eq => by rw [eq] at cs; omega⟩) (sdiff_subset.trans sub)
        rw [cs,Nat.mul_add,Nat.mul_right_comm 2 ℓ T.card]
        omega
      obtain ⟨z,m,b⟩ := s.cheap sub p closed
      have k := ih _ (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
      have sum := s.merge (show Disjoint ({z} : Finset V) (S.erase z) by simp)
      have same : ({z} : Finset V) ∪ (S.erase z) = S := by simp [m]
      have zero : score a w {z} = 2*a z := by simp [score,weightSum,s.loop]
      have inc : weightSum w {z} (S.erase z) = ∑ t ∈ S, w z t := by
        simp only [weightSum,sum_singleton]
        rw [←add_sum_erase _ _ m,s.loop,Nat.zero_add]
      rw [same,zero,inc] at sum
      rw [←Finset.card_erase_add_one m,Nat.mul_add,Nat.mul_one]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp [score,weightSum]

end Short

section Retained

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def kept (a : V → Nat) (x y : V) : Prop :=
  G.Adj x y ∧ 2 ≤ a x + a y

instance (a : V → Nat) (x y : V) : Decidable (kept G a x y) := by
  unfold kept
  infer_instance

def wt (a : V → Nat) (x y : V) : Nat :=
  if kept G a x y then a x + a y else 0

def keptDeg (a : V → Nat) (U : Finset V) (x : V) := (U.filter (kept G a x)).card

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem wt_pos (a : V → Nat) (x y : V) : 0 < wt G a x y ↔ kept G a x y := by
  unfold wt
  by_cases e : kept G a x y
  · rw [if_pos e]
    exact iff_of_true (by have := e.2; omega) e
  · simp [e]

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem wt_sym (a : V → Nat) (x y : V) : wt G a x y = wt G a y x := by
  simp only [wt,kept,G.adj_comm (v := x),Nat.add_comm (a x)]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem price
    (pack : ∀ P, Walk U (wt G a) P → (P.map a).sum ≤ ℓ) :
    (∑ x ∈ U, a x * (keptDeg G a U x + 1)) ≤ ℓ*U.card := by
  have h : Short U (wt G a) a ℓ := by
    refine ⟨wt_sym G _,?_,?_,pack⟩
    · intro x
      simp [wt,kept]
    · intro x y e
      rw [wt,if_pos ((wt_pos G a x y).mp e)]
  let f := fun x y => if kept G a x y then a x else 0
  have eq : ∀ x y, wt G a x y = f x y + f y x := by
    intro x y
    have k : kept G a y x ↔ kept G a x y := by
      simp only [kept,G.adj_comm (v := y),Nat.add_comm (a y)]
    simp only [wt,f,k]
    split <;> simp
  have sum : Short.weightSum (wt G a) U U = 2*(∑ x ∈ U, a x * keptDeg G a U x) := by
    unfold Short.weightSum
    simp only [eq,sum_add_distrib]
    rw [show (∑ x ∈ U, ∑ y ∈ U, f y x) = (∑ x ∈ U, ∑ y ∈ U, f x y) from sum_comm,←two_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    unfold f keptDeg
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have bd := h.weighted (Subset.refl U)
  rw [Short.score,sum,Nat.mul_assoc] at bd
  simp only [Nat.mul_add,Nat.mul_one,Finset.sum_add_distrib]
  omega

end Retained

end Erdos556.Nine.Gap
end
