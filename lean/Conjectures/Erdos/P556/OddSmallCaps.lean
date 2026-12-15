import Conjectures.Erdos.P556.GraphBridge
import Conjectures.Erdos.P556.Nine
import Conjectures.Erdos.P556.OddCoreBridge
import Conjectures.Erdos.P556.OddTwoColourRamsey
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- LevelsClosure
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {C S : Finset V} {n : Nat}

def Loose (C S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i, G.Adj (f i) (f (next i)) ∨ (f i ∈ C ∧ f (next i) ∈ C)

def allowed (T : Finset (V × V)) (x y : V) :=
  G.Adj x y ∨ (x,y) ∈ T ∨ (y,x) ∈ T

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem allows_symm {T : Finset (V × V)} {x y : V} (h : allowed G T x y) :
    allowed G T y x := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

private def flipAt (i : Fin n) (k : Fin n) : Fin n :=
  ⟨if k.val ≤ i.val then k.val else i.val + n - k.val, by split <;> omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem flipInj (i : Fin n) : Function.Injective (flipAt i) := by
  intro k j e
  have h := congrArg Fin.val e
  simp only [flipAt] at h
  apply Fin.ext
  split_ifs at h <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem next_inj : Function.Injective (@next n) := by
  intro i j eq
  have e := congrArg Fin.val eq
  apply Fin.ext
  by_cases a : i.val+1 < n
  · rw [next_val_of_lt a] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · rw [next_val_of_last (by omega)] at e; omega
  · rw [next_val_of_last (by omega)] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem flipCycle (T : Finset (V × V)) (v : Fin n → V)
    (a b i : Fin n) (ha : a.val = 0) (hb : b.val+1 = n)
    (hi : i.val+1 < n)
    (p : ∀ j, j.val+1 < n → allowed G T (v j) (v (next j)))
    (ib : G.Adj (v i) (v b)) (ai : G.Adj (v a) (v (next i))) :
    ∀ j, allowed G T (v (flipAt i j)) (v (flipAt i (next j))) := by
  intro j
  by_cases hj : j.val+1 < n
  · have nj := next_val_of_lt hj
    rcases lt_trichotomy j.val i.val with h|h|h
    · rw [show flipAt i j = j by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = next j by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact p _ hj
    · have e := Fin.ext h
      rw [show flipAt i j = i by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = b by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact Or.inl ib
    · have h' : (flipAt i (next j)).val + 1 < n := by
        simp only [flipAt]; split <;> omega
      have eq : flipAt i j = next (flipAt i (next j)) := by
        apply Fin.ext
        rw [next_val_of_lt h']
        simp only [flipAt]; split_ifs <;> omega
      rw [eq]
      exact allows_symm G (p _ h')
  · have nj := next_val_of_last (show j.val+1=n by omega)
    rw [show flipAt i j = next i by
          apply Fin.ext; rw [next_val_of_lt hi]; simp only [flipAt]; split <;> omega,
        show flipAt i (next j) = a by apply Fin.ext; simp only [flipAt]; split <;> omega]
    exact Or.inl ai.symm

variable [DecidableRel G.Adj]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem count_indices (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) :
    #(univ.filter fun i => G.Adj x (f i)) = d G S x := by
  have sub : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  unfold d N
  rw [eq,filter_image,card_image_of_injective _ inj]

def Ore (C S : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
    Finset.card S ≤ d G C x + d G C y ∨
      (∃ z ∈ S, z ∉ C ∧ (∀ w ∈ C, ¬ G.Adj z w) ∧ #S ≤ d G C x + d G C y + 2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem count_core (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) (sub : C ⊆ S) :
    #(univ.filter fun i => f i ∈ C ∧ G.Adj x (f i)) = d G C x := by
  have subf : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le subf (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  have eq' : N G C x = S.filter (fun u => u ∈ C ∧ G.Adj x u) := by
    ext u
    simp only [N,mem_filter]
    exact ⟨fun h => ⟨sub h.1,h⟩,fun h => h.2⟩
  unfold d
  rw [eq',eq,filter_image,card_image_of_injective _ inj]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pivot (v : Fin n → V) (vi : Function.Injective v)
    (vm : ∀ i, v i ∈ S) (size : #S = n) (sub : C ⊆ S)
    (ore : Ore G C S) (hn : 2 ≤ n) (a b : Fin n)
    (ha : a.val = 0) (hb : b.val+1 = n)
    (va : v a ∈ C) (vb : v b ∈ C) (no : ¬ G.Adj (v b) (v a))
    (step : ∀ j, G.Adj (v j) (v (next j)) ∨ (v j ∈ C ∧ v (next j) ∈ C)) :
    ∃ i : Fin n, i.val+1 < n ∧ G.Adj (v i) (v b) ∧ G.Adj (v a) (v (next i)) := by
  let A := univ.filter fun i => v i ∈ C ∧ G.Adj (v b) (v i)
  let B := univ.filter fun i => v (next i) ∈ C ∧ G.Adj (v a) (v (next i))
  have cntA : #A = d G C (v b) := count_core G _ v vi vm size sub
  have cntB : #B = d G C (v a) :=
    count_core G _ (v ∘ next) (vi.comp next_inj) (fun _ => vm _) size sub
  have endpt : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
  have bn : b ∉ A ∪ B := by simp [A,B,endpt]
  by_cases some : (A ∩ B).Nonempty
  · obtain ⟨i,hi⟩ := some
    obtain ⟨ai,bi⟩ := mem_inter.mp hi
    have ib : i ≠ b := fun h => bn (h ▸ mem_union_left B ai)
    exact ⟨i,by omega,(mem_filter.mp ai).2.2.symm,(mem_filter.mp bi).2.2⟩
  have eq := card_union_add_card_inter A B
  rw [not_nonempty_iff_eq_empty.mp some,card_empty,cntA,cntB] at eq
  have bsize := card_le_univ (insert b (A ∪ B))
  rw [card_insert_of_notMem bn,Fintype.card_fin] at bsize
  have ne : v b ≠ v a := fun h => (show b ≠ a by omega) (vi h)
  rcases ore _ vb _ va ne no with bound|⟨z,zs,zc,isol,bound⟩
  · omega
  have f : univ.image v = S := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ vi,card_univ,
      Fintype.card_fin,size])
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact vm _
  rw [← f] at zs
  obtain ⟨k,_,rfl⟩ := mem_image.mp zs
  have nk : v (next k) ∉ C := by
    intro h
    rcases step k with t|t
    · exact isol _ h t
    · exact zc t.1
  have bij := (Fintype.bijective_iff_injective_and_card (@next n)).mpr ⟨next_inj,rfl⟩
  obtain ⟨j,hj⟩ := bij.2 k
  have nj : v j ∉ C := by
    intro h
    have q := step j
    rw [hj] at q
    rcases q with t|t
    · exact isol _ h t.symm
    · exact zc t.2
  have kn : k ∉ insert b (A ∪ B) := by
    have kb : k ≠ b := by intro h; rw [h] at zc; contradiction
    simp [kb,A,B,zc,nk]
  have jn : j ∉ insert k (insert b (A ∪ B)) := by
    have jb : j ≠ b := by intro h; rw [h] at nj; contradiction
    have jk : j ≠ k := by intro h; subst k; exact next_ne_self hn j h.symm
    simp [jb,jk,A,B,nj,hj,zc]
  have csize := card_le_univ (insert j (insert k (insert b (A ∪ B))))
  rw [card_insert_of_notMem jn,card_insert_of_notMem kn,card_insert_of_notMem bn,
    Fintype.card_fin] at csize
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem close_loose (size : #S = n) (sub : C ⊆ S) (ore : Ore G C S) (hn : 3 ≤ n)
    (seed : Loose G C S n) : Occurs G S n := by
  have : NeZero n := ⟨by omega⟩
  suffices ∀ T ⊆ C ×ˢ C, ∀ f : Fin n → V, Function.Injective f →
      (∀ i, f i ∈ S) → (∀ i, allowed G T (f i) (f (next i))) → Occurs G S n by
    obtain ⟨f,inj,mem,adj⟩ := seed
    exact this _ (Subset.refl _) f inj mem fun i =>
      (adj i).imp_right fun e => Or.inl (mem_product.mpr e)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ct f fi fm adj
    by_cases trueCycle : ∀ i, G.Adj (f i) (f (next i))
    · exact ⟨f,fi,fm,trueCycle⟩
    obtain ⟨k,hk⟩ := not_forall.mp trueCycle
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨n-1,by omega⟩
    have ha : a.val = 0 := rfl
    have hb : b.val+1 = n := by simp [b]; omega
    let v := fun i : Fin n => f (next k + i)
    have vi : Function.Injective v := fun _ _ e => add_left_cancel (fi e)
    have vm : ∀ i, v i ∈ S := fun i => fm _
    have vx : v b = f k := by
      have q : next k + b = k := by
        rw [next_eq_add_one (by omega),add_assoc]
        have e : (1:Fin n)+b = 0 := by
          apply Fin.ext
          rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
          rw [show 1+b.val=n by omega,Nat.mod_self,Fin.val_zero]
        rw [e,add_zero]
      exact congrArg f q
    have vy : v a = f (next k) := by
      have e : a = 0 := Fin.ext ha
      simp [v,e]
    have vn : ¬ G.Adj (v b) (v a) := by rwa [vx,vy]
    have va : ∀ i, allowed G T (v i) (v (next i)) := by
      intro i
      have h := adj (next k + i)
      rw [next_eq_add_one (by omega) (next k + i),add_assoc,
        ← next_eq_add_one (by omega)] at h
      exact h
    have step (i : Fin n) : G.Adj (v i) (v (next i)) ∨
        (v i ∈ C ∧ v (next i) ∈ C) := by
      rcases va i with h|h|h
      · exact .inl h
      · exact .inr (mem_product.mp (ct h))
      · exact .inr (mem_product.mp (ct h)).symm
    have last : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
    have h := step b
    rw [last] at h
    obtain ⟨vb,vc⟩ := h.resolve_left vn
    obtain ⟨i,hi,ib,ai⟩ := pivot G v vi vm size sub ore (by omega) a b ha hb vc vb vn step
    let R := T.filter fun e => ¬ (e = (v b,v a) ∨ e = (v a,v b))
    have rs : R ⊆ T := filter_subset ..
    have proper : R ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨rs,?_⟩
      intro e
      have h := va b
      rw [last] at h
      rcases h.resolve_left vn with h|h
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inl rfl)
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inr rfl)
    have path (j : Fin n) (hj : j.val+1 < n) : allowed G R (v j) (v (next j)) := by
      have jb : v j ≠ v b := fun e => (show j ≠ b by omega) (vi e)
      have jn : v (next j) = v b → v j ≠ v a := by
        intro e e2
        have e1 := congrArg Fin.val (vi e)
        have e3 := congrArg Fin.val (vi e2)
        rw [next_val_of_lt hj] at e1; omega
      rcases va j with h|h|h
      · exact .inl h
      · refine .inr (.inl (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
      · refine .inr (.inr (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
    exact ih _ proper (rs.trans ct) (v ∘ flipAt i) (vi.comp (flipInj i))
      (fun _ => vm _) (flipCycle G R v a b i ha hb hi path ib ai)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pairs_succ (m : Nat) : pairs (m+1) = pairs m + m := by
  unfold pairs
  rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ,Nat.choose_one_right]
  change m + m.choose 2 = m.choose 2 + m; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem edge_remove {x : V} (hx : x ∈ C) :
    edges G C ≤ edges G (C.erase x) + d G C x := by
  have h := split_edges G (singleton_subset_iff.mpr hx)
  have e := bound_edges G {x}
  have z : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using e)
  rw [z,sum_singleton,sdiff_singleton_eq_erase] at h
  have hi : d G (C.erase x) x ≤ d G C x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem core_sum {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ C) (xy : x ≠ y) :
    l+2 ≤ d G C x + d G C y := by
  have h1 := edge_remove G hx
  have hy' : y ∈ C.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have h2 := edge_remove G hy'
  have hi : d G (C.erase x) y ≤ d G C y :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have b := bound_edges G ((C.erase x).erase y)
  rw [card_erase_of_mem hy',card_erase_of_mem hx,hC] at b
  have pe : pairs l = pairs (l-1-1) + (l-1-1) + (l-1) := by
    rw [← pairs_succ,show l-1-1+1=l-1 by omega,← pairs_succ,show l-1+1=l by omega]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem close_two {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    (seed : Loose G C (insert x (insert y C)) (l+2)) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have size : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,xn]),card_insert_of_notMem yn,hC]
  have ore : Ore G C (insert x (insert y C)) := by
    intro r hr s hs ne _
    rw [size]; exact Or.inl (core_sum G hl hC dense r hr s hs ne)
  obtain ⟨f,fi,fm,fa⟩ := close_loose G size
    (Subset.trans (subset_insert ..) (subset_insert ..)) ore (by omega) seed
  exact ⟨f,fi,fun i => (insert_subset xs (insert_subset ys sub)) (fm i),fa⟩

def joins (C : Finset V) (x y : V) := G.Adj x y ∨ (x ∈ C ∧ y ∈ C)

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem order_list (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (mem : ∀ x ∈ L, x ∈ S) (path : L.IsChain (joins G C))
    (first : L.head pos ∈ C) (last : L.getLast pos ∈ C) :
    Loose G C S L.length := by
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => mem _ (List.get_mem L i),?_⟩
  intro i
  change joins G C (L.get i) (L.get (next i))
  by_cases e : i.val+1 < L.length
  · have h : next i = ⟨i.val+1,e⟩ := Fin.ext (next_val_of_lt e)
    rw [h]
    exact path.getElem _ e
  · have ni := next_val_of_last (show i.val+1 = L.length by omega)
    have ein : L.get i = L.getLast pos := by
      rw [List.getLast_eq_getElem, List.get_eq_getElem]
      congr 1;omega
    have enz : L.get (next i) = L.head pos := by
      rw [List.head_eq_getElem,List.get_eq_getElem]
      congr 1
    rw [ein,enz]
    exact Or.inr ⟨last,first⟩

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem loose_of_prefix (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (path : L.IsChain (joins G C)) (first : L.head pos ∈ C) (last : L.getLast pos ∈ C)
    (support : C ∪ L.toFinset = S) (sz : #S = n) : Loose G C S n := by
  let T := (C \ L.toFinset).toList
  have tm : ∀ x ∈ T, x ∈ C := fun x hx => (mem_sdiff.mp (mem_toList.mp hx)).1
  have all : (L ++ T).toFinset = S := by
    rw [List.toFinset_append,show T.toFinset=C \ L.toFinset from toList_toFinset _,← support]
    ext x
    simp
    grind
  have no : (L ++ T).Nodup := List.nodup_append.mpr ⟨nd,nodup_toList _,by
    intro x hx y hy eq
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)⟩
  have non : L ++ T ≠ [] := by simp [pos]
  have len : (L ++ T).length = n := by rwa [← List.toFinset_card_of_nodup no,all]
  rw [← len]
  refine order_list G _ no non (fun x hx => all ▸ List.mem_toFinset.mpr hx) ?_ ?_ ?_
  · refine path.append ?_ ?_
    · exact List.isChain_iff_getElem.mpr fun i _ =>
        Or.inr ⟨tm _ (List.getElem_mem _),tm _ (List.getElem_mem _)⟩
    · intro x hx y hy
      have ex : x = L.getLast pos := by symm;simpa [List.getLast?_eq_getLast_of_ne_nil pos] using hx
      exact Or.inr ⟨ex.symm ▸ last,tm _ (List.mem_of_mem_head? hy)⟩
  · rw [List.head_append_of_ne_nil pos];exact first
  · by_cases he : T = []
    · simpa [he] using last
    · rw [List.getLast_append_of_ne_nil _ he]; exact tm _ (List.getLast_mem he)
end Erdos556.Levels
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C S : Finset V} {l : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem heavy_limit (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    (dx : 1 < d G C x) (dy : 1 < d G C y) : d G C x = 2 := by
  by_contra ne
  have hn : x ∉ C := (mem_sdiff.mp hx).2
  have yn : y ∉ C := (mem_sdiff.mp hy).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (s:=N G C y) dy a
  obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
    (show (#{b,a} : Nat) < #(N G C x) from (card_pair ba).trans_lt (by change 2 < d G C x;omega))
  obtain ⟨d',hd,dc⟩ := exists_mem_ne (s:=N G C x) dx c
  obtain ⟨ca,ya⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨cc,xc⟩ := mem_filter.mp hc
  obtain ⟨cd,xd⟩ := mem_filter.mp hd
  simp at cn
  apply avoid
  apply close_two G hl hC dense sub hx hy xy
  have sz : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,hn]),card_insert_of_notMem yn,hC]
  by_cases eq : d' = a
  · subst d'
    refine loose_of_prefix G [c,x,a,y,b] (by simp;grind) (by simp) ?_ cc cb ?_ sz
    · simp [joins,xc.symm,xd,ya.symm,yb]
    · ext u; simp; grind
  by_cases eq' : d' = b
  · subst d'
    refine loose_of_prefix G [c,x,b,y,a] (by simp;grind) (by simp) ?_ cc ca ?_ sz
    · simp [joins,xc.symm,xd,yb.symm,ya]
    · ext u; simp; grind
  refine loose_of_prefix G [c,x,d',a,y,b] (by simp;grind) (by simp) ?_ cc cb ?_ sz
  · simp [joins,xc.symm,xd,cd,ca,ya.symm,yb]
  · ext u; simp; grind

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem heavy_zero (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C)
    (dx : 1 < d G C x) (adj : G.Adj x y) : d G C y = 0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne : 0 < #(N G C y))
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  have hn : x ∉ C := (mem_sdiff.mp hx).2
  have yn : y ∉ C := (mem_sdiff.mp hy).2
  have xy := adj.ne
  apply avoid
  apply close_two G hl hC dense sub hx hy xy
  have sz : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,hn]),card_insert_of_notMem yn,hC]
  refine loose_of_prefix G [a,x,y,b] (by simp;grind) (by simp) ?_ ca cb ?_ sz
  · simp [joins,xa.symm,adj,yb]
  · ext u; simp; grind

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem heavy_sep (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y z : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (dx : 1 < d G C x) (dy : 1 < d G C y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨w,hw,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show (#{a,b} : Nat) < #C from (card_pair ab).trans_lt (by omega))
  simp at wn
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zn⟩ := mem_sdiff.mp hz
  have nx := xz.ne
  have ny := yz.ne
  let D := C.erase w
  let T := insert x (insert y (insert z D))
  have ds : D ⊆ C := erase_subset ..
  have as : a ∈ D := mem_erase.mpr ⟨Ne.symm wn.1,ca⟩
  have bs : b ∈ D := mem_erase.mpr ⟨Ne.symm wn.2,cb⟩
  have xD : x ∉ D := fun h => xn (ds h)
  have yD : y ∉ D := fun h => yn (ds h)
  have zD : z ∉ D := fun h => zn (ds h)
  have ts : T ⊆ S := insert_subset xs (insert_subset ys (insert_subset zs (ds.trans sub)))
  have sz : #T = l+2 := by
    unfold T
    rw [card_insert_of_notMem (by simp [xy,nx,xD]),card_insert_of_notMem (by simp [ny,yD]),
      card_insert_of_notMem zD,show #D = #C-1 from card_erase_of_mem hw,hC]
    omega
  let J : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u = z → v ∉ C) ∧ (v = z → u ∉ C)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  let : DecidableRel J.Adj := fun u v => inferInstanceAs
    (Decidable (G.Adj u v ∧ (u = z → v ∉ C) ∧ (v = z → u ∉ C)))
  have lower (u : V) (hu : u ∈ D) : d G C u ≤ d J D u + 1 := by
    have ss : N G C u ⊆ insert w (N J D u) := by
      intro v hv
      obtain ⟨cv,uv⟩ := mem_filter.mp hv
      by_cases eq : v = w
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,cv⟩,uv,
        fun h => False.elim (zD (h ▸ hu)),fun h => False.elim (zn (h ▸ cv))⟩))
    exact (card_le_card ss).trans (card_insert_le ..)
  have ore : Ore J D T := by
    intro u hu v hv ne _
    refine Or.inr ⟨z,by simp [T],zD,fun s hs e => e.2.1 rfl (ds hs),?_⟩
    have core := core_sum G hl hC dense u (ds hu) v (ds hv) ne
    have t1 := lower u hu
    have t2 := lower v hv
    omega
  have seed : Loose J D T (l+2) := by
    have t1 : J.Adj a x := ⟨xa.symm,fun _ => xn,fun h => False.elim (nx h)⟩
    have t2 : J.Adj x z := ⟨xz,fun h => False.elim (nx h),fun _ => xn⟩
    have t3 : J.Adj z y := ⟨yz.symm,fun _ => yn,fun h => False.elim (ny h)⟩
    have t4 : J.Adj y b := ⟨yb,fun h => False.elim (ny h),fun _ => yn⟩
    refine loose_of_prefix J [a,x,z,y,b] (by simp;grind) (by simp) ?_ as bs ?_ sz
    · simp [joins,t1,t2,t3,t4]
    · ext u; simp [T];grind
  have dt : D ⊆ T := by intro u hu; simp [T,hu]
  obtain ⟨v,vi,vm,va⟩ := close_loose J sz dt ore (by omega) seed
  exact avoid ⟨v,vi,fun i => ts (vm i),fun i => (va i).1⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near_shape : NearShape := by
  intro W inst H instH T D k hk sub hd avoid dense
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    obtain ⟨hy,dy⟩ := mem_filter.mp hy
    exact heavy_limit H hk hd dense sub avoid hx hy xy dx dy
  · intro x hx y hy adj
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    exact heavy_zero H hk hd dense sub avoid hx hy dx adj
  · intro x hx y hy xy z hz xz yz
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    obtain ⟨hy,dy⟩ := mem_filter.mp hy
    exact heavy_sep H hk hd dense sub avoid hx hy hz xy dx dy xz yz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_ten : RamseyCycle 10 37 := ten_of_near near_shape
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_twelve : RamseyCycle 12 45 := twelve_of_near near_shape

end Erdos556.Levels
end

-- EvenRamsey
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels EvenLarge

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma numeric {n l T p m : ℕ} (hn : 50 ≤ n) (hl : 8 ≤ l) (he : l % 2 = 0)
    (hu : l+2 ≤ n) (hT : T+4 = 4*n) (hm : m+l ≤ T+1) (hp : p ≤ m)
    (hsave : 6*p+T+6 ≤ 6*(T+1+l))
    (h : (T+6)*T*l ≤ (T+6)*6*(pairs l + l + p) + 36*(l*m)) : False := by
  have pair : 2 * pairs l + l ≤ l*l := by
    have x : 2*pairs l ≤ l*(l-1) := by unfold pairs; omega
    have y : l*(l-1)+l = l*l := by
      rw [← Nat.mul_succ,show (l-1).succ = l by omega]
    omega
  have a := Rat.natCast_le_natCast.mpr h
  have b := Rat.natCast_le_natCast.mpr pair
  have c := Rat.natCast_le_natCast.mpr hm
  have d := Rat.natCast_le_natCast.mpr hp
  have e := Rat.natCast_le_natCast.mpr hsave
  have g := congrArg (fun s : ℕ => (s : Rat)) hT
  have f := Rat.natCast_le_natCast.mpr hu
  have j := Rat.natCast_le_natCast.mpr hn
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at a b c d e f g j
  have eq : (T : Rat) = 4*n-4 := by grind
  have pos : 0 ≤ (T : Rat) + 6 := by have := Rat.natCast_nonneg (a:=T); grind
  have ml : 0 ≤ (l : Rat) := Rat.natCast_nonneg
  have cl := Rat.mul_le_mul_of_nonneg_left c ml
  have bl := Rat.mul_le_mul_of_nonneg_left b pos
  by_cases h8 : l = 8
  · subst l
    have sav := Rat.mul_le_mul_of_nonneg_left e pos
    rw [eq] at sav
    have strict := eight n j
    unfold P at strict
    rw [eq] at a bl cl
    grind
  · have lo : 10 ≤ (l : Rat) := Rat.natCast_le_natCast.mpr (show 10 ≤ l by omega)
    have strict := lower n l j lo (by grind)
    have pm : (p : Rat) + l ≤ T + 1 := by grind
    have cp := Rat.mul_le_mul_of_nonneg_left pm pos
    rw [eq] at cp
    unfold P at strict
    rw [eq] at a bl cl
    grind

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {n T : ℕ}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma seed (ht : tight G S T) (hT : 196 ≤ T) (hs : #S ≤ T+1) :
    Occurs G S 8 := by
  let H := G.induce (S : Set V)
  have ne : (univ : Finset ↥S).Nonempty := by
    obtain ⟨x,hx⟩ := ht.1
    exact ⟨⟨x,hx⟩, mem_univ _⟩
  obtain ⟨v,hv,md⟩ := exists_min_image univ (d H univ) ne
  have dv : d H univ v = d G S v.val := by
    rw [← degree_in G S v]
    change d H univ v = H.degree v
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have vv := tight_min G ht (by omega) v.val v.property
  have sz : #(univ : Finset ↥S) ≤ 6 * d H univ v := by
    rw [card_univ,Fintype.card_coe,dv]; omega
  exact (occurs_iff_induce G (by decide : 2 ≤ 8)).mpr
    (Eight.seed (G:=H) hv (by omega) md sz)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem large_dense (ht : tight G S T) (hn : 50 ≤ n) (he : n % 2 = 0)
    (eq : T+4 = 4*n) (hs : #S ≤ T+1) : Occurs G S n := by
  by_contra no
  have st := seed ht (by omega) hs
  obtain ⟨l,hl,hu,hle,cyc,avoid⟩ :=
    two_step_gap (Occurs G S) (by omega : 8 < n) (by omega) st no
  obtain ⟨f,fi,fm,fe⟩ := cyc
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have h := charge_delete G ht (by omega) (by omega) hC sub cycle avoid (by omega)
  have s := positive_saving G ht (by omega) hs (by omega) (by omega) hC sub cycle avoid
  have card := card_sdiff_add_card_eq_card sub
  exact numeric hn hl (by omega) hu eq (by omega) (card_le_card (filter_subset ..)) s h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_even_large (n : ℕ) (hn : 50 ≤ n) (he : n % 2 = 0) :
    RamseyCycle n (4*n-3) := by
  intro c
  let m := 4*n-3
  let T := m - 1
  have em : m = T+1 := by unfold T m; omega
  have eq : T+4 = 4*n := by omega
  have pos : 0 < m.choose 2 := Nat.choose_pos (by omega)
  obtain ⟨k,hk⟩ := exists_colour_above (m:=m) c (B:=(m.choose 2 - 1)/3) (by omega)
  let H := c.colourGraph k
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have edge : edges H univ = H.edgeFinset.card := by
    have hs := hand H univ
    have dU (x : Vertex m) : d H univ x = H.degree x := by
      simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
    simp only [dU,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
    omega
  have den : T * #(univ : Finset (Vertex m)) ≤ 6 * edges H univ := by
    rw [card,edge,Nat.mul_comm T]
    change (m.choose 2 - 1) / 3 < H.edgeFinset.card at hk
    rw [Nat.choose_two_right] at hk
    have even : m * T % 2 = 0 := by
      have h : T = 2 * (2*n-2) := by omega
      rw [h,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,Nat.mul_mod_right]
    change (m * T / 2 - 1) / 3 < H.edgeFinset.card at hk
    omega
  obtain ⟨S,sub,ht⟩ := minimal H (card_pos.mp (by omega)) den
  have sz := card_le_card sub
  obtain ⟨f,fi,_,fe⟩ := large_dense ht hn he eq (by omega)
  exact ⟨f,k,fun _ _ e => fi e,fun i => (fe i).2⟩

end Erdos556.EvenCore
end

-- OddGeneral
section
namespace Erdos556.OddGeneral
open Finset SimpleGraph Six Levels EvenCore
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {l k : ℕ}

def strict (k : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊂ S, edges G R + k * #S < edges G S + k * #R

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem optimize (S : Finset V) (k : ℕ) :
    ∃ T ⊆ S, strict G k T ∧ edges G S + k * #T ≤ edges G T + k * #S := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨U,hu,hm⟩ := exists_max_image S.powerset f ⟨S,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨T,ht,htm⟩ := exists_min_image (S.powerset.filter fun B => f B = f U)
    card ⟨U,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨ts,e⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ts
  refine ⟨T,sub,?_,?_⟩
  · intro R r
    have rs := mem_powerset.mpr (r.1.trans sub)
    have lt : f R < f T := by
      rw [e]
      exact lt_of_le_of_ne (hm R rs) (fun eq =>
        (card_lt_card r).not_ge (htm R (mem_filter.mpr ⟨rs,eq⟩)))
    unfold f at lt
    omega
  · have h := hm S (mem_powerset.mpr Subset.rfl)
    unfold f at h e
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem strict_degree (h : strict G k S) (x : V) (hx : x ∈ S) : k < d G S x := by
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one,sum_singleton] at e
  have p := h _ (erase_ssubset hx)
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at p
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem chargeAll (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem peel_cycle (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hk : l ≤ 2*k+1) (small : #S ≤ 8*k+1) :
    ∃ R ⊆ S, #R + l ≤ #S ∧
      edges G S + k * (#R + l) ≤ edges G R + k * #S + edges G C + 9*l + #(S \ C) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let T := 6*k
  let X := U.filter (fun x => EvenCore.remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a T at *; omega
  have cost := Nat.mul_le_mul_left ((T+6)*6*l) single
  have rh (x : V) (h : 2 ≤ a x) : b x = r x := by
    unfold r b d
    congr 1
    ext y
    simp only [N,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have ha (x : V) : a x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
  have sum := sum_le_sum (s:=U) fun x _ => vertex T l (a x) (b x) (r x) (ha x) (rh x)
  simp only [← mul_sum, sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul] at sum
  change (T+6)*6*((∑ x ∈ U, a x) + (∑ x ∈ X, b x)) ≤
      (T+6)*(#X*T) + (T+6)*(#P*6) + (T+6)*6*(#E*l) + 36*(∑ x ∈ U, a x*(r x+1)) at sum
  have ch : (∑ x ∈ U, a x * (r x + 1)) ≤ l * #U := chargeAll G hl hC sub cycle avoid
  have su : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have lim := Nat.mul_le_mul_left l (show #U ≤ 8*(k+1) by omega)
  have paid : (∑ x ∈ U, a x) + (∑ x ∈ X, b x) ≤ k * #X + #P + 9*l := by
    apply Nat.le_of_mul_le_mul_left (c:=(T+6)*6) _ (by omega)
    unfold T at *
    grind
  have xs : X ⊆ U := filter_subset ..
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe : edges G U ≤ edges G (U \ X) + ∑ x ∈ X, b x := peel G xs
  have pp : #P ≤ #U := card_le_card (filter_subset ..)
  have card : #(U \ X) + #X = #U := card_sdiff_add_card_eq_card xs
  refine ⟨U \ X,sdiff_subset.trans sdiff_subset,by omega,?_⟩
  have sp : k * #S = k * (#(U \ X) + l) + k * #X := by
    rw [← Nat.mul_add, show #(U \ X) + l + #X = #S by omega]
  change _ ≤ _ + #U
  omega

def blockStrict (k t : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊆ S, #R + t < #S →
    edges G R + k * #S < edges G S + k * #R + k*t

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem strict_block (h : strict G k S) : blockStrict G k 0 S := by
  intro R sub small
  simpa using h R (Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro eq; subst R; omega⟩)

def contacts (C U : Finset V) := ∑ x ∈ U, d G C x

def shortfall (k : ℕ) (U : Finset V) := ∑ x ∈ U, (k - d G U x)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem demands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t := by
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + contacts G C U := by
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
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := peel G xs
  have p := h R rs (by omega)
  have e := h ∅ (empty_subset _) (by simp; omega)
  rw [card_empty,Nat.mul_zero] at e
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  change k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pointwise (a d r k z : ℕ)
    (heavy : 2 ≤ a → d = r) (light : a = 1 → d ≤ r+z) :
    (k+1)*a ≤ a*(r+1) + (k+1)*(k-d) +
      (if a = 1 then min k z else 0) + k*(a-(k+1)) := by
  by_cases low : d ≤ k
  · by_cases sm : a ≤ k+1
    · have pay := Nat.mul_le_mul_right (k-d) sm
      have eq := congrArg (fun t => t*a) (Nat.sub_add_cancel low)
      rw [Nat.sub_eq_zero_of_le sm, Nat.mul_zero, Nat.add_zero]
      by_cases big : 2 ≤ a
      · rw [← heavy big]; grind
      · have tiny : a = 0 ∨ a = 1 := by omega
        rcases tiny with rfl|rfl
        · simp
        simp
        have := light rfl
        omega
    have eq := congrArg (fun t => (k+1)*t) (Nat.sub_add_cancel low)
    have eq' := congrArg (fun t => k*t) (Nat.sub_add_cancel (show k+1 ≤ a by omega))
    have le := Nat.mul_le_mul_left d (show k+1 ≤ a by omega)
    rw [Nat.mul_add] at eq eq'
    rw [← heavy (by omega), Nat.add_mul, Nat.one_mul, Nat.mul_add a d, Nat.mul_one,
      Nat.mul_comm a d]
    rw [Nat.mul_comm d] at le
    rw [Nat.mul_comm (k+1) k] at eq
    omega
  by_cases big : 2 ≤ a
  · have le := Nat.mul_le_mul_right a (show k+1 ≤ d+1 by omega)
    rw [← heavy big]
    grind
  have tiny : a = 0 ∨ a = 1 := by omega
  rcases tiny with rfl|rfl
  · simp
  simp
  have := light rfl
  omega

def counts (C U : Finset V) (i : ℕ) := #(U.filter fun x => d G C x = i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem retainedSupport (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (k : ℕ) :
    let U := S \ C
    (k+1) * contacts G C U ≤ l * #U + (k+1) * shortfall G k U +
      counts G C U 1 * min k (counts G C U 0) + k * ∑ x ∈ U, (d G C x - (k+1)) := by
  let U := S \ C
  let H := retained G (d G C)
  let Z := U.filter fun x => d G C x = 0
  have localBound (x : V) := pointwise (d G C x) (d G U x) (d H U x) k #Z
    (by
      intro h
      change #(U.filter (G.Adj x)) = #(U.filter (H.Adj x))
      congr 1
      ext y
      rw [mem_filter,mem_filter]
      change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
      exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩)
    (by
      intro h
      apply le_trans _ (card_union_le (N H U x) Z)
      apply card_le_card
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases zero : d G C y = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨m,zero⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨m,e,by omega⟩))
  have p := sum_le_sum (s:=U) fun x _ => localBound x
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p
  have ch : (∑ x ∈ U, d G C x * (d H U x + 1)) ≤ l * #U :=
    chargeAll G hl hC sub cycle avoid
  dsimp only [contacts,shortfall,counts]
  unfold Z U at *
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exceptionCost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (hk : l ≤ 2*k+1)
    {b : ℕ} (cap : ∀ x ∈ S \ C, d G C x ≤ b) :
    (∑ x ∈ S \ C, (d G C x - (k+1))) ≤ b - (k+1) := by
  by_cases high : ∃ x ∈ S \ C, k+1 < d G C x
  · obtain ⟨x,hx,h⟩ := high
    rw [sum_eq_single_of_mem x hx]
    · exact Nat.sub_le_sub_right (cap x hx) _
    · intro y hy yx
      have := pair_cap G hl hC sub cycle avoid y hy x hx yx
      omega
  push Not at high
  rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high x hx))]
  omega

def peelCost : ℕ → ℕ
  | 0 => 0
  | i+1 => peelCost i + (i+2)/2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem adaptive (C : Finset V) :
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      edges G C + peelCost #D ≤ pairs #D + peelCost #C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases all : ∀ x ∈ C, #C+2 ≤ 2 * d G C x
    · exact ⟨C, Subset.rfl, all, Nat.add_le_add_right (bound_edges G C) _⟩
    push Not at all
    obtain ⟨x,hx,low⟩ := all
    obtain ⟨D,s,p,b⟩ := ih (C.erase x) (erase_ssubset hx)
    refine ⟨D,s.trans (erase_subset ..),p,?_⟩
    have e := split_edges G (singleton_subset_iff.mpr hx)
    have one : edges G {x} = 0 := by
      have := bound_edges G {x}
      simpa [pairs] using this
    have de : d G (C.erase x) x ≤ d G C x :=
      card_le_card (filter_subset_filter _ (erase_subset ..))
    rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
    have card := card_erase_add_one hx
    rw [← card,peelCost]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem panDemands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #C + 1 + peelCost #D + shortfall G k U ≤
        pairs #D + peelCost #C + contacts G C U + k*t ∧
      k * #S + 1 + peelCost #D ≤
        pairs #D + peelCost #C + contacts G C U + edges G U + k*t := by
  obtain ⟨D,s,de,cost⟩ := adaptive G C
  obtain ⟨j,a⟩ := demands G h sub hc
  exact ⟨D,s,de,by omega,by omega⟩

section Pair
variable [NeZero l] {f : Fin l → V} {x y z u : V}

def hit (f : Fin l → V) (x y : V) (s : ℕ) :=
  univ.filter fun i : Fin l => G.Adj x (f (i + Fin.ofNat l s)) ∧
    G.Adj y (f (i + Fin.ofNat l (s+1)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem hit_le (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y) (s : ℕ) :
    #(hit G f x y s) ≤ 1 := by
  let v := fun t : ℕ => f (Fin.ofNat l t)
  have e (i : Fin l) : v i.val = f i := by simp [v]
  have no (i j : Fin l) (ij : i < j)
      (a : G.Adj x (f i)) (b : G.Adj x (f j))
      (c : G.Adj y (f (i+1))) (d : G.Adj y (f (j+1))) : False := by
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (by rw [e]; exact a) (by rw [e]; exact b) ?_ ?_)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r % l = s % l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      unfold v
      rw [ofSucc hl,← next_eq_add_one hl]
      exact fe _
    · unfold v; rw [ofSucc hl]; simpa using c
    · unfold v; rw [ofSucc hl]; simpa using d
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := (mem_filter.mp hi).2
  obtain ⟨c,d⟩ := (mem_filter.mp hj).2
  rw [ofSucc hl, ← add_assoc] at b d
  rcases lt_trichotomy (i + Fin.ofNat l s) (j + Fin.ofNat l s) with h|h|h
  · exact False.elim (no _ _ h a c b d)
  · exact add_right_cancel h
  · exact False.elim (no _ _ h c a d b)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem three_cost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) (x : V) :
    d G C y + d G C x + d G C z ≤ l + #(hit G f y x 0) + #(hit G f x z 1) := by
  let w := fun i : ℕ => if i = 0 then y else if i = 1 then u else z
  have dis (i : Fin l) (p : G.Adj y (f (i + Fin.ofNat l 0)))
      (q : G.Adj z (f (i + Fin.ofNat l 2))) : False := by
    have ay := a.ne
    have bz := b.ne
    apply avoid
    refine detour G hl sub fi fm fe (q:=2) (x:=w) (by decide) hl ?_ ?_ ?_
      (a:=i) (by simpa [w] using p) q
    · intro j hj; unfold w; split_ifs <;> assumption
    · intro j t hj ht eq
      unfold w at eq
      split_ifs at eq <;> grind
    · intro j hj
      rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
      · exact a
      · exact b.symm
  rw [row G hC fi fm y 0, row G hC fi fm x 1, row G hC fi fm z 2]
  unfold hit
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  have card : l = ∑ _ : Fin l, 1 := by simp
  conv_rhs => lhs; lhs; rw [card]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have n := dis i
  dsimp
  split_ifs <;> first | omega | (exfalso; apply n <;> assumption) | grind

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem insert_two (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    {i j : Fin l} (ij : i < j)
    (a : G.Adj x (f i)) (b : G.Adj x (f (i+1)))
    (c : G.Adj y (f j)) (d : G.Adj y (f (j+1))) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have lt := i.isLt
  have lt' := j.isLt
  change i.val < j.val at ij
  let k := fun t : ℕ => if t ≤ i.val then t else if t ≤ j.val+1 then t-1 else t-2
  let v := fun r : ℕ => f (Fin.ofNat l r)
  let w := fun t => if t = i.val+1 then x else if t = j.val+2 then y else v (k t)
  have ev (t : ℕ) (t1 : t ≠ i.val+1) (t2 : t ≠ j.val+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have wx : w (i.val+1) = x := by simp [w]
  have wy : w (j.val+2) = y := by simp [w,show j.val+2 ≠ i.val+1 by omega]
  have mem (t : ℕ) : v (k t) ∈ C := fm _
  have vi : v i.val = f i := by simp [v]
  have vj : v j.val = f j := by simp [v]
  have ni : v (i.val+1) = f (i+1) := by unfold v; rw [ofSucc hl]; simp
  have nj : v (j.val+1) = f (j+1) := by unfold v; rw [ofSucc hl]; simp
  have step (t : ℕ) : G.Adj (v t) (v (t+1)) := by
    unfold v
    rw [ofSucc hl,← next_eq_add_one hl]
    exact fe _
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t _
    unfold w
    split_ifs
    · exact xs
    · exact ys
    · exact sub (mem _)
  · intro r s hr hs h
    have ex (t : ℕ) (e : w t = x) : t = i.val+1 := by
      by_contra n
      by_cases t2 : t = j.val+2
      · rw [t2,wy] at e; exact xy e.symm
      rw [ev t n t2] at e; exact xn (e ▸ mem t)
    have ey (t : ℕ) (e : w t = y) : t = j.val+2 := by
      by_contra n
      by_cases t1 : t = i.val+1
      · rw [t1,wx] at e; exact xy e
      rw [ev t t1 n] at e; exact yn (e ▸ mem t)
    by_cases a1 : r = i.val+1
    · rw [a1,wx] at h; exact a1.trans (ex s h.symm).symm
    by_cases a2 : r = j.val+2
    · rw [a2,wy] at h; exact a2.trans (ey s h.symm).symm
    have b1 : s ≠ i.val+1 := by intro e; rw [e,wx] at h; exact a1 (ex r h)
    have b2 : s ≠ j.val+2 := by intro e; rw [e,wy] at h; exact a2 (ey r h)
    rw [ev _ a1 a2,ev _ b1 b2] at h
    have eq := congrArg Fin.val (fi h)
    change k r % l = k s % l at eq
    have small (t : ℕ) (ht : t < l+2) : k t < l := by unfold k; split_ifs <;> omega
    rw [Nat.mod_eq_of_lt (small _ hr),Nat.mod_eq_of_lt (small _ hs)] at eq
    unfold k at eq; split_ifs at eq <;> omega
  · intro t ht
    by_cases t0 : t = i.val
    · rw [t0,wx,ev _ (by omega) (by omega),show k i.val = i.val by simp [k],vi]
      exact a.symm
    by_cases t1 : t = i.val+1
    · rw [t1,wx,ev _ (by omega) (by omega),
        show k (i.val+1+1) = i.val+1 by unfold k; split_ifs <;> omega,ni]
      exact b
    by_cases t2 : t = j.val+1
    · rw [t2,wy,ev _ (by omega) (by omega),
        show k (j.val+1) = j.val by unfold k; split_ifs <;> omega,vj]
      exact c.symm
    by_cases t3 : t = j.val+2
    · rw [t3,wy,ev _ (by omega) (by omega),
        show k (j.val+2+1) = j.val+1 by unfold k; split_ifs <;> omega,nj]
      exact d
    have q : k (t+1) = k t + 1 := by unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega),q]
    exact step _
  · have fst : w 0 = v 0 := by simp [w,k]
    rw [fst]
    have per : v l = v 0 := by simp [v]
    by_cases last : j.val+1 = l
    · rw [show l+2-1 = j.val+2 by omega,wy,← per,← last,nj]
      exact d
    · rw [ev _ (by omega) (by omega),
        show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega, ← per]
      simpa only [show l-1+1 = l by omega] using step (l-1)

end Pair

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem tripleCap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x y z u : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) :
    d G C y + d G C x + d G C z ≤ l+2 := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b x
  have c := hit_le G hl sub fi fm fe avoid hy hx xy.symm 0
  have e := hit_le G hl sub fi fm fe avoid hx hz xz 1
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem privateAbove (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {y z u : V} (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u)
    (high : (l+2)/3 < d G C y) (high' : (l+2)/3 < d G C z) : False := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b y
  have cost' := three_cost G hl hC sub fi fm fe avoid hz hy yz.symm hu b a z
  have c := hit_le G hl sub fi fm fe avoid hy hz yz 1
  have e := hit_le G hl sub fi fm fe avoid hz hy yz.symm 1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(hit G f y y 0) by omega)
  have other : ∃ j ∈ hit G f z z 0, j ≠ i := by
    by_contra! h
    have le : #(hit G f z z 0) ≤ 1 :=
      card_le_one.mpr fun s hs t ht => (h s hs).trans (h t ht).symm
    omega
  obtain ⟨j,hj,ji⟩ := other
  have m : G.Adj y (f i) ∧ G.Adj y (f (i+1)) := by
    have t := (mem_filter.mp hi).2
    rw [ofSucc hl] at t
    simpa using t
  have n : G.Adj z (f j) ∧ G.Adj z (f (j+1)) := by
    have t := (mem_filter.mp hj).2
    rw [ofSucc hl] at t
    simpa using t
  apply avoid
  rcases lt_or_gt_of_ne ji with p|p
  · exact insert_two G hl sub fi fm fe hz hy yz.symm p n.1 n.2 m.1 m.2
  · exact insert_two G hl sub fi fm fe hy hz yz p m.1 m.2 n.1 n.2

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem privateSum {U Q : Finset V}
    (priv : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ u ∈ U, G.Adj x u → G.Adj y u → False) :
    (∑ x ∈ Q, d G U x) ≤ #U := by
  have eq : (∑ x ∈ Q, d G U x) = ∑ x ∈ U, d G Q x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G Q U (fun _ => 1)
  rw [eq]
  calc
    _ ≤ ∑ _ ∈ U, 1 := by
      apply sum_le_sum
      intro u hu
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hi,a⟩ := mem_filter.mp hx
      obtain ⟨hj,b⟩ := mem_filter.mp hy
      exact by_contra fun ne => priv x hi y hj ne u hu a.symm b.symm
    _ = _ := by simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem highDegreeSum (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x) :
    (∑ x ∈ Q, d G (S \ C) x) ≤ #(S \ C) := by
  apply privateSum G
  intro x hx y hy ne u hu a b
  exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne hu a b (high x hx) (high y hy)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem positiveAdjacent (hl : 2 ≤ l) (odd : l % 2 = 1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : G.Adj x y)
    (px : 0 < d G C x) (py : 0 < d G C y) :
    d G C x + d G C y < l := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  by_contra! ge
  have basic {s t : V} (hs : s ∈ S \ C) (ht : t ∈ S \ C) (a : G.Adj s t)
      (le : l ≤ d G C s + d G C t) (i : Fin l) :
      G.Adj s (f i) ↔ ¬ G.Adj t (f (i+1)) := by
    let w := fun r : ℕ => if r = 0 then s else t
    have dis (j : Fin l) (b : G.Adj s (f j)) (c : G.Adj t (f (j+1))) : False := by
      apply avoid
      refine detour G hl sub fi fm fe (q:=1) (x:=w) (by decide) (by omega)
        ?_ ?_ ?_ (a:=j) b c
      · intro r hr; unfold w; split <;> assumption
      · intro r p hr hp eq; have := a.ne; unfold w at eq; split_ifs at eq <;> grind
      · intro r hr; rw [show r = 0 by omega]; exact a
    refine ⟨dis i,fun n => ?_⟩
    by_contra no
    let v := fun j : Fin l => (if G.Adj s (f j) then 1 else 0 : ℕ) +
      (if G.Adj t (f (j+1)) then 1 else 0)
    have e : (∑ j, v j) < ∑ _ : Fin l, 1 := by
      refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
      · intro j _
        have := dis j
        unfold v; split_ifs <;> first | omega | contradiction | grind
      · simp [v,no,n]
    unfold v at e
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at e
    rw [row G hC fi fm s 0,row G hC fi fm t 1] at le
    rw [ofSucc hl] at le
    simp only [Fin.ofNat_zero,add_zero,zero_add] at le
    exact le.not_gt e
  have step (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1+1)) := by
    rw [basic hx hy xy ge i,basic hy hx xy.symm (by omega) (i+1), not_not]
  have walk (i : Fin l) (n : ℕ) :
      G.Adj x (f i) ↔ G.Adj x (f (i + Fin.ofNat l (2*n))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,ofSucc hl,ofSucc hl,← add_assoc,← add_assoc]
      exact ih.trans (step _)
  have unit (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1)) := by
    have h := walk i (l/2+1)
    rw [show 2*(l/2+1) = l+1 by omega,ofSucc hl] at h
    simpa using h
  have same (i : Fin l) : G.Adj x (f 0) ↔ G.Adj x (f i) := by
    have gen (n : ℕ) : G.Adj x (f 0) ↔ G.Adj x (f (Fin.ofNat l n)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ofSucc hl]; exact ih.trans (unit _)
    simpa using gen i.val
  rw [row G hC fi fm x 0] at px
  rw [row G hC fi fm y 1] at py
  by_cases hx0 : G.Adj x (f 0)
  · have none (i : Fin l) : ¬ G.Adj y (f (i+1)) := (basic hx hy xy ge i).mp ((same i).mp hx0)
    rw [ofSucc hl] at py
    simp [none] at py
  · have none (i : Fin l) : ¬ G.Adj x (f i) := fun a => hx0 ((same i).mpr a)
    simp [none] at px

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem halfCount (hl : 2 ≤ l) (odd : l % 2 = 1) (hk : l+1 ≤ 2*k)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2)) {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x)
    (ord : ∀ x ∈ Q, d G C x ≤ k) (deg : ∀ x ∈ Q, k < d G S x) :
    2 * #Q ≤ #(S \ C) := by
  let U := S \ C
  let R := U \ Q
  let w := d G R
  have one (u : V) (hu : u ∈ U) : d G Q u ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hi,a⟩ := mem_filter.mp hx
    obtain ⟨hj,b⟩ := mem_filter.mp hy
    exact by_contra fun ne => privateAbove G hl hC sub cycle avoid (qs hi) (qs hj) ne hu
      a.symm b.symm (high _ hi) (high _ hj)
  have lower (x : V) (hx : x ∈ Q) : k < d G C x + d G Q x + w x := by
    have h := deg x hx
    rw [split_d G sub x,split_d G qs x,← Nat.add_assoc] at h
    exact h
  have upper : (∑ x ∈ Q, w x) ≤ #R := by
    refine privateSum G ?_
    intro x hx y hy ne u hu a b
    exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne
      (mem_sdiff.mp hu).1 a b (high _ hx) (high _ hy)
  have localPay (x : V) (hx : x ∈ Q) :
      2 + d G Q x * w x ≤ 2 * w x + ∑ y ∈ N G Q x, w y := by
    have dx := one x (qs hx)
    have op := ord x hx
    have dn := lower x hx
    by_cases e : d G Q x = 0
    · rw [e,zero_mul]; omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(N G Q x) from Nat.pos_of_ne_zero e)
    obtain ⟨qy,a⟩ := mem_filter.mp hy
    have dy := one y (qs qy)
    have yn := lower y qy
    have sum := positiveAdjacent G hl odd hC sub cycle avoid (qs hx) (qs qy) a
      (by have := high x hx; omega) (by have := high y qy; omega)
    have paid := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hy
    rw [show d G Q x = 1 by omega,one_mul]
    omega
  have total := sum_le_sum localPay
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_cross_weighted G Q Q w,
    sum_const,smul_eq_mul] at total
  have size : #R + #Q = #U := card_sdiff_add_card_eq_card qs
  change 2 * #Q ≤ #U
  omega

end Erdos556.OddGeneral
end

-- OddSmallCaps
section
namespace Erdos556.OddSmall
open Finset Repair
variable {m k : ℕ} {c : Coloring m} {g : Color} {A B X T : Finset (Vertex m)}

def Blank (c : Coloring m) (g : Color) (A : Finset (Vertex m)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c.color a b ≠ g

def hits (c : Coloring m) (g : Color) (A : Finset (Vertex m)) (x : Vertex m) :=
  A.filter fun a => c.color x a = g

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Blank.asList (free : Blank c g A) : Free c g A.toList :=
  fun a ha b hb => free a (mem_toList.mp ha) b (mem_toList.mp hb)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Blank.bound (free : Blank c g A) (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) : #A ≤ 4*k := by
  simpa using (sideBound (by omega : 2 ≤ k) avoid (sideLawExact hk avoid)
    A.nodup_toList free.asList).1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Blank.capacity (free : Blank c g A) (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (big : 3*k+2 ≤ #A)
    (sep : Disjoint X A) (few : ∀ x ∈ X, #(hits c g A x) ≤ 2) :
    Finset.card X + #A ≤ 4*k := by
  have nd : (X.toList ++ A.toList).Nodup :=
    List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,
      fun x hx y hy e => disjoint_left.mp sep (mem_toList.mp hx) (e ▸ mem_toList.mp hy)⟩
  obtain ⟨cap,rest⟩ := sideBound (by omega : 2 ≤ k) avoid (sideLawExact hk avoid)
    A.nodup_toList free.asList
  have result := sideCapacity (by omega : 2 ≤ k) avoid nd rest
  rw [List.countP_eq_length.mpr] at result
  · rw [length_toList] at cap
    rw [length_toList,length_toList] at result
    omega
  intro x hx
  have cnt : contacts c x g A.toList = #(hits c g A x) := by
    unfold contacts hits
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),
      List.toFinset_filter,toList_toFinset]
    simp
  have := few x (mem_toList.mp hx)
  simp only [demand,decide_eq_true_eq,cnt,length_toList]
  omega

structure Guards (c : Coloring m) (g : Color) (A B X : Finset (Vertex m)) : Prop where
  left : Blank c g A
  right : Blank c g B
  sides : Disjoint A B
  away : Disjoint X A
  apart : Disjoint X B
  all : #A + #B + #X = m
  opposite : ∀ x ∈ X, ∀ a ∈ A, ∀ b ∈ B, c.color x a = g → c.color x b ≠ g
  pair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c.color x y = g →
    ∀ a ∈ A, ∀ b ∈ A, c.color x a = g → c.color y b = g → a = b

namespace Guards

variable (s : Guards c g A B X) (hk : 4 ≤ k) (ord : m = 8*k+1)
  (avoid : ¬ HasMonoCycle c (2*k+1))

include s in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem highBlank : Blank c g (B ∪ X.filter fun x => 2 ≤ #(hits c g A x)) := by
  intro x hx y hy ne
  let H := X.filter fun z => 2 ≤ #(hits c g A z)
  have two (z : Vertex m) (hz : z ∈ H) :
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ c.color z a = g ∧ c.color z b = g := by
    obtain ⟨a,pa,b,pb,ne⟩ := one_lt_card.mp (mem_filter.mp hz).2
    exact ⟨a,(mem_filter.mp pa).1,b,(mem_filter.mp pb).1,ne,
      (mem_filter.mp pa).2,(mem_filter.mp pb).2⟩
  have cross (z w : Vertex m) (hz : z ∈ H) (hw : w ∈ B) : c.color z w ≠ g := by
    obtain ⟨a,ha,_,_,_,e,_⟩ := two z hz
    exact s.opposite z (mem_filter.mp hz).1 a ha w hw e
  rcases mem_union.mp hx with b|p <;> rcases mem_union.mp hy with d|q
  · exact s.right _ b _ d ne
  · rw [c.symmetric]; exact cross y x q b
  · exact cross x y p d
  intro edge
  obtain ⟨a,ha,b,hb,ab,ea,eb⟩ := two x p
  obtain ⟨u,hu,_,_,_,eu,_⟩ := two y q
  have f := s.pair x (mem_filter.mp p).1 y (mem_filter.mp q).1 ne edge
  exact ab ((f _ ha _ hu ea eu).trans (f _ hb _ hu eb eu).symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem supplement {Y : Finset (Vertex m)} {j : ℕ}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (sep : Disjoint Y A) (sub : T ⊆ Y) (low : #T + j ≤ 2)
    (free : Blank c g (A ∪ T)) (big : 3*k+2 ≤ #A + #T)
    (few : ∀ x ∈ Y, #(hits c g A x) ≤ j) :
    Finset.card Y + #A ≤ 4*k := by
  have plus : #(A ∪ T) = #A + #T := card_union_of_disjoint (sep.symm.mono_right sub)
  have apart : Disjoint (Y \ T) (A ∪ T) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact (mem_union.mp h).elim (disjoint_left.mp sep h1) h2
  have cap := free.capacity hk avoid (by omega) apart (by
    intro x hx
    have l := few x (mem_sdiff.mp hx).1
    unfold hits at l ⊢
    rw [filter_union]
    exact (card_union_le ..).trans ((Nat.add_le_add l (card_filter_le ..)).trans (by omega)))
  have := card_sdiff_add_card_eq_card sub
  omega

include s hk ord avoid in

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ceiling (sub : T ⊆ X) (one : #T ≤ 1) (free : Blank c g (A ∪ T)) :
    Finset.card A + #T ≤ 3*k+1 := by
  by_contra! big
  let H := X.filter fun x => 2 ≤ #(hits c g A x)
  have high : #(B ∪ H) ≤ 4*k := s.highBlank.bound hk avoid
  rw [card_union_of_disjoint (s.apart.symm.mono_right (filter_subset ..))] at high
  have low : #(X \ H) + #A ≤ 4*k := by
    refine supplement (T:=T) (j:=1) hk avoid (s.away.mono_left sdiff_subset)
      ?_ (by omega) free (by omega) ?_
    · intro x hx
      refine mem_sdiff.mpr ⟨sub hx,fun h => ?_⟩
      obtain ⟨a,pa,_,_,_⟩ := one_lt_card.mp (mem_filter.mp h).2
      obtain ⟨ha,e⟩ := mem_filter.mp pa
      exact free x (mem_union_right _ hx) a (mem_union_left _ ha)
        (fun eq => disjoint_left.mp s.away (sub hx) (eq.symm ▸ ha)) e
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    by_contra! h
    exact no (mem_filter.mpr ⟨hx,h⟩)
  have := card_sdiff_add_card_eq_card (show H ⊆ X from filter_subset ..)
  have n := s.all
  change #B + #H ≤ 4*k at high
  omega

include s hk ord avoid in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem small : #A ≤ 3*k+1 := by
  simpa using s.ceiling hk ord avoid (T:=∅) (empty_subset _) (by simp) (by simpa using s.left)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem enlarge (free : Blank c g A) (extra : Blank c g T)
    (miss : ∀ x ∈ T, ∀ a ∈ A, c.color x a ≠ g) : Blank c g (A ∪ T) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with a|u <;> rcases mem_union.mp hy with b|v
  · exact free _ a _ b ne
  · rw [c.symmetric]; exact miss _ v _ a
  · exact miss _ u _ b
  · exact extra _ u _ v ne

include s hk ord avoid in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem touches (large : #A = 3*k+1) (x : Vertex m) (hx : x ∈ X) :
    ∃ a ∈ A, c.color x a = g := by
  by_contra! miss
  have free := enlarge (T:={x}) s.left (by simp [Blank]) (by simpa using miss)
  have := s.ceiling hk ord avoid (singleton_subset_iff.mpr hx) (by simp) free
  rw [card_singleton] at this
  omega

include s hk ord avoid in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem joined (large : #A = 3*k+1) (other : #B = 3*k)
    (x : Vertex m) (hx : x ∈ X) (y : Vertex m) (hy : y ∈ X) (ne : x ≠ y) :
    c.color x y = g := by
  have miss (z : Vertex m) (hz : z ∈ X) (b : Vertex m) (hb : b ∈ B) : c.color z b ≠ g := by
    obtain ⟨a,ha,h⟩ := s.touches hk ord avoid large z hz
    exact s.opposite z hz a ha b hb h
  by_contra edge
  have free : Blank c g {x,y} := by
    intro u hu v hv d
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact absurd rfl d
    · exact edge
    · rw [c.symmetric]; exact edge
    · exact absurd rfl d
  have sub : ({x,y} : Finset _) ⊆ X := by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption
  have nt : #({x,y} : Finset _) = 2 := by simp [ne]
  have cap := supplement (j:=0) hk avoid s.apart sub (by omega)
    (enlarge s.right free fun z hz => miss z (sub hz)) (by omega) (by
      intro z hz
      have eq : hits c g B z = ∅ := eq_empty_iff_forall_notMem.mpr fun b h =>
        miss z hz b (mem_filter.mp h).1 (mem_filter.mp h).2
      simp [eq])
  have n := s.all
  omega

include s hk ord avoid in

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem narrow (t : Guards c g B A X) (large : #A = 3*k+1) :
    Finset.card B < 3*k := by
  by_contra! bad
  have n := s.all
  have le := t.small hk ord avoid
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨a,ha,e⟩ := s.touches hk ord avoid large x hx
  have other : #B = 3*k := by
    by_contra no
    obtain ⟨b,hb,f⟩ := t.touches hk ord avoid (by omega) x hx
    exact s.opposite _ hx _ ha _ hb e f
  have link := s.joined hk ord avoid large other
  have fixed (y : Vertex m) (hy : y ∈ X) : c.color y a = g := by
    by_cases ne : x = y
    · exact ne ▸ e
    obtain ⟨b,hb,f⟩ := s.touches hk ord avoid large y hy
    exact (s.pair x hx y hy ne (link x hx y hy ne) a ha b hb e f).symm ▸ f
  have cl : Clique c g (a :: X.toList) := by
    intro u hu v hv d
    simp only [List.mem_cons,mem_toList] at hu hv
    rcases hu with rfl|hu <;> rcases hv with rfl|hv
    · exact absurd rfl d
    · rw [c.symmetric]; exact fixed _ hv
    · exact fixed _ hu
    · exact link _ hu _ hv d
  have nd : (a :: X.toList).Nodup := List.nodup_cons.mpr
    ⟨fun h => disjoint_left.mp s.away (mem_toList.mp h) ha,X.nodup_toList⟩
  exact avoid (cliqueCycle cl nd (by omega) (by rw [List.length_cons,length_toList]; omega))

include s hk ord avoid in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem floor (t : Guards c g B A X) : 2*k+1 ≤ #X := by
  have n := s.all
  have a := s.small hk ord avoid
  have b := t.small hk ord avoid
  have l := s.narrow hk ord avoid t
  have r := t.narrow hk ord avoid s
  omega

end Guards

open Repair.TwoColour

def route (c : Coloring m) (g : Color) (S : Finset (Vertex m))
    (a b : Vertex m) (q : ℕ) : Prop :=
  ∃ P : List (Vertex m), PathOn (c.colourGraph g) S a b P ∧ P.length = q

variable {x y a b : Vertex m}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem route.one (p : route c g T a b (2*k)) (hx : x ∉ T)
    (xa : c.color x a = g) (xb : c.color x b = g) : HasMonoCycle c (2*k+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,l⟩,len⟩ := p
  have ax : (c.colourGraph g).Adj x a := by
    refine ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_head? f)),xa⟩
  have bx : (c.colourGraph g).Adj x b := by
    refine ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_getLast? l)),xb⟩
  have nd' : (x :: P).Nodup := List.nodup_cons.mpr ⟨fun z => hx (sub _ z),nd⟩
  have ch' : (x :: P).IsChain (c.colourGraph g).Adj :=
    ch.cons (by simpa [f] using ax)
  have h := cycleOfList (S:=univ) nd' (fun _ _ => mem_univ _) rfl
    (by simp [List.getLast?_cons,l]) ch' bx.symm
  rw [List.length_cons,len] at h
  obtain ⟨u,i,_,e⟩ := h
  exact ⟨u,g,fun _ _ h => i h,fun t => (e t).2⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem route.two (p : route c g T a b (2*k-1)) (hk : 1 ≤ k)
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (xa : c.color x a = g) (yb : c.color y b = g) (xy : c.color x y = g) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,l⟩,len⟩ := p
  have ax : (c.colourGraph g).Adj x a :=
    ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_head? f)),xa⟩
  have by' : (c.colourGraph g).Adj y b :=
    ⟨fun e => hy (e.symm ▸ sub _ (List.mem_of_mem_getLast? l)),yb⟩
  have ex : (c.colourGraph g).Adj x y := ⟨ne,xy⟩
  have nd' : (y :: x :: P).Nodup :=
    List.nodup_cons.mpr ⟨fun z => (List.mem_cons.mp z).elim ne.symm (fun h => hy (sub _ h)),
      List.nodup_cons.mpr ⟨fun z => hx (sub _ z),nd⟩⟩
  have ch' : (x :: P).IsChain (c.colourGraph g).Adj := ch.cons (by simpa [f] using ax)
  have ch'' : (y :: x :: P).IsChain (c.colourGraph g).Adj := ch'.cons (by simpa using ex.symm)
  have h := cycleOfList (S:=univ) nd' (fun _ _ => mem_univ _) rfl
    (by simp [List.getLast?_cons,l]) ch'' by'.symm
  rw [List.length_cons,List.length_cons,len,show 2*k-1+1+1 = 2*k+1 by omega] at h
  obtain ⟨u,i,_,e⟩ := h
  exact ⟨u,g,fun _ _ h => i h,fun t => (e t).2⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pathFloor (hk : 4 ≤ k) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (left : Blank c g A)
    (right : Blank c g B) (sides : Disjoint A B)
    (cross : ∀ a ∈ A, ∀ b ∈ B, route c g (A ∪ B) a b (2*k))
    (sameA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → route c g (A ∪ B) a b (2*k-1))
    (sameB : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → route c g (A ∪ B) a b (2*k-1)) :
    2*k+1 ≤ #(univ \ (A ∪ B)) := by
  let U := univ \ (A ∪ B)
  have away (x : Vertex m) (hx : x ∈ U) : x ∉ A ∪ B := (mem_sdiff.mp hx).2
  have ad := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ U → x ∈ A → False from
    fun _ hx ha => away _ hx (mem_union_left _ ha))
  have bd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ U → x ∈ B → False from
    fun _ hx hb => away _ hx (mem_union_right _ hb))
  have sum : #A + #B + #U = m := by
    have h : #U + #(A ∪ B) = m := (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
    rw [card_union_of_disjoint sides] at h
    omega
  have s : Guards c g A B U := by
    refine ⟨left,right,sides,ad,bd,sum,?_,?_⟩
    · intro x hx a ha b hb xa xb
      exact avoid ((cross a ha b hb).one (away x hx) xa xb)
    · intro x hx y hy ne edge a ha b hb xa yb
      by_contra d
      exact avoid ((sameA a ha b hb d).two (by omega) (away x hx) (away y hy) ne xa yb edge)
  refine s.floor hk ord avoid ⟨right,left,sides.symm,bd,ad,by omega,?_,?_⟩
  · intro x hx b hb a ha xb xa
    exact s.opposite x hx a ha b hb xa xb
  · intro x hx y hy ne edge a ha b hb xa yb
    by_contra d
    exact avoid ((sameB a ha b hb d).two (by omega) (away x hx) (away y hy) ne xa yb edge)

end Erdos556.OddSmall
end
