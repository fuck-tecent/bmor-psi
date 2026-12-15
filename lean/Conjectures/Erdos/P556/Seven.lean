import Conjectures.Erdos.P556.SevenHigh
import Conjectures.Erdos.P556.SevenLight0
import Conjectures.Erdos.P556.SevenLight1
import Conjectures.Erdos.P556.SevenPos
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- Seven
section
namespace Erdos556.Seven
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert_light (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h9 : e 1 2 = k)
    (h16 : e 2 3 = k)
    (h22 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) k)
    (r6 : ban (row e 6) k)
    (r7 : ban (row e 7) k)
    (r8 : ban (row e 8) k)
    (h31 : e 5 6 = (!k)) : False :=
  splitEdge (e 0 7) k
  (fun h7 => SevenLight0 e avoid k h1 h9 h16 h22 h4 r5 r6 r7 r8 h31 h7)
  (fun h7 => SevenLight1 e avoid k h1 h9 h16 h22 h4 r5 r6 r7 r8 h31 h7)
open Finset
abbrev V := Fin 13
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) : False := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 8 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 8 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    by_cases many : 5 ≤ #H
    · obtain ⟨z,hz,w,hw,t,ht,nd,s⟩ := three H (filter_subset ..) many x y hx hy xy
      apply cert_high _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
      all_goals rw [roweq _ _ _ _ _ _ _ rfl]
      · exact hhigh x hx
      · exact hhigh y hy
      · exact hhigh z hz
      · exact hhigh w hw
      · exact hhigh t ht
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 7 ≤ #L by omega)
  let p : Fin 7 → V := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ h =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext h)
  have pm (i : Fin 7) : p i ∈ L := sub ((T.equivFinOfCardEq sz).symm i).property
  exact safe p k pi fun i => clique _ (pm i) _ (pm _) (fun e =>
    next_ne_self (by decide : 2 ≤ 7) i (pi e).symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bool_seven (e : E) (sym : ∀ x y, e x y = e y x) :
    ∃ (f : Fin 7 → V) (k : Bool), Function.Injective f ∧
      ∀ i, e (f i) (f (next i)) = k := by
  apply Classical.byContradiction
  intro hn
  have safe : Safe e := fun p k h h' => hn ⟨p,k,h,h'⟩
  let j := fun a : Fin 9 => Fin.castAdd 4 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨p,k,pinj,mono⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 13) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) k
  exact mono

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem side {m : ℕ} (c : Coloring m) (r : Color) (p : V → Vertex m)
    (inj : Function.Injective p) (miss : ∀ i j, i ≠ j → c.color (p i) (p j) ≠ r) :
    HasMonoCycle c 7 := by
  let e : E := fun i j => Five.bit r (c.color (p i) (p j))
  obtain ⟨f,k,fi,h⟩ := bool_seven e (fun x y => congrArg (Five.bit r) (c.symmetric _ _))
  have ne (i : Fin 7) : f i ≠ f (next i) := fun eq =>
    next_ne_self (by decide : 2 ≤ 7) i (fi eq).symm
  refine ⟨p ∘ f,c.color (p (f 0)) (p (f (next 0))),fun _ _ eq => fi (inj eq),?_⟩
  intro i
  exact Five.bit_inj r _ _ (miss _ _ (ne i)) (miss _ _ (ne 0)) ((h i).trans (h 0).symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bipartiteColour (c : Coloring 25) (r : Color)
    (hB : Core.Bip c r (fun _ => true)) : HasMonoCycle c 7 := by
  obtain ⟨cut,hcut⟩ := hB
  let S := fun b : Bool => (univ : Finset (Vertex 25)).filter fun x => cut x = b
  have htotal : #(S false) + #(S true) = 25 := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun x => cut x = false)
    simpa [S] using h
  have hlarge : ∃ b, 13 ≤ #(S b) := by
    by_cases hb : 13 ≤ #(S false)
    · exact ⟨false,hb⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := hlarge
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq hb
  let p : V → Vertex 25 := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ e =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext e)
  have pm (i : V) : cut (p i) = b :=
    (mem_filter.mp (hT ((T.equivFinOfCardEq sz).symm i).property)).2
  refine side c r p pi ?_
  intro i j ne col
  exact hcut _ _ (fun e => ne (pi e)) rfl rfl col ((pm i).trans (pm j).symm)

end Erdos556.Seven
end
