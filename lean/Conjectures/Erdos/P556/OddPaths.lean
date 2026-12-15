import Conjectures.Erdos.P556.GraphBridge
import Conjectures.Erdos.P556.GraphPartition
import Conjectures.Erdos.P556.Nine
import Conjectures.Erdos.P556.OddSmallCaps
import Conjectures.Erdos.P556.OddTwoColourRamsey
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineBudget
section
namespace Erdos556.Nine

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y z a : Vertex 33} {X Y W T : List (Vertex 33)}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sparse14 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nd : (X ++ T).Nodup) (sz : T.length = 14) (ft : Free c g T)
    (low : ∀ x ∈ X, contacts c x g T ≤ 2) : X.length ≤ 2 := by
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid nd
    (sideBound (by decide) avoid law (List.nodup_append.mp nd).2.1 ft).2
  have full : X.countP (demand c g 4 T) = X.length := by
    apply List.countP_eq_length.mpr
    intro i hi
    have u := low i hi
    simp only [demand,decide_eq_true_eq,sz]
    omega
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem except14 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nx : X.Nodup) (nt : T.Nodup) (sz : T.length = 14) (ft : Free c g T)
    (out : ∀ x ∈ X, x ∉ W → x ∉ T)
    (low : ∀ x ∈ X, x ∉ W → contacts c x g T ≤ 2) :
    X.length ≤ W.length + 2 := by
  let p := fun i => decide (i ∈ W)
  let U := X.filter (fun i => !p i)
  have sub : ∀ i ∈ U, i ∈ X ∧ i ∉ W := by
    intro i hi
    simpa [U,p] using hi
  have sep : (U ++ T).Nodup := by
    refine List.nodup_append.mpr ⟨nx.filter _,nt,?_⟩
    intro i hi j hj e
    exact out i (sub i hi).1 (sub i hi).2 (e.symm ▸ hj)
  have cap := sparse14 avoid law sep sz ft (fun i hi => low i (sub i hi).1 (sub i hi).2)
  have inside : X.filter p ⊆ W :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have bd := (nx.filter p).length_le_of_subset inside
  have eq : (X.filter p).length + U.length = X.length := by
    simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem prependFree (f : Free c g T) (miss : ∀ y ∈ T, c.color x y ≠ g) :
    Free c g (x :: T) := by
  intro i hi j hj e
  rcases List.mem_cons.mp hi with a|hi' <;> rcases List.mem_cons.mp hj with b|hj'
  · exact False.elim (e (a.trans b.symm))
  · rw [a]; exact miss _ hj'
  · rw [b,c.symmetric]; exact miss _ hi'
  · exact f _ hi' _ hj' e

structure Long (c : Coloring 33) (g : Color) (L R : Mask 33) (X : List (Vertex 33)) : Prop where
  avoid : ¬ HasMonoCycle c 9
  law : SideLaw c g 4
  nx : X.Nodup
  sz : X.length = 9
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  l : size L = 13
  r : size R = 11
  disL : ∀ x ∈ X, x ∉ verts L
  disR : ∀ x ∈ X, x ∉ verts R
  hit : ∀ x ∈ X, ∃ a ∈ verts L, c.color x a = g
  miss : ∀ x ∈ X, Miss c g x R
  separate : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d →
      c.color x a = g → c.color y d = g → c.color x y ≠ g

namespace Long

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem triple (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : c.color x y ≠ g) (q : c.color x z ≠ g) (t : c.color y z ≠ g) :
    ∃ i ∈ X, i ∉ [x,y,z] ∧ c.color i x = g ∧ c.color i y = g ∧ c.color i z = g := by
  let T := x :: y :: z :: verts R
  have d : T.Nodup := by
    simp only [T,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨xy,xz,h.disR _ hx⟩,⟨yz,h.disR _ hy⟩,h.disR _ hz,distinctVerts _⟩
  have f : Free c g T :=
    prependFree (prependFree (prependFree h.fr (h.miss _ hz))
      (List.forall_mem_cons.mpr ⟨t,h.miss _ hy⟩))
      (List.forall_mem_cons.mpr ⟨p,List.forall_mem_cons.mpr ⟨q,h.miss _ hx⟩⟩)
  by_contra! bad
  have bound : X.length ≤ [x,y,z].length + 2 := by
    refine except14 h.avoid h.law h.nx d (by simp [T,h.r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro m; simp [T,ni.1,ni.2.1,ni.2.2,h.disR _ hi] at m
    · intro i hi ni
      have no := bad i hi ni
      have m : contacts c i g (verts R) = 0 :=
        List.countP_eq_zero.mpr fun j hj e => h.miss i hi j hj (of_decide_eq_true e)
      unfold contacts at m
      simp only [T,contacts,List.countP_cons,m,decide_eq_true_eq]
      split_ifs <;> first | omega | solve_by_elim
  have := h.sz
  simp at bound
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem commonAnchor (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (edge : c.color x y = g) {a d : Vertex 33}
    (ha : a ∈ verts L) (hd : d ∈ verts L)
    (xa : c.color x a = g) (yd : c.color y d = g) : a = d :=
  by_contra fun n => h.separate x hx y hy ne a ha d hd n xa yd edge

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem neighbor (h : Long c g L R X) (hx : x ∈ X) :
    ∃ y ∈ X, x ≠ y ∧ c.color x y = g := by
  by_contra! bad
  let U := X.erase x
  have n : U.Nodup := h.nx.erase x
  have len : U.length = 8 := by simp [U,List.length_erase_of_mem hx,h.sz]
  have sub : U ⊆ X := List.erase_subset
  have dif : ∀ y ∈ U, x ≠ y := fun y hy eq => h.nx.not_mem_erase (eq.symm ▸ hy)
  have cl : Clique c g U := by
    intro y hy z hz ne
    by_contra no
    obtain ⟨i,hi,di,e,_⟩ := h.triple hx (sub hy) (sub hz) (dif _ hy) (dif _ hz) ne
      (bad y (sub hy) (dif _ hy)) (bad z (sub hz) (dif _ hz)) no
    exact bad i hi (fun eq => di (by simp [eq])) ((c.symmetric _ _).trans e)
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (show 0 < U.length by omega)
  obtain ⟨a,ha,ya⟩ := h.hit _ (sub hy)
  have all : ∀ z ∈ U, c.color z a = g := by
    intro z hz
    by_cases e : y = z
    · exact e ▸ ya
    obtain ⟨d,hd,zd⟩ := h.hit _ (sub hz)
    have ad := h.commonAnchor (sub hy) (sub hz) e (cl y hy z hz e) ha hd ya zd
    exact ad.symm ▸ zd
  have na : a ∉ U := fun m => h.disL _ (sub m) ha
  have ca : Clique c g (a :: U) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact all _ hj'
    · exact all _ hi'
    · exact cl _ hi' _ hj' ne
  exact h.avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨na,n⟩) (by decide)
    (by rw [List.length_cons,len]))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem uniqueContact (h : Long c g L R X) (hx : x ∈ X)
    {a d : Vertex 33} (ha : a ∈ verts L) (hd : d ∈ verts L)
    (xa : c.color x a = g) (xd : c.color x d = g) : a = d := by
  obtain ⟨y,hy,ne,e⟩ := h.neighbor hx
  obtain ⟨t,ht,yt⟩ := h.hit _ hy
  exact (h.commonAnchor hx hy ne e ha ht xa yt).trans
    (h.commonAnchor hx hy ne e hd ht xd yt).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem priceOne (h : Long c g L R X) (hx : x ∈ X) : contacts c x g (verts L) = 1 := by
  obtain ⟨a,ha,e⟩ := h.hit _ hx
  let p := fun i => decide (c.color x i = g)
  have singleton : ((verts L).filter p).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup ((distinctVerts L).filter p) (by simp)).mpr
    intro i
    rw [List.mem_filter,List.mem_singleton]
    exact ⟨fun t => h.uniqueContact hx t.1 ha (of_decide_eq_true t.2) e,
      by intro eq; subst i; simp [p,ha,e]⟩
  rw [contacts,List.countP_eq_length_filter]
  exact singleton.length_eq

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sameAnchor (h : Long c g L R X) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (ha : a ∈ verts L) (xa : c.color x a = g)
    (ya : c.color y a = g) : c.color x y = g := by
  by_contra bad
  let U := (verts L).erase a
  let T := x :: y :: U
  have u : U ⊆ verts L := List.erase_subset
  have nx : x ∉ U := fun m => h.disL _ hx (u m)
  have ny : y ∉ U := fun m => h.disL _ hy (u m)
  have miss : ∀ i ∈ X, c.color i a = g → ∀ z ∈ U, c.color i z ≠ g := by
    intro i hi e z hz t
    have eq := h.uniqueContact hi ha (u hz) e t
    exact (distinctVerts L).not_mem_erase (eq.symm ▸ hz)
  have nt : T.Nodup := List.nodup_cons.mpr ⟨by simp [ne,nx],
    List.nodup_cons.mpr ⟨ny,(distinctVerts L).erase a⟩⟩
  have fu : Free c g U := fun i hi j hj => h.fl _ (u hi) _ (u hj)
  have ft : Free c g T :=
    prependFree (prependFree fu (miss _ hy ya))
      (List.forall_mem_cons.mpr ⟨bad,miss _ hx xa⟩)
  have sz : T.length = 14 := by simp [T,U,List.length_erase_of_mem ha,h.l]
  have bound : X.length ≤ [x,y].length + 2 := by
    refine except14 h.avoid h.law h.nx nt sz ft ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro mem
      have no : i ∉ U := fun m => h.disL _ hi (u m)
      simp [T,ni.1,ni.2,no] at mem
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      by_cases t : c.color i a = g
      · have z : contacts c i g U = 0 :=
          List.countP_eq_zero.mpr (fun j hj e => miss _ hi t _ hj (of_decide_eq_true e))
        unfold contacts at z
        simp only [T,contacts,List.countP_cons,z]
        split_ifs <;> omega
      · obtain ⟨d,hd,e⟩ := h.hit _ hi
        have dif : d ≠ a := fun eq => t (eq ▸ e)
        have ix := h.separate _ hi _ hx ni.1 _ hd _ ha dif e xa
        have iy := h.separate _ hi _ hy ni.2 _ hd _ ha dif e ya
        have p := h.priceOne hi
        unfold contacts at p
        simp [T,U,contacts,ix,iy,t,List.countP_erase,p]
  have := h.sz
  simp at bound
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem twoClasses (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : c.color x y ≠ g) (q : c.color x z ≠ g) : c.color y z = g := by
  by_contra t
  obtain ⟨i,hi,no,ix,iy,_⟩ := h.triple hx hy hz xy xz yz p q t
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
  obtain ⟨a,ha,e⟩ := h.hit _ hi
  obtain ⟨d,hd,j⟩ := h.hit _ hx
  obtain ⟨b,hb,l⟩ := h.hit _ hy
  have ad := h.commonAnchor hi hx no.1 ix ha hd e j
  have ab := h.commonAnchor hi hy no.2.1 iy ha hb e l
  exact p (h.sameAnchor hx hy xy ha (ad.symm ▸ j) (ab.symm ▸ l))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem smallClass (h : Long c g L R X) (sub : Y ⊆ X)
    (nd : Y.Nodup) (cl : Clique c g Y) : Y.length ≤ 7 := by
  by_contra! big
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < Y.length by omega)
  obtain ⟨a,ha,e⟩ := h.hit _ (sub hi)
  have all : ∀ y ∈ Y, c.color y a = g := by
    intro y hy
    by_cases n : i = y
    · exact n ▸ e
    obtain ⟨d,hd,t⟩ := h.hit _ (sub hy)
    have eq := h.commonAnchor (sub hi) (sub hy) n (cl i hi y hy n) ha hd e t
    exact eq.symm ▸ t
  have no : a ∉ Y := fun m => h.disL _ (sub m) ha
  have ca : Clique c g (a :: Y) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact all _ hj'
    · exact all _ hi'
    · exact cl _ hi' _ hj' ne
  exact h.avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨no,nd⟩)
    (by decide) (by rw [List.length_cons]; omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem partition (h : Long c g L R (verts (outside B))) :
    ∃ P Q : Mask 33, Apart P Q ∧ join P Q = outside B ∧
      size P ≤ 7 ∧ size Q ≤ 7 ∧ cut c g P Q = 0 := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos
    (show 0 < (verts (outside B)).length by rw [h.sz]; decide)
  obtain ⟨a,ha,e⟩ := h.hit _ hi
  let P : Mask 33 := fun x => outside B x && decide (c.color x a = g)
  let Q : Mask 33 := fun x => outside B x && !decide (c.color x a = g)
  have pm (j) : j ∈ verts P ↔ j ∈ verts (outside B) ∧ c.color j a = g := by simp [P]
  have qm (j) : j ∈ verts Q ↔ j ∈ verts (outside B) ∧ c.color j a ≠ g := by simp [Q]
  have ap : Apart P Q := by
    intro j hj
    simp [P] at hj
    simp [Q,hj]
  have un : join P Q = outside B := by
    funext j
    by_cases t : c.color j a = g <;> simp [join,P,Q,t]
  have no : ∀ x ∈ verts P, ∀ y ∈ verts Q, c.color x y ≠ g := by
    intro x hx y hy ey
    obtain ⟨sx,ex⟩ := (pm _).mp hx
    obtain ⟨sy,ny⟩ := (qm _).mp hy
    have n : x ≠ y := fun eq => ny (eq ▸ ex)
    obtain ⟨d,hd,dy⟩ := h.hit _ sy
    have eq := h.commonAnchor sx sy n ey ha hd ex dy
    exact ny (eq.symm ▸ dy)
  refine ⟨P,Q,ap,un,?_,?_,?_⟩
  · rw [← verts_length]
    refine h.smallClass (fun _ t => ((pm _).mp t).1) (distinctVerts _) ?_
    intro x hx y hy ne
    obtain ⟨sx,ex⟩ := (pm _).mp hx
    obtain ⟨sy,ey⟩ := (pm _).mp hy
    exact h.sameAnchor sx sy ne ha ex ey
  · rw [← verts_length]
    refine h.smallClass (fun _ t => ((qm _).mp t).1) (distinctVerts _) ?_
    intro x hx y hy ne
    obtain ⟨sx,ex⟩ := (qm _).mp hx
    obtain ⟨sy,ey⟩ := (qm _).mp hy
    have ip := (pm _).mpr ⟨hi,e⟩
    exact h.twoClasses hi sx sy (fun t => ex (t ▸ e)) (fun t => ey (t ▸ e))
      ne (no _ ip _ hx) (no _ ip _ hy)
  · rw [cutProduct c g ap]
    apply List.countP_eq_zero.mpr
    rintro ⟨x,y⟩ hx t
    rw [List.mem_product] at hx
    exact no _ hx.1 _ hx.2 (of_decide_eq_true t)

end Long

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem completeCap (c : Coloring 33) (g : Color) (A : Mask 33) :
    2*e c g A + size A ≤ size A * size A := by
  generalize h : size A = n
  induction n generalizing A with
  | zero =>
    have no : Free c g (verts A) := by
      have empty : verts A = [] := List.eq_nil_of_length_eq_zero (by rw [verts_length,h])
      simp [empty,Free]
    rw [freeEdges no]
  | succ n ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos
      (show 0 < (verts A).length by rw [verts_length,h]; omega)
    have mem := mem_verts.mp hx
    have ap : Apart (dropOne A x) (one x) := addOne (by simp [dropOne])
    have eq : join (dropOne A x) (one x) = A := by
      funext i
      by_cases t : i = x
      · simp [join,dropOne,one,t,mem]
      · simp [join,dropOne,one,t]
    have len := size_join ap
    rw [eq,h,size_one] at len
    have lower := ih _ (show size (dropOne A x) = n by omega)
    have cap := cutBound c g ap
    rw [size_one,Nat.mul_one] at cap
    have no : Free c g (verts (one x)) := by
      rw [verts_one]
      intro i hi j hj ne
      exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
    have ed := e_join c g ap
    rw [eq,freeEdges no] at ed
    rw [Nat.succ_mul n (n+1),Nat.mul_succ n n]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutSum (c : Coloring 33) (g : Color) (ap : Apart L R) :
    cut c g L R = ((verts L).map (fun x => contacts c x g (verts R))).sum := by
  rw [cutProduct c g ap]
  generalize verts L = U
  induction U with
  | nil => simp
  | cons i U ih =>
    simp [List.product_cons,List.countP_append,List.countP_map,ih,contacts,Function.comp_def]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Long.budget (h : Long c g L R (verts (outside B))) (union : join L R = B) (lr : Apart L R) :
    e c g (outside B) + cut c g (outside B) B ≤ 31 := by
  obtain ⟨P,Q,ap,un,p,q,zero⟩ := h.partition
  have len := h.sz
  rw [verts_length] at len
  have sum := size_join ap
  rw [un,len] at sum
  have ed := e_join c g ap
  rw [un,zero] at ed
  have cp := completeCap c g P
  have cq := completeCap c g Q
  have a : Apart (outside B) B := by simp [Apart,outside]
  have cross := cutSum c g a
  have costs : ∀ x ∈ verts (outside B), contacts c x g (verts B) = 1 := by
    intro x hx
    have price := h.priceOne hx
    have miss : contacts c x g (verts R) = 0 := List.countP_eq_zero.mpr
      (fun y hy e => h.miss _ hx _ hy (of_decide_eq_true e))
    have perm : (verts B).Perm (verts L ++ verts R) := union ▸ verts_join lr
    unfold contacts at *
    rw [perm.countP_eq,List.countP_append,price,miss]
  rw [List.map_congr_left costs] at cross
  simp [len] at cross
  have cases : size P = 2 ∨ size P = 3 ∨ size P = 4 ∨ size P = 5 ∨ size P = 6 ∨ size P = 7 := by omega
  rcases cases with t|t|t|t|t|t <;> rw [t] at cp sum <;>
    have v : size Q = 9-size P := by omega
  all_goals rw [v,t] at cq; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem decompose (c : Coloring 33) (g : Color) (B : Mask 33) :
    e c g (whole 33) = e c g (outside B) + e c g B + cut c g (outside B) B := by
  have ap : Apart (outside B) B := by simp [Apart,outside]
  have eq : join (outside B) B = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  exact eq ▸ e_join c g ap

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem asymmetric (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (l : size L = 13) (r : size R = 11) (sz : size B = 24)
    (ap : Apart L R) (un : join L R = B)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (all : ∀ x, B x = false → ¬Miss c g x L)
    (same : Same c g B L) :
    e c g (outside B) + cut c g (outside B) B ≤ 31 := by
  have out : ∀ i ∈ verts (outside B), B i = false := by simp [outside]
  have prop : Long c g L R (verts (outside B)) := by
    refine ⟨avoid,law,distinctVerts _,?_,fl,fr,l,r,?_,?_,?_,
      fun i hi => (single i (out i hi)).resolve_left (all i (out i hi)),?_⟩
    · rw [verts_length]
      have := outside_count B
      omega
    · intro i hi t
      have li := mem_verts.mp t
      have bi : B i = true := by rw [←un]; simp [join,li]
      exact Bool.false_ne_true ((out i hi).symm.trans bi)
    · intro i hi t
      have ri := mem_verts.mp t
      have bi : B i = true := by rw [←un]; simp [join,ri]
      exact Bool.false_ne_true ((out i hi).symm.trans bi)
    · intro i hi
      have e := all i (out i hi)
      unfold Miss at e
      push Not at e
      exact e
    · intro i hi j hj n a ha d hd ne
      exact separated avoid same (out i hi) (out j hj) n ha hd ne
  exact prop.budget un ap

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Setup.balanced (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) (sz : size B = 24) :
    size L = 12 ∧ size R = 12 := by
  obtain ⟨_,l,r,hl,hr⟩ := h.enhanced avoid even opp left right
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have side := fun i hi => oneSide (x := i) avoid opp hi
  have sum := h.split
  have dec := decompose c g B
  have dense := h.dense
  have bd := h.bound
  by_cases t : size L = 13
  · have s : size R = 11 := by omega
    have cap := asymmetric avoid law h.fl h.fr t s sz h.ap h.union side (hl t) left
    rw [t,s] at bd
    omega
  by_cases q : size R = 13
  · have s : size L = 11 := by omega
    have sep : Apart R L := by
      intro i ri
      by_cases l : L i = true
      · exact False.elim (Bool.false_ne_true ((h.ap i l).symm.trans ri))
      · exact Bool.eq_false_iff.mpr l
    have un : join R L = B := by
      rw [← h.union]
      funext i
      simp [join,Bool.or_comm]
    have cap := asymmetric avoid law h.fr h.fl q s sz sep un
      (fun i hi => (side i hi).symm) (hr q) right
    rw [q,s] at bd
    omega
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem missingClique (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12) (nx : X.Nodup)
    (out : ∀ i ∈ X, i ∉ verts R) (many : 5 ≤ X.length)
    (miss : ∀ i ∈ X, Miss c g i R) : Clique c g X := by
  intro x hx y hy ne
  by_contra bad
  let T := x :: y :: verts R
  have d : T.Nodup := List.nodup_cons.mpr ⟨by simp only [List.mem_cons,not_or]; exact ⟨ne,out _ hx⟩,
    List.nodup_cons.mpr ⟨out _ hy,distinctVerts _⟩⟩
  have f : Free c g T := prependFree (prependFree fr (miss _ hy))
    (List.forall_mem_cons.mpr ⟨bad,miss _ hx⟩)
  have bound : X.length ≤ [x,y].length + 2 := by
    refine except14 avoid law nx d (by simp [T,r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro mem
      simp [T,ni.1,ni.2,out _ hi] at mem
    · intro i hi _
      have z : contacts c i g (verts R) = 0 := List.countP_eq_zero.mpr
        (fun j hj t => miss i hi j hj (of_decide_eq_true t))
      unfold contacts at z
      simp only [T,contacts,List.countP_cons,z]
      split_ifs <;> omega
  simp at bound
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fiveRich (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (n : (X ++ Y).Nodup) (sz : X.length + Y.length = 9)
    (out : ∀ i ∈ X ++ Y, i ∉ verts R)
    (miss : ∀ i ∈ Y, Miss c g i R) (hx : x ∈ Y) (hy : y ∈ Y)
    (ne : x ≠ y) (bad : c.color x y ≠ g) :
    ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧ 5 ≤ H.length ∧
      ∀ i ∈ H, 3 ≤ contacts c i g (x :: y :: verts R) := by
  let T := x :: y :: verts R
  have mx := List.mem_append_right X hx
  have my := List.mem_append_right X hy
  have d : T.Nodup := List.nodup_cons.mpr
    ⟨by simp only [List.mem_cons,not_or]; exact ⟨ne,out _ mx⟩,
      List.nodup_cons.mpr ⟨out _ my,distinctVerts _⟩⟩
  have f : Free c g T := prependFree (prependFree fr (miss _ hy))
    (List.forall_mem_cons.mpr ⟨bad,miss _ hx⟩)
  let p := fun i => decide (3 ≤ contacts c i g T)
  let H := X.filter p
  have sub : H ⊆ X := fun _ h => (List.mem_filter.mp h).1
  refine ⟨H,(List.nodup_append.mp n).1.filter _,sub,?_,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
  have b : (X ++ Y).length ≤ (x :: y :: H).length + 2 := by
    refine except14 avoid law n d (by simp [T,r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,not_or] at ni
      intro mem
      simp [T,ni.1,ni.2.1,out _ hi] at mem
    · intro i hi ni
      rcases List.mem_append.mp hi with xx|yy
      · by_contra! e
        exact ni (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨xx,decide_eq_true e⟩)))
      · have z : contacts c i g (verts R) = 0 :=
          List.countP_eq_zero.mpr (fun j hj t => miss _ yy _ hj (of_decide_eq_true t))
        unfold contacts at z
        simp only [T,contacts,List.countP_cons,z]
        split_ifs <;> omega
  simp only [List.length_cons,List.length_append] at b
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem insertFive (avoid : ¬ HasMonoCycle c 9)
    (cl : Clique c g X) (d : (Y ++ X).Nodup) (s : 5 ≤ X.length)
    (big : 9 ≤ X.length + Y.length)
    (rich : ∀ i ∈ Y, ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧
      5 ≤ H.length ∧ ∀ j ∈ H, c.color i j = g) : False := by
  obtain ⟨dy,dx,sep⟩ := List.nodup_append.mp d
  have u : X.length ≤ 8 := by
    by_contra! t
    exact avoid (cliqueCycle cl dx (by decide) t)
  let W := Y.take (9-X.length)
  have n : (W ++ X).Nodup := List.nodup_append.mpr
    ⟨dy.sublist (List.take_sublist _ _),dx,fun i hi => sep _ (List.mem_of_mem_take hi)⟩
  refine avoid (repairedInsertion (k := 4) (d := 8-X.length) (by decide) (by omega)
    (by simp only [W,List.length_take]; omega) n cl ?_)
  intro i hi
  obtain ⟨H,dh,sh,lh,r⟩ := rich i (List.mem_of_mem_take hi)
  exact ⟨H,dh,sh,by omega,r⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem anchors (avoid : ¬ HasMonoCycle c 9) (same : Same c g B R)
    (out : ∀ i ∈ X, B i = false) (cl : Clique c g X)
    (n : W.Nodup) (sub : W ⊆ X) (many : 5 ≤ W.length)
    (rich : ∀ i ∈ W, 3 ≤ contacts c i g (x :: y :: verts R)) :
    ∃ a ∈ verts R, ∀ i ∈ W, c.color x i = g ∧ c.color y i = g ∧ c.color a i = g := by
  have hit : ∀ i ∈ W, ∃ a ∈ verts R, c.color i a = g := by
    intro i hi
    have bound := rich _ hi
    have pos : 0 < contacts c i g (verts R) := by
      unfold contacts at *
      simp only [List.countP_cons] at bound
      split_ifs at bound <;> omega
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
    exact ⟨a,ha,of_decide_eq_true e⟩
  have equal : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ a ∈ verts R, ∀ d ∈ verts R,
      c.color i a = g → c.color j d = g → a = d := by
    intro i hi j hj ne a ha d hd e t
    by_contra dif
    exact separated avoid same (out _ (sub hi)) (out _ (sub hj)) ne ha hd dif e t
      (cl _ (sub hi) _ (sub hj) ne)
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < W.length by omega)
  obtain ⟨a,ha,e⟩ := hit i hi
  have common : ∀ j ∈ W, c.color j a = g := by
    intro j hj
    by_cases ne : i = j
    · exact ne ▸ e
    obtain ⟨d,hd,t⟩ := hit j hj
    exact (equal _ hi _ hj ne _ ha _ hd e t).symm ▸ t
  refine ⟨a,ha,?_⟩
  intro j hj
  have t : 0 < (W.erase j).length := by rw [List.length_erase_of_mem hj]; omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos t
  have zw := List.mem_of_mem_erase hz
  have zj : z ≠ j := fun eq => n.not_mem_erase (eq ▸ hz)
  let p := fun v => decide (c.color j v = g)
  have s : (verts R).filter p ⊆ [a] := by
    intro v hv
    obtain ⟨mv,jv⟩ := List.mem_filter.mp hv
    exact List.mem_singleton.mpr (equal _ zw _ hj zj _ ha _ mv (common _ zw)
      (of_decide_eq_true jv)).symm
  have u : contacts c j g (verts R) ≤ 1 := by
    rw [contacts,List.countP_eq_length_filter]
    exact ((distinctVerts R).filter p).length_le_of_subset s
  have t := rich j hj
  unfold contacts at u t
  simp only [List.countP_cons,decide_eq_true_eq] at t
  rw [c.symmetric x j,c.symmetric y j,c.symmetric a j]
  split_ifs at t <;> first | omega | exact ⟨by assumption,by assumption,common j hj⟩

private def Rich (c : Coloring 33) (g : Color) (X : List (Vertex 33)) (i : Vertex 33) :=
  ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧ 5 ≤ H.length ∧ ∀ j ∈ H, c.color i j = g

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem completeRich (sz : X.length = 5) (r : Rich c g X x) :
    ∀ i ∈ X, c.color x i = g := by
  obtain ⟨H,d,s,l,t⟩ := r
  intro i hi
  by_cases m : i ∈ H
  · exact t i m
  · have sub : i :: H ⊆ X := by
      intro j hj
      rcases List.mem_cons.mp hj with e|u
      · exact e.symm ▸ hi
      · exact s u
    have h := (List.nodup_cons.mpr ⟨m,d⟩).length_le_of_subset sub
    rw [List.length_cons] at h
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pathFour (avoid : ¬ HasMonoCycle c 9)
    (n : (X ++ Y).Nodup) (sz : X.length = 5) (sy : Y.length = 4)
    (cl : Clique c g X) (hx : x ∈ Y) (hy : y ∈ Y) (ne : x ≠ y)
    (rx : Rich c g X x) (ry : Rich c g X y)
    (all : ∀ z ∈ Y, z ≠ x → z ≠ y → ∀ i ∈ Y, z ≠ i → c.color z i = g) :
    False := by
  obtain ⟨nx,ny,sep⟩ := List.nodup_append.mp n
  have hy' : y ∈ Y.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
  have eq : ((Y.erase x).erase y).length = 2 := by
    rw [List.length_erase_of_mem hy',List.length_erase_of_mem hx,sy]
  obtain ⟨z,w,e⟩ : ∃ z w, (Y.erase x).erase y = [z,w] := by
    generalize (Y.erase x).erase y = L at *
    cases L with
    | nil => simp at eq
    | cons z L =>
      cases L with
      | nil => simp at eq
      | cons w L =>
        simp at eq
        exact ⟨z,w,by simp [eq]⟩
  have p : Y.Perm [x,y,z,w] := by
    have t := (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
    rwa [e] at t
  have d := p.nodup ny
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
  have hz : z ∈ Y := p.mem_iff.mpr (by simp)
  have hw : w ∈ Y := p.mem_iff.mpr (by simp)
  have az := all z hz (Ne.symm d.1.2.1) (Ne.symm d.2.1.1)
  have aw := all w hw (Ne.symm d.1.2.2) (Ne.symm d.2.1.2)
  let C : Mask 33 := fun i => decide (i ∈ X)
  have nc : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have path : PathOn c g C (X.head nc) (X.getLast nc) 5 :=
    ⟨X,nx,fun _ h => mem_verts.mpr (decide_eq_true h),sz,
      List.head?_eq_some_head nc,List.getLast?_eq_some_getLast nc,
      (nx.pairwise_of_forall_ne cl).isChain⟩
  have sub : [x,z,w,y] ⊆ Y := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> assumption
  have chain : [x,z,w,y].IsChain (fun i j => c.color i j = g) := by
    simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans (az _ hx (Ne.symm d.1.2.1)),
      az _ hw d.2.2.1,aw _ hy (Ne.symm d.2.1.2),by simp⟩
  apply avoid
  refine closeEar (W := [x,z,w,y]) (x := x) (y := y) path ?_ ?_ rfl rfl rfl chain
    ((c.symmetric _ _).trans (completeRich sz rx _ (List.getLast_mem nc)))
    (completeRich sz ry _ (List.head_mem nc))
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨d.1.2.1,d.1.2.2,ne⟩,⟨d.2.2.1,(Ne.symm d.2.1.1)⟩,(Ne.symm d.2.1.2),by simp⟩
  · intro i hi
    exact decide_eq_false (fun m => sep i m i (sub hi) rfl)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem secondClique (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (n : (X ++ Y).Nodup) (sz : X.length + Y.length = 9)
    (out : ∀ i ∈ X ++ Y, i ∉ verts R)
    (miss : ∀ i ∈ Y, Miss c g i R)
    (same : Same c g B R) (ox : ∀ i ∈ X, B i = false)
    (cl : Clique c g X) (big : 5 ≤ X.length) :
    Clique c g Y := by
  obtain ⟨nx,_,sep⟩ := List.nodup_append.mp n
  have rich : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c.color x y ≠ g →
      Rich c g X x ∧ Rich c g X y ∧ ∃ a ∈ verts R, Rich c g X a := by
    intro x hx y hy ne bad
    obtain ⟨H,d,s,l,t⟩ := fiveRich avoid law fr r n sz out miss hx hy ne bad
    obtain ⟨a,ha,h⟩ := anchors avoid same ox cl d s l t
    exact ⟨⟨H,d,s,l,fun i hi => (h i hi).1⟩,⟨H,d,s,l,fun i hi => (h i hi).2.1⟩,
      a,ha,⟨H,d,s,l,fun i hi => (h i hi).2.2⟩⟩
  intro x hx y hy ne
  by_contra bad
  obtain ⟨rx,ry,a,ha,ra⟩ := rich x hx y hy ne bad
  have ax : a ∉ X := fun m => out a (List.mem_append_left _ m) ha
  have ay : a ∉ Y := fun m => out a (List.mem_append_right _ m) ha
  have pre : ([a,x,y] ++ X).Nodup := by
    have na : a ≠ x := fun e => ay (e.symm ▸ hx)
    have nb : a ≠ y := fun e => ay (e.symm ▸ hy)
    have xx : x ∉ X := fun m => sep x m x hx rfl
    have yy : y ∉ X := fun m => sep y m y hy rfl
    simp [na,nb,ax,ne,xx,yy,nx]
  have all : ∀ i ∈ [a,x,y], Rich c g X i := by
    simp only [List.forall_mem_cons]
    exact ⟨ra,rx,ry,by simp⟩
  have len : X.length = 5 := by
    by_contra t
    exact insertFive avoid cl pre big (by simp; omega) all
  apply pathFour avoid n len (by omega) cl hx hy ne rx ry
  intro z hz zx zy i hi zi
  by_contra t
  have rz := (rich z hz i hi zi t).1
  have za : z ≠ a := fun e => ay (e ▸ hz)
  have zz : z ∉ X := fun m => sep z m z hz rfl
  have plus : ([z,a,x,y] ++ X).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,pre⟩
    simp [za,zx,zy,zz]
  exact insertFive avoid cl plus big (by simp [len])
    (List.forall_mem_cons.mpr ⟨rz,all⟩)

structure Balanced (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (X Y : List (Vertex 33)) : Prop where
  avoid : ¬ HasMonoCycle c 9
  law : SideLaw c g 4
  l : size L = 12
  r : size R = 12
  union : join L R = B
  ap : Apart L R
  fr : Free c g (verts R)
  n : (X ++ Y).Nodup
  sz : X.length + Y.length = 9
  big : 5 ≤ X.length
  out : ∀ i ∈ X ++ Y, B i = false
  missL : ∀ i ∈ X, Miss c g i L
  missR : ∀ i ∈ Y, Miss c g i R
  see : ∀ i ∈ Y, ∃ a ∈ verts L, c.color i a = g
  clX : Clique c g X
  clY : Clique c g Y
  left : Same c g B L
  right : Same c g B R

namespace Balanced

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem outsideR (h : Balanced c g B L R X Y) :
    ∀ i ∈ X ++ Y, i ∉ verts R := by
  intro i hi ri
  have b : B i = true := by rw [←h.union]; simp [join,mem_verts.mp ri]
  exact Bool.false_ne_true ((h.out _ hi).symm.trans b)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem witnesses (h : Balanced c g B L R X Y) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬Miss c g x R ∧ ¬Miss c g y R := by
  have many := h.big
  have len : (X ++ Y).length = 9 := by rw [List.length_append,h.sz]
  have existsHit : ∃ x ∈ X, ¬ Miss c g x R := by
    by_contra! bad
    have miss : ∀ i ∈ X ++ Y, Miss c g i R :=
      fun i hi => (List.mem_append.mp hi).elim (bad i) (h.missR i)
    have cl := missingClique h.avoid h.law h.fr h.r h.n h.outsideR (by omega) miss
    exact h.avoid (cliqueCycle cl h.n (by decide) len.ge)
  obtain ⟨x,hx,hit⟩ := existsHit
  by_contra! bad
  let W := (X.erase x) ++ Y
  have p : (X ++ Y).Perm (x :: W) := (List.perm_cons_erase hx).append_right Y
  have d := p.nodup h.n
  have nw := (List.nodup_cons.mp d).2
  have sub : W ⊆ X ++ Y := fun _ hi => p.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have l := p.length_eq
  rw [List.length_cons] at l
  have miss : ∀ i ∈ W, Miss c g i R := by
    intro i hi
    have ne : x ≠ i := fun e => (List.nodup_cons.mp d).1 (e.symm ▸ hi)
    exact (List.mem_append.mp (sub hi)).elim (fun t => bad x hx i t ne hit) (h.missR i)
  have cl := missingClique h.avoid h.law h.fr h.r nw
    (fun i hi => h.outsideR _ (sub hi)) (by omega) miss
  refine h.avoid (repairedInsertion (k := 4) (d := 0) (X := [x]) (C := W) (by decide)
    (by omega) rfl d cl ?_)
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  have dx := (List.nodup_append.mp h.n).1
  exact ⟨_,dx.erase _,List.subset_append_left _ _,by rw [List.length_erase_of_mem hx]; omega,
    fun j hj => h.clX _ hx _ (List.mem_of_mem_erase hj)
      (fun e => dx.not_mem_erase (e.symm ▸ hj))⟩

def Anchored (c : Coloring 33) (g : Color) (X : List (Vertex 33))
    (R : Mask 33) (a : Vertex 33) : Prop :=
  a ∈ verts R ∧ (∀ i ∈ X, ∀ d ∈ verts R, c.color i d = g → d = a) ∧
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ c.color x a = g ∧ c.color y a = g

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem anchor (avoid : ¬ HasMonoCycle c 9) (same : Same c g B R)
    (out : ∀ i ∈ X, B i = false) (cl : Clique c g X)
    (see : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬Miss c g x R ∧ ¬Miss c g y R) :
    ∃ a, Anchored c g X R a := by
  obtain ⟨x,hx,y,hy,ne,s,t⟩ := see
  unfold Miss at s t
  push Not at s t
  obtain ⟨a,ha,xa⟩ := s
  obtain ⟨d,hd,yd⟩ := t
  have eq : a = d := by
    by_contra dif
    exact separated avoid same (out _ hx) (out _ hy) ne ha hd dif xa yd (cl _ hx _ hy ne)
  subst d
  refine ⟨a,ha,?_,x,hx,y,hy,ne,xa,yd⟩
  intro z hz d hd zd
  by_contra dif
  by_cases zx : z = x
  · exact separated avoid same (out _ hz) (out _ hy) (by rw [zx]; exact ne)
      hd ha dif zd yd (cl _ hz _ hy (by rw [zx]; exact ne))
  · exact separated avoid same (out _ hz) (out _ hx) zx
      hd ha dif zd xa (cl _ hz _ hx zx)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem anchorsBoth (h : Balanced c g B L R X Y) :
    X.length ≤ 7 ∧ 2 ≤ Y.length ∧
      (∃ a, Anchored c g X R a) ∧ (∃ d, Anchored c g Y L d) := by
  obtain ⟨a,sa⟩ := anchor h.avoid h.right (fun i hi => h.out i (List.mem_append_left _ hi))
    h.clX h.witnesses
  obtain ⟨dx,dy,_⟩ := List.nodup_append.mp h.n
  have bound : X.length ≤ 7 := by
    by_contra! large
    have hi : X.length ≤ 8 := by
      by_contra! big
      exact h.avoid (cliqueCycle h.clX dx (by decide) big)
    obtain ⟨x,hx,y,hy,ne,xa,ya⟩ := sa.2.2
    have ax : a ∉ X := fun t => h.outsideR a (List.mem_append_left _ t) sa.1
    refine h.avoid (repairedInsertion (k := 4) (d := 0) (X := [a]) (C := X) (by decide)
      (by omega) rfl (List.nodup_cons.mpr ⟨ax,dx⟩) h.clX ?_)
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    refine ⟨[x,y],by simp [ne],?_,by simp,?_⟩
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl <;> assumption
    · simp only [List.forall_mem_cons]
      exact ⟨(c.symmetric _ _).trans xa,(c.symmetric _ _).trans ya,by simp⟩
  have sz := h.sz
  have see : ∀ i ∈ Y, ¬Miss c g i L := by
    intro i hi bad
    obtain ⟨d,hd,e⟩ := h.see i hi
    exact bad _ hd e
  refine ⟨bound,by omega,⟨a,sa⟩,anchor h.avoid h.left
    (fun i hi => h.out i (List.mem_append_right _ hi)) h.clY ?_⟩
  have g0 : 0 < Y.length := by omega
  have g1 : 1 < Y.length := by omega
  exact ⟨_,List.getElem_mem g0,_,List.getElem_mem g1,
    fun e => Nat.zero_ne_one ((List.getElem_inj dy).mp e),see _ (List.getElem_mem g0),
    see _ (List.getElem_mem g1)⟩

end Balanced
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cliqueWalk (cl : Clique c g X) (dx : X.Nodup)
    (s : 2 ≤ X.length) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    ∃ P : List (Vertex 33), P.Nodup ∧ P ⊆ X ∧ P.length = X.length ∧
      P.head? = some x ∧ P.getLast? = some y ∧
      P.IsChain (fun i j => c.color i j = g) := by
  by_cases t : X.length = 2
  · refine ⟨[x,y],by simp [ne],?_,by simp [t],rfl,rfl,by simp [List.isChain_cons_cons,cl _ hx _ hy ne]⟩
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  exact corePath (by omega) le_rfl dx (List.Subset.refl _) cl hx hy ne

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exteriorStar (avoid : ¬ HasMonoCycle c 9) (dx : (X ++ Y).Nodup)
    (sz : X.length + Y.length = 9) (a : 2 ≤ X.length) (b : 2 ≤ Y.length)
    (cx : Clique c g X) (cy : Clique c g Y) :
    (∃ u ∈ X, ∀ i ∈ X, ∀ j ∈ Y, c.color i j = g → i = u) ∨
    (∃ u ∈ Y, ∀ i ∈ X, ∀ j ∈ Y, c.color i j = g → j = u) := by
  apply crossingStar (by omega)
  intro i hi j hj v hv w hw iv jw
  by_contra! bad
  obtain ⟨n,n',sep⟩ := List.nodup_append.mp dx
  obtain ⟨P,np,sp,lp,hp,tp,cp⟩ := cliqueWalk cx n a hi hj bad.1
  obtain ⟨Q,nq,sq,lq,hq,tq,cq⟩ := cliqueWalk cy n' b hw hv bad.2.symm
  let D : Mask 33 := fun k => decide (k ∈ X)
  have path : PathOn c g D i j X.length :=
    ⟨P,np,fun k hk => mem_verts.mpr (decide_eq_true (sp hk)),lp,hp,tp,cp⟩
  exact avoid (closeEar path nq
    (fun k hk => decide_eq_false (fun e => sep k e k (sq hk) rfl))
    (by omega) hq tq cq jw ((c.symmetric _ _).trans iv))

variable {P Q : Mask 33}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem starCost (ap : Apart P Q)
    (sp : size P ≤ 7) (sq : size Q ≤ 7)
    (star : (∃ u ∈ verts P, ∀ i ∈ verts P, ∀ j ∈ verts Q, c.color i j = g → i = u) ∨
      (∃ u ∈ verts Q, ∀ i ∈ verts P, ∀ j ∈ verts Q, c.color i j = g → j = u)) :
    cut c g P Q ≤ 7 := by
  rw [cutProduct c g ap,List.countP_eq_length_filter]
  have nd : (verts P ×ˢ verts Q).Nodup := by
    change ((verts P).flatMap (fun i => (verts Q).map (fun j => (i,j)))).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (distinctVerts Q).map (fun _ _ h => (Prod.mk.inj h).2)
    · apply (distinctVerts P).pairwise_of_forall_ne
      intro i _ j _ ne p hi hj
      obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
      obtain ⟨y,_,e⟩ := List.mem_map.mp hj
      exact ne (Prod.mk.inj (eq.trans e.symm)).1
  let f := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  rcases star with ⟨u,_,h⟩|⟨u,_,h⟩
  · have sub : (verts P ×ˢ verts Q).filter f ⊆ ([u] ×ˢ verts Q) := by
      rintro ⟨i,j⟩ hi
      obtain ⟨m,e⟩ := List.mem_filter.mp hi
      rw [List.mem_product] at m ⊢
      exact ⟨List.mem_singleton.mpr (h _ m.1 _ m.2 (of_decide_eq_true e)),m.2⟩
    exact ((nd.filter f).length_le_of_subset sub).trans (by simp [sq])
  · have sub : (verts P ×ˢ verts Q).filter f ⊆ (verts P ×ˢ [u]) := by
      rintro ⟨i,j⟩ hi
      obtain ⟨m,e⟩ := List.mem_filter.mp hi
      rw [List.mem_product] at m ⊢
      exact ⟨m.1,List.mem_singleton.mpr (h _ m.1 _ m.2 (of_decide_eq_true e))⟩
    exact ((nd.filter f).length_le_of_subset sub).trans (by rw [List.length_product,verts_length,List.length_singleton,Nat.mul_one]; exact sp)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fullPair (l : size L = 12) (r : size R = 12)
    (ap : Apart L R) (high : 138 ≤ cut c g L R) (a : Vertex 33) :
    ∃ i ∈ verts L, ∃ j ∈ verts L, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      (∀ y ∈ verts R, c.color i y = g) ∧ (∀ y ∈ verts R, c.color j y = g) := by
  let p := fun i => decide (contacts c i g (verts R) = 12)
  have sum (U : List (Vertex 33)) :
      (U.map (fun i => contacts c i g (verts R))).sum ≤ 11*U.length + U.countP p := by
    induction U with
    | nil => simp
    | cons i U ih =>
      have bd : contacts c i g (verts R) ≤ 12 :=
        List.countP_le_length.trans (by rw [verts_length,r])
      rw [List.map_cons,List.sum_cons,List.length_cons,List.countP_cons]
      by_cases e : contacts c i g (verts R) = 12
      · rw [if_pos (show p i = true from decide_eq_true e)]
        omega
      · omega
  have h := sum (verts L)
  rw [←cutSum c g ap,verts_length,l,List.countP_eq_length_filter] at h
  let U := ((verts L).filter p).erase a
  have length : 2 ≤ U.length := by
    by_cases m : a ∈ (verts L).filter p
    · unfold U; rw [List.length_erase_of_mem m]; omega
    · unfold U; rw [List.erase_of_not_mem m]; omega
  have f : ∀ x ∈ U, x ∈ verts L ∧ x ≠ a ∧ ∀ y ∈ verts R, c.color x y = g := by
    intro x hx
    obtain ⟨mx,e⟩ := List.mem_filter.mp (List.mem_of_mem_erase hx)
    have t : contacts c x g (verts R) = 12 := of_decide_eq_true e
    rw [←r,←verts_length] at t
    exact ⟨mx,fun v => ((distinctVerts L).filter p).not_mem_erase (v ▸ hx),
      fun y hy => of_decide_eq_true (List.countP_eq_length.mp t y hy)⟩
  have d : U.Nodup := ((distinctVerts L).filter p).erase a
  have f0 := f _ (List.getElem_mem (by omega : 0 < U.length))
  have f1 := f _ (List.getElem_mem (by omega : 1 < U.length))
  exact ⟨_,f0.1,_,f1.1,fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e),
    f0.2.1,f1.2.1,f0.2.2,f1.2.2⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem swapApart (ap : Apart L R) : Apart R L := by
  intro i ri
  by_cases t : L i = true
  · exact False.elim (Bool.false_ne_true ((ap i t).symm.trans ri))
  · exact Bool.eq_false_iff.mpr t

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem swapJoin (L R : Mask 33) : join R L = join L R := by
  funext i
  simp [join,Bool.or_comm]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem swapCut (c : Coloring 33) (g : Color) (L R : Mask 33) :
    cut c g R L = cut c g L R := by
  apply List.countP_congr
  intro i _
  simp [across,Bool.or_comm]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shortPath (l : size L = 12) (r : size R = 12)
    (ap : Apart L R) (un : join L R = B) (high : 138 ≤ cut c g L R)
    (ha : a ∈ verts R) {d : Vertex 33} (hd : d ∈ verts L) :
    PathOn c g B a d 6 := by
  obtain ⟨i,li,j,lj,ij,id,jd,ic,jc⟩ := fullPair l r ap high d
  have hi : 138 ≤ cut c g R L := by rw [swapCut c g L R]; exact high
  obtain ⟨s,rs,t,rt,st,sa,ta,sc,tc⟩ := fullPair r l (swapApart ap) hi a
  have sep : ∀ x ∈ verts L, ∀ y ∈ verts R, x ≠ y := by
    intro x hx y hy eq
    subst y
    exact Bool.false_ne_true ((ap x (mem_verts.mp hx)).symm.trans (mem_verts.mp hy))
  have ls : ∀ x ∈ verts L, x ∈ verts B := by
    intro x hx
    rw [←un]; simp [join,mem_verts.mp hx]
  have rr : ∀ x ∈ verts R, x ∈ verts B := by
    intro x hx
    rw [←un]; simp [join,mem_verts.mp hx]
  refine ⟨[a,i,s,j,t,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨(sep _ li _ ha).symm,sa.symm,(sep _ lj _ ha).symm,ta.symm,(sep _ hd _ ha).symm⟩,
      ⟨sep _ li _ rs,ij,sep _ li _ rt,id⟩,
      ⟨(sep _ lj _ rs).symm,st,(sep _ hd _ rs).symm⟩,
      ⟨sep _ lj _ rt,jd⟩,(sep _ hd _ rt).symm,by simp⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact rr _ ha
    · exact ls _ li
    · exact rr _ rs
    · exact ls _ lj
    · exact rr _ rt
    · exact ls _ hd
  · simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans (ic _ ha),ic _ rs,sc _ lj,jc _ rt,tc _ hd,by simp⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Balanced.noCross (h : Balanced c g B L R X Y)
    (high : 138 ≤ cut c g L R) : ∀ i ∈ X, ∀ j ∈ Y, c.color i j ≠ g := by
  obtain ⟨_,_,⟨a,ha⟩,_⟩ := h.anchorsBoth
  obtain ⟨x,hx,y,hy,n,xa,ya⟩ := ha.2.2
  intro i hi j hj e
  obtain ⟨z,hz,ne,za⟩ : ∃ z ∈ X, z ≠ i ∧ c.color z a = g := by
    by_cases q : x = i
    · exact ⟨y,hy,by rw [←q]; exact n.symm,ya⟩
    · exact ⟨x,hx,q,xa⟩
  obtain ⟨d,hd,jd⟩ := h.see _ hj
  have path := shortPath h.l h.r h.ap h.union high ha.1 hd
  have sep := (List.nodup_append.mp h.n).2.2
  apply h.avoid
  refine closeEar (W := [j,i,z]) (x := j) (y := z) path ?_ ?_ rfl rfl rfl ?_
    ((c.symmetric _ _).trans jd) za
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨(sep _ hi _ hj).symm,(sep _ hz _ hj).symm⟩,ne.symm,by simp⟩
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.out _ (List.mem_append_right _ hj)
    · exact h.out _ (List.mem_append_left _ hi)
    · exact h.out _ (List.mem_append_left _ hz)
  · simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans e,h.clX _ hi _ hz ne.symm,by simp⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem onePrice (ap : Apart L R) (un : join L R = B)
    (miss : Miss c g x L) (anchor : Balanced.Anchored c g X R a)
    (hx : x ∈ X) : contacts c x g (verts B) ≤ 1 := by
  let p := fun i => decide (c.color x i = g)
  have perm : (verts B).Perm (verts L ++ verts R) := un ▸ verts_join ap
  have sub : (verts B).filter p ⊆ [a] := by
    intro i hi
    obtain ⟨m,e⟩ := List.mem_filter.mp hi
    rcases List.mem_append.mp (perm.mem_iff.mp m) with t|t
    · exact False.elim (miss i t (of_decide_eq_true e))
    · exact List.mem_singleton.mpr (anchor.2.1 x hx i t (of_decide_eq_true e))
  rw [contacts,List.countP_eq_length_filter]
  exact ((distinctVerts B).filter p).length_le_of_subset sub

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Balanced.budget (h : Balanced c g B L R (verts P) (verts Q))
    (ap : Apart P Q) (un : join P Q = outside B)
    (core : e c g B = cut c g L R) : e c g (whole 33) ≤ 175 := by
  obtain ⟨p,q,⟨a,ha⟩,⟨d,hd⟩⟩ := h.anchorsBoth
  have cost : ∀ i ∈ verts (outside B), contacts c i g (verts B) ≤ 1 := by
    intro i hi
    rw [←un] at hi
    rcases List.mem_append.mp ((verts_join ap).mem_iff.mp hi) with m|m
    · exact onePrice h.ap h.union (h.missL i m) ha m
    · exact onePrice (swapApart h.ap) ((swapJoin L R).trans h.union) (h.missR i m) hd m
  have bound : ∀ T : List (Vertex 33), (∀ i ∈ T, contacts c i g (verts B) ≤ 1) →
      (T.map (fun i => contacts c i g (verts B))).sum ≤ T.length := by
    intro T
    induction T with
    | nil => simp
    | cons i T ih =>
      intro t
      have a := ih (fun j hj => t j (List.mem_cons_of_mem _ hj))
      have b := t i (by simp)
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have cb := bound _ cost
  have sep : Apart (outside B) B := by simp [Apart,outside]
  rw [←cutSum c g sep,verts_length] at cb
  have sz := h.sz
  have big := h.big
  have st := exteriorStar h.avoid h.n sz (by omega) q h.clX h.clY
  rw [verts_length,verts_length] at sz
  rw [verts_length] at big p q
  have star := starCost ap p (by omega) st
  have lo := completeCap c g P
  have hi := completeCap c g Q
  have inter : e c g P + e c g Q ≤ 22 := by
    have cases : size P = 5 ∨ size P = 6 ∨ size P = 7 := by omega
    rcases cases with t|t|t <;> rw [t] at lo sz <;>
      have v : size Q = 9-size P := by omega
    all_goals rw [v,t] at hi; omega
  have outer := e_join c g ap
  rw [un] at outer
  have total := size_join ap
  rw [un,sz] at total
  have cap := cutBound c g h.ap
  rw [h.l,h.r] at cap
  rw [decompose c g B]
  by_cases large : 138 ≤ cut c g L R
  · have no : cut c g P Q = 0 := by
      rw [cutProduct c g ap]
      apply List.countP_eq_zero.mpr
      rintro ⟨i,j⟩ m t
      rw [List.mem_product] at m
      exact h.noCross large i m.1 j m.2 (of_decide_eq_true t)
    omega
  · omega

private noncomputable def misses (c : Coloring 33) (g : Color) (B L : Mask 33) : Mask 33 := by
  classical
  exact fun i => outside B i && decide (Miss c g i L)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem balancedOfMany (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (l : size L = 12) (r : size R = 12) (sz : size B = 24)
    (ap : Apart L R) (un : join L R = B)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (left : Same c g B L) (right : Same c g B R)
    (core : e c g B = cut c g L R) (many : 5 ≤ size (misses c g B L)) :
    e c g (whole 33) ≤ 175 := by
  classical
  let P := misses c g B L
  let Q : Mask 33 := fun i => outside B i && !decide (Miss c g i L)
  have sep : Apart P Q := by
    intro i hi
    simp [P,misses] at hi
    simp [Q,hi]
  have union : join P Q = outside B := by
    funext i
    by_cases t : Miss c g i L <;> simp [join,P,Q,misses,t]
  have labels : (verts (outside B)).Perm (verts P ++ verts Q) := union ▸ verts_join sep
  have nd := labels.nodup (distinctVerts _)
  have out : ∀ i ∈ verts P ++ verts Q, B i = false := by
    intro i hi
    simpa [outside] using labels.mem_iff.mpr hi
  have missL : ∀ i ∈ verts P, Miss c g i L := by
    intro i hi
    simp [P,misses] at hi
    exact hi.2
  have see : ∀ i ∈ verts Q, ¬ Miss c g i L := by
    intro i hi
    simp [Q] at hi
    exact hi.2
  have missR : ∀ i ∈ verts Q, Miss c g i R := fun i hi =>
    (single i (out _ (List.mem_append_right _ hi))).resolve_left (see _ hi)
  have count : (verts P).length + (verts Q).length = 9 := by
    have t := labels.length_eq
    rw [verts_length,List.length_append] at t
    have := outside_count B
    omega
  have big : 5 ≤ (verts P).length := by rw [verts_length]; exact many
  have ol : ∀ i ∈ verts P, i ∉ verts L := by
    intro i hi li
    have bi : B i = true := by rw [←un]; simp [join,mem_verts.mp li]
    exact Bool.false_ne_true ((out i (List.mem_append_left _ hi)).symm.trans bi)
  have or' : ∀ i ∈ verts P ++ verts Q, i ∉ verts R := by
    intro i hi ri
    have bi : B i = true := by rw [←un]; simp [join,mem_verts.mp ri]
    exact Bool.false_ne_true ((out i hi).symm.trans bi)
  have cl := missingClique avoid law fl l (distinctVerts P) ol big missL
  have other := secondClique avoid law fr r nd count or' missR right
    (fun i hi => out _ (List.mem_append_left _ hi)) cl big
  have h : Balanced c g B L R (verts P) (verts Q) := by
    refine ⟨avoid,law,l,r,un,ap,fr,nd,count,big,out,missL,missR,?_,cl,other,left,right⟩
    intro i hi
    have t := see i hi
    unfold Miss at t
    push Not at t
    exact t
  exact h.budget sep union core

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Setup.not24 (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≠ 24 := by
  classical
  intro sz
  obtain ⟨l,r⟩ := h.balanced avoid even opp left right sz
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have side := fun x hx => oneSide (x := x) avoid opp hx
  have de := h.dense
  by_cases large : 5 ≤ size (misses c g B L)
  · have cap := balancedOfMany avoid law h.fl h.fr l r sz h.ap h.union side left right
      h.el large
    omega
  have many : 5 ≤ size (misses c g B R) := by
    have sub : verts (outside B) ⊆ verts (misses c g B L) ++ verts (misses c g B R) := by
      intro i hi
      have oi : B i = false := by simpa [outside] using hi
      rcases side i oi with t|t <;> simp [outside,misses,oi,t]
    have t := (distinctVerts _).length_le_of_subset sub
    simp only [List.length_append,verts_length] at t
    have := outside_count B
    omega
  have cap := balancedOfMany avoid law h.fr h.fl r l sz (swapApart h.ap)
    ((swapJoin L R).trans h.union) (fun i hi => (side i hi).symm) right left
    (h.el.trans (swapCut c g L R).symm) many
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem even14OfAvoid (avoid : ¬ HasMonoCycle c 9) : Even14 c g :=
  evenOfAvoid (by decide : 4 ≤ 4) avoid

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Setup.strictRange (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≤ 23 := by
  have even : Even14 c g := even14OfAvoid avoid
  have le := (h.enhanced avoid even opp left right).1
  have ne := h.not24 avoid even opp left right
  omega

end Erdos556.Nine
end

-- EvenMid
section
namespace Erdos556.Mid
open Finset SimpleGraph Six Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem singles {s z m t : Nat} (h : s+z ≤ m) :
    s * min t z ≤ t * max t (m-t) := by
  by_cases lo : s ≤ t
  · exact Nat.mul_le_mul lo (by omega)
  by_cases hi : t ≤ z
  · rw [min_eq_left hi,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [min_eq_right (by omega)]
  have h' := Nat.mul_le_mul_left (t-z) (show t ≤ s by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h'
  have hh := Nat.mul_le_mul_left t (show s+z ≤ max t (m-t)+t by omega)
  rw [Nat.mul_add,Nat.mul_add] at hh
  rw [Nat.mul_comm s z]
  rw [Nat.mul_comm z t] at h'
  have hts := Nat.mul_le_mul_right s (show z ≤ t by omega)
  have ht := Nat.mul_le_mul_left t (show z ≤ t by omega)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem local_cost (a t b r z : Nat) (hr : 2 ≤ a → r = b) (hz : a = 1 → b ≤ r+z) :
    (t+1)*a ≤ a*(r+1) + (t+1)*(t-b) + t*(a-1-t) + (if a = 1 then min t z else 0) := by
  by_cases zero : a = 0
  · simp [zero]
  by_cases one : a = 1
  · have h := hz one
    have e : t-b ≤ (t+1)*(t-b) := by rw [Nat.succ_mul];omega
    rw [if_pos one,one,Nat.one_mul,Nat.mul_one]
    omega
  rw [if_neg one,hr (by omega)]
  have lo : (t+1)*a ≤ a*(b+1)+a*(t-b) := by
    rw [← Nat.mul_add,Nat.mul_comm (t+1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have y := Nat.mul_le_mul_right (t-b) (show a ≤ (t+1)+(a-1-t) by omega)
  rw [Nat.add_mul] at y
  have q := Nat.mul_le_mul_left (a-1-t) (show t-b ≤ t by omega)
  rw [Nat.mul_comm (a-1-t) t] at q
  omega

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C U : Finset V} {l t : Nat} {a : V → Nat}

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ordinary {c : Nat} (hc : ∀ x ∈ U, a x ≤ c) :
    (∑ x ∈ U, a x) ≤ #U + (c-1)*#(level U a 1) := by
  have e : (∑ x ∈ U, a x) ≤ ∑ x ∈ U, (1 + if 1 < a x then c-1 else 0) := by
    apply sum_le_sum
    intro x hx
    have := hc x hx
    split <;> omega
  rw [sum_add_distrib,← sum_filter] at e
  simpa [level,mul_comm] using e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem parameters (hl : 6 ≤ l) (he : l % 2 = 0) (ht : l/2 ≤ t+1)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ l+1) :
    ∃ b j, (b = 1 ∨ l/2 < b) ∧ b ≤ l ∧
      (if b = 1 then 0 else 1)+j = #(level U a 1) ∧
      (∑ x ∈ U, a x) ≤ raw l #U b j ∧ (∑ x ∈ U, (a x-1-t)) ≤ b-1-t := by
  by_cases ex : ∃ x ∈ U, l/2 < a x
  · obtain ⟨x,hx,dx⟩ := ex
    have ax := cap x hx
    have he' : a x ≠ 1 := by omega
    let c := min (l/2) (l+1-a x)
    let R := U.erase x
    have rest : ∀ y ∈ R, a y ≤ c := by
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have h := pair y hy x hx ne
      exact le_min (by omega) (by omega)
    have eq : level R a 1 = (level U a 1).erase x := by
      ext u
      simp [level,R]
      grind
    have hm : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    refine ⟨a x,#(level R a 1),Or.inr dx,ax,?_,?_,?_⟩
    · rw [eq,if_neg he',card_erase_of_mem hm]
      have := card_pos.mpr ⟨_,hm⟩
      omega
    · have h := ordinary rest
      have e := add_sum_erase U a hx
      have r : #R+1 = #U := card_erase_add_one hx
      change a x + (∑ y ∈ R, a y) = _ at e
      change _ ≤ #U+(c-1)*_+(a x-1)
      omega
    · have e := add_sum_erase U (fun y => a y-1-t) hx
      have z : ∑ y ∈ R, (a y-1-t) = 0 := sum_eq_zero fun y hy => by
        have h := (rest y hy).trans (min_le_left _ _)
        omega
      unfold R at z
      rw [z] at e
      omega
  · have lo : ∀ x ∈ U, a x ≤ l/2 := fun x hx => le_of_not_gt fun h => ex ⟨x,hx,h⟩
    refine ⟨1,#(level U a 1),Or.inl rfl,by omega,by simp,?_,?_⟩
    · simpa [raw,min_eq_left (show l/2 ≤ l by omega)] using ordinary lo
    · have z : ∑ x ∈ U, (a x-1-t) = 0 := sum_eq_zero fun x hx => by
        have := lo x hx
        omega
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem witness (hl : 6 ≤ l) (he : l % 2 = 0) (ht : l/2 ≤ t+1)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ l+1)
    (hb : Budget G U a l) :
    ∃ b j, Contact l #U (∑ x ∈ U, a x) (∑ x ∈ U, (t-d G U x)) b j t := by
  obtain ⟨b,j,hs,btop,eq,raw',exp⟩ := parameters hl he ht cap pair
  let H := level U a 1
  let Z := U.filter fun x => a x = 0
  let R := U.filter fun x => a x = 1
  let J := retained G a
  have card : #R + #Z ≤ #U - #H := by
    have s : R ∪ Z ⊆ U \ H := by
      intro y hy
      simp only [R,Z,mem_union,mem_filter] at hy
      simp only [mem_sdiff,H,level,mem_filter]
      rcases hy with h|h <;> exact ⟨h.1,fun e => by have := e.2;have := h.2;omega⟩
    have d' : Disjoint R Z := disjoint_left.mpr (fun x hx hy =>
      by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega)
    have e := card_le_card s
    rw [card_union_of_disjoint d',card_sdiff_of_subset (show H ⊆ U from filter_subset ..)] at e
    exact e
  have hr (x : V) (e : 2 ≤ a x) : d J U x = d G U x := by
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter]
    change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega⟩⟩
  have hz (x : V) (e : a x = 1) : d G U x ≤ d J U x + #Z := by
    have s : N G U x ⊆ N J U x ∪ Z := by
      intro y hy
      obtain ⟨yu,xy⟩ := mem_filter.mp hy
      by_cases h : a y = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨yu,h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨yu,xy,by omega⟩)
    exact (card_le_card s).trans (card_union_le ..)
  have h := sum_le_sum (s:=U) (fun x _ =>
    local_cost (a x) t (d G U x) (d J U x) #Z (hr x) (hz x))
  simp only [sum_add_distrib,← mul_sum] at h
  rw [← sum_filter,sum_const] at h
  change _ ≤ _ + #R * min t #Z at h
  refine ⟨b,j,hs,btop,eq.trans_le (card_le_card (filter_subset ..)),raw',?_⟩
  unfold toll
  rw [show #U-(if b=1 then 0 else 1)-j = #U-#H by rw [Nat.sub_sub,eq]]
  have ex' := Nat.mul_le_mul_left t exp
  have single := singles (t:=t) card
  change (∑ x ∈ U, a x * (d J U x+1)) ≤ l*#U at hb
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem peel_cost (p : Nat → Nat) (ih : ∀ T ⊆ U, edges G T ≤ p #T) (t : Nat) :
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, (t-d G U x)) ≤ p u + t*(#U-u) := by
  let X := U.filter fun x => d G U x < t
  have sub : X ⊆ U := filter_subset ..
  have c := EvenCore.peel G sub
  have e := ih _ (sdiff_subset (s:=U) (t:=X))
  have move : (∑ x ∈ X, (t-d G U x)) = ∑ x ∈ U, (t-d G U x) := by
    apply sum_subset sub
    intro x hx hx'
    have : ¬d G U x < t := fun h => hx' (mem_filter.mpr ⟨hx,h⟩)
    omega
  have z : (∑ x ∈ X, d G U x) + (∑ x ∈ U, (t-d G U x)) = t*#X := by
    rw [← move,← sum_add_distrib]
    have h : ∑ x ∈ X, (d G U x + (t-d G U x)) = ∑ _ ∈ X, t :=
      sum_congr rfl fun x hx => Nat.add_sub_of_le (mem_filter.mp hx).2.le
    rw [h,sum_const,mul_comm]
    rfl
  have ci := card_sdiff_add_card_eq_card sub
  refine ⟨#(U \ X),by omega,?_⟩
  rw [show #U - #(U \ X) = #X by omega]
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem no_six (hf : ¬ Occurs G S 6) : NoSix G S := by
  intro a ha b hb c hc e he f hf' g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  apply hf
  refine ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf'
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem deletion {code aux : Nat} (hl : 6 ≤ l) (he : l % 2 = 0)
    (cycle : Occurs G S l) (avoid : ¬ Occurs G S (l+2))
    (ih : ∀ T ⊂ S, edges G T ≤ lookup code #T)
    (check : opt code aux #S l = true) :
    edges G S ≤ lookup code #S := by
  obtain ⟨f,inj,mem,adj⟩ := cycle
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have hC : #C = l := by simp [C,card_image_of_injective _ inj]
  have ring : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
  let U := S \ C
  have hu : #U = #S-l := by unfold U;rw [card_sdiff_of_subset sub,hC]
  have us : U ⊂ S := by
    have := card_le_card sub
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro eq;rw [eq] at hu;omega
  have ind : ∀ T ⊆ U, edges G T ≤ lookup code #T := fun _ h =>
    ih _ (Finset.ssubset_of_subset_of_ssubset h us)
  have cap : ∀ x ∈ U, d G C x ≤ l := fun x _ =>
    (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
  have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, d G C x := by
    have e := split_edges G sub
    have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [e,r]
  have ec := bound_edges G C
  rw [hC] at ec
  apply opt_sound check
  dsimp only
  rw [← hu]
  by_cases lo : edges G C ≤ pairs l - (l-4)
  · right;right
    intro t ht
    obtain ⟨u,hu',eh⟩ := peel_cost G _ ind t
    have pair := pair_cap G (by omega) hC sub ring avoid
    have budget := EvenCore.charge G (by omega) he hC sub ring avoid
    obtain ⟨b,j,cont⟩ := witness G hl he ht cap pair budget
    refine ⟨u,hu',_,_,b,j,cont,?_⟩
    omega
  rcases near_delete G ind (near_shape G S C hl sub hC avoid (by omega)) cap with e|⟨u,h,e⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨u,h,by omega⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem graph_bound {n upper code aux : Nat} (hn : 14 ≤ n) (he : n % 2=0)
    (hu : n ≤ upper) (cert : certificate upper code aux = true)
    (hs : #S ≤ 4*upper-3) (free : ¬ Occurs G S n) :
    edges G S ≤ lookup code #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := extract cert hs
    simp only [row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨small,opts⟩
    · exact (bound_edges G S).trans h
    by_cases h6 : Occurs G S 6
    · obtain ⟨l,hl,hln,he',cycle,avoid⟩ :=
        two_step_gap (Occurs G S) (by omega : 6 < n) (by omega) h6 free
      have len : l ≤ #S := by
        obtain ⟨f,inj,mem,_⟩ := cycle
        have s : univ.image f ⊆ S := by
          intro x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact mem i
        simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card s
      have opt' := extract opts (show l/2 ≤ upper/2 by omega)
      rw [if_pos (by omega),show 2*(l/2)=l by omega] at opt'
      refine deletion G hl he' cycle avoid ?_ opt'
      intro T ht
      refine ih T ht ((card_le_card ht.subset).trans hs) ?_
      rintro ⟨v,vi,vm,va⟩
      exact free ⟨v,vi,fun i => ht.subset (vm i),va⟩
    · exact base_sound small (six_quadratic G (no_six G h6))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_mid (n : Nat) (hn : 14 ≤ n) (hi : n ≤ 48) (he : n % 2 = 0) :
    RamseyCycle n (4*n-3) := by
  obtain ⟨N,code,aux,hu,cert,dense⟩ := finite_cases n hn hi he
  intro c
  have h : 3 * lookup code (4*n-3) < (4*n-3).choose 2 := by
    rw [Nat.choose_two_right]
    exact dense
  obtain ⟨k,hk⟩ := exists_colour_above c h
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex (4*n-3))) = 4*n-3 := by simp
  have b := graph_bound g hn he hu cert (by rw [card];omega) f
  have eq (v : Vertex (4*n-3)) : d g univ v = g.degree v := by
    simp [d,Six.N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change lookup code (4*n-3) < g.edgeFinset.card at hk
  rw [card] at b
  omega

end Erdos556.Mid
end

-- EightFinish
section
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

def cap8 (n : ℕ) : ℕ :=
  ([0,0,1,3,6,10,15,21,22,24,27,31,36,43,49,51,54,60,65,71,78,84,88,94,101,107,
    115,122,128,135] : List ℕ)[n]?.getD 0

def small (m : ℕ) : Bool :=
  if m < 8 then decide (pairs m ≤ cap8 m)
  else
    let t := cap8 m + 1
    let u := m-6
    decide (4*m*t + 2*(m-1)*m*m < 4*t*t ∧
      15+cap8 (u-1)+6+u ≤ cap8 m+1) &&
      allTo (fun j => decide (15+cap8 j+2*u ≤ cap8 m+j)) u

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem small_ok : allTo small 29 = true := by decide +kernel

def test (m u h v t c : ℕ) : Bool :=
  let A := u+h+v+t
  let E := cap8 (m+6)+1-A-c
  let z := m-u
  let B := cap8 z+z*(u-h)
  let L := E-cap8 (m-h)
  let L' := E-cap8 (m-v)
  let L'' := E-cap8 (m-min t 1)
  decide (cap8 m < E) ||
    decide (cap8 (m-v)+m < E) ||
    decide (12 ≤ c ∧ cap8 (m-h)+m < E) ||
    decide (13 ≤ c ∧ cap8 (m-h)+z < E) ||
    decide (6*m < A+L+L'+L''+max L (2*E-(2*B+z*h)))

def lane (m u h v t : ℕ) : Bool :=
  decide ((2 ≤ t ∧ 1 < v) ∨ (3 ≤ t ∧ 1 < h) ∨ (v = 0 ∧ 0 < t)) ||
    (test m u h v t 11 && test m u h v t 12 && test m u h v t 13)

def run (m : ℕ) : Bool :=
  if m < 2 then true else allTo (fun u => allTo (fun h =>
    decide (cap8 m + u + h + h + 3 + 13 ≤ cap8 (m+6)) ||
    allTo (fun v => allTo (lane m u h v) 3) h) u) m

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_0 : run 0 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_1 : run 1 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_2 : run 2 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_3 : run 3 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_4 : run 4 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_5 : run 5 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_6 : run 6 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_7 : run 7 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_8 : run 8 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_9 : run 9 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_10 : run 10 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_11 : run 11 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_12 : run 12 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_13 : run 13 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_14 : run 14 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_15 : run 15 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_16 : run 16 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_17 : run 17 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_18 : run 18 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_19 : run 19 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_20 : run 20 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_21 : run 21 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_22 : run 22 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem check_23 : run 23 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem run_ok : allTo run 23 = true := by
  rw [allTo, check_23, Bool.true_and]
  rw [allTo, check_22, Bool.true_and]
  rw [allTo, check_21, Bool.true_and]
  rw [allTo, check_20, Bool.true_and]
  rw [allTo, check_19, Bool.true_and]
  rw [allTo, check_18, Bool.true_and]
  rw [allTo, check_17, Bool.true_and]
  rw [allTo, check_16, Bool.true_and]
  rw [allTo, check_15, Bool.true_and]
  rw [allTo, check_14, Bool.true_and]
  rw [allTo, check_13, Bool.true_and]
  rw [allTo, check_12, Bool.true_and]
  rw [allTo, check_11, Bool.true_and]
  rw [allTo, check_10, Bool.true_and]
  rw [allTo, check_9, Bool.true_and]
  rw [allTo, check_8, Bool.true_and]
  rw [allTo, check_7, Bool.true_and]
  rw [allTo, check_6, Bool.true_and]
  rw [allTo, check_5, Bool.true_and]
  rw [allTo, check_4, Bool.true_and]
  rw [allTo, check_3, Bool.true_and]
  rw [allTo, check_2, Bool.true_and]
  rw [allTo, check_1, Bool.true_and]
  exact check_0

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem step {m u h v t c E L R T F : ℕ} (lo : 2 ≤ m) (hi : m ≤ 23)
    (hu : u ≤ m) (hh : h ≤ u) (hv : v ≤ h) (ht : t ≤ 3)
    (tv : 2 ≤ t → v ≤ 1) (th : 3 ≤ t → h ≤ 1) (tz : v = 0 → t = 0)
    (smallC : c ≤ 13)
    (ext : E ≤ cap8 m)
    (one : E ≤ cap8 (m-v)+m)
    (two : 12 ≤ c → E ≤ cap8 (m-h)+m)
    (three : 13 ≤ c → E ≤ cap8 (m-h)+(m-u))
    (load : R ≤ L)
    (twice : 2*E ≤ L + 2*(cap8 (m-u)+(m-u)*(u-h)) + (m-u)*h)
    (l1 : E ≤ R + cap8 (m-h)) (l2 : E ≤ T + cap8 (m-v))
    (l3 : E ≤ F + cap8 (m-min t 1))
    (budget : u+h+v+t + L+R+T+F ≤ 6*m) :
    E + (u+h+v+t) + c ≤ cap8 (m+6) := by
  have g := extract run_ok hi
  rw [run,if_neg (by omega)] at g
  have a := extract g hu
  have a := extract a hh
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  rcases a with a|a
  · omega
  have b := extract a hv
  have b := extract b ht
  simp only [lane,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with b|⟨⟨p,q⟩,r⟩
  · omega
  let C := max c 11
  have check : test m u h v t C = true := by
    rcases (show C = 11 ∨ C = 12 ∨ C = 13 by unfold C; omega) with z|z|z
    · rwa [z]
    · rwa [z]
    · rwa [z]
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at check
  unfold C at check
  omega

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C U : Finset V} {a : V → ℕ}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noC6 (size : 8 ≤ #S) (bound : #S ≤ 29) (h : ¬ Occurs G S 6) :
    edges G S ≤ cap8 #S := by
  have s := extract small_ok bound
  rw [small,if_neg (by omega)] at s
  simp only [Bool.and_eq_true,decide_eq_true_eq] at s
  have lt := s.1.1
  have nf : NoSix G S := by
    intro a ha b hb c hc d hd e he f hf nd ab bc cd de ef fa
    let p : Fin 6 → V := [a,b,c,d,e,f].get
    apply h
    refine ⟨p,List.nodup_iff_injective_get.mp nd,?_,?_⟩
    · simp only [Fin.forall_fin_succ]
      exact ⟨ha,hb,hc,hd,he,hf,fun i => Fin.elim0 i⟩
    · simp only [Fin.forall_fin_succ]
      exact ⟨ab,bc,cd,de,ef,fa,fun i => Fin.elim0 i⟩
  have he := six_quadratic G nf
  by_contra! big
  let k := cap8 #S + 1
  have u : k ≤ edges G S := big
  change 4*#S*k+2*(#S-1)*#S*#S < 4*k*k at lt
  have z : 4*#S < 4*k := Nat.lt_of_mul_lt_mul_right (show 4*#S*k < 4*k*k by omega)
  have z' := Nat.mul_le_mul_right (edges G S-k) z.le
  rw [Nat.mul_sub,Nat.mul_sub] at z'
  have aa := Nat.mul_le_mul_left (4*#S) u
  have bb := Nat.mul_le_mul_left (4*k) u
  have cc := Nat.mul_le_mul_right (edges G S) (Nat.mul_le_mul_left 4 u)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem step_graph (lo : 2 ≤ #U) (hi : #U ≤ 23) (c : ℕ) (smallC : c ≤ 13)
    (cap : ∀ x ∈ U, a x ≤ 6)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ 7)
    (budget : Budget G U a 6) (ih : ∀ T ⊆ U, edges G T ≤ cap8 #T)
    (one : edges G U ≤ cap8 (#U - #(level U a 2))+#U)
    (two : 12 ≤ c → edges G U ≤ cap8 (#U - #(level U a 1))+#U)
    (three : 13 ≤ c → edges G U ≤ cap8 (#U-#(level U a 1)) + (#U-#(level U a 0))) :
    edges G U + (∑ x ∈ U, a x) + c ≤ cap8 (#U+6) := by
  let H := fun i => #(level U a i)
  let L := charge G U a
  have hu : H 0 ≤ #U := card_le_card (filter_subset ..)
  have hh (i : ℕ) : H (i+1) ≤ H i := card_le_card (levelSub (Nat.le_succ i))
  have uniq (i j : ℕ) (ij : 6 ≤ i+j) (nz : 0 < H i) : H j ≤ 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp nz
    obtain ⟨xu,ax⟩ := mem_filter.mp hx
    have ss : level U a j ⊆ {x} := by
      intro y hy
      obtain ⟨yu,ay⟩ := mem_filter.mp hy
      apply mem_singleton.mpr
      by_contra xy
      have := pair y yu x xu xy
      omega
    exact (card_le_card ss).trans (by simp)
  have u3 : H 3 ≤ 1 := by
    by_cases nz : 0 < H 3
    · exact uniq 3 3 (by decide) nz
    · omega
  let t := H 3+H 4+H 5
  have fmt : (∑ x ∈ U, a x) = H 0 + H 1 + H 2 + t := by
    rw [level_area (by decide : 1 ≤ 6) cap]
    change H 0 + (((((0+H 1)+H 2)+H 3)+H 4)+H 5) = _
    unfold t; omega
  have d3 : H 4 ≤ H 3 := hh 3
  have d4 : H 5 ≤ H 4 := hh 4
  have ht : t ≤ 3 := by unfold t;omega
  have tv (h : 2 ≤ t) : H 2 ≤ 1 := uniq 4 2 (by decide) (by unfold t at h;omega)
  have th (h : 3 ≤ t) : H 1 ≤ 1 := uniq 5 1 (by decide) (by unfold t at h;omega)
  have tz (h : H 2 = 0) : t = 0 := by have : H 3 ≤ H 2 := hh 2;unfold t;omega
  have tt : min t 1 = H 3 := by unfold t;omega
  have load : L 1 ≤ L 0 := sum_le_sum_of_subset (levelSub (by decide : 0 ≤ 1))
  have twice := (low_charge G ih a).2
  change 2*edges G U ≤ L 0 + 2*(cap8 (#U-H 0)+(#U-H 0)*(#U-(#U-H 0)-H 1)) +
    (#U-H 0)*H 1 at twice
  rw [show #U-(#U-H 0) = H 0 by omega] at twice
  have levels (i : ℕ) (hi : 1 ≤ i) : edges G U ≤ L i + cap8 (#U-H i) :=
    high_charge G ih i hi
  have bd : H 0+H 1+H 2+t + L 0+L 1+L 2+L 3 ≤ 6*#U := by
    unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) (by decide : 1 ≤ 6) cap,fmt] at budget
    change L 0 + (((((0+L 1)+L 2)+L 3)+L 4)+L 5) + _ ≤ 6*#U at budget
    omega
  rw [fmt]
  exact step lo hi hu (hh 0) (hh 1) ht tv th tz smallC (ih U (Subset.refl _))
    one two three load twice (levels 1 le_rfl) (levels 2 (by decide))
    (by rw [tt]; exact levels 3 (by decide)) bd

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bval (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by by_cases hp : p <;> simp [hp]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cert4 : ∀ (ac ad ae af bc bd be bf cd ce cf de df ef : Bool),
    11 ≤ ac.toNat + ad.toNat + ae.toNat + af.toNat + bc.toNat + bd.toNat + be.toNat + bf.toNat + cd.toNat + ce.toNat + cf.toNat + de.toNat + df.toNat + ef.toNat →
    (ac = true ∧ cd = true ∧ de = true ∧ be = true) ∨
    (ad = true ∧ df = true ∧ cf = true ∧ bc = true) ∨
    (ac = true ∧ ce = true ∧ ef = true ∧ bf = true) ∨
    (ae = true ∧ ce = true ∧ cd = true ∧ bd = true) ∨
    (af = true ∧ ef = true ∧ de = true ∧ bd = true) ∨
    (ae = true ∧ ce = true ∧ cf = true ∧ bf = true) ∨
    (ac = true ∧ cd = true ∧ df = true ∧ bf = true) ∨
    (ad = true ∧ de = true ∧ ce = true ∧ bc = true) ∨
    (ac = true ∧ cf = true ∧ ef = true ∧ be = true) := by decide +kernel
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cert5 : ∀ (ac ad ae af bc bd be bf cd ce cf de df ef : Bool),
    12 ≤ ac.toNat + ad.toNat + ae.toNat + af.toNat + bc.toNat + bd.toNat + be.toNat + bf.toNat + cd.toNat + ce.toNat + cf.toNat + de.toNat + df.toNat + ef.toNat →
    (ac = true ∧ cd = true ∧ de = true ∧ ef = true ∧ bf = true) ∨
    (ad = true ∧ df = true ∧ cf = true ∧ ce = true ∧ be = true) ∨
    (ae = true ∧ de = true ∧ df = true ∧ cf = true ∧ bc = true) ∨
    (af = true ∧ ef = true ∧ ce = true ∧ cd = true ∧ bd = true) ∨
    (ac = true ∧ ce = true ∧ de = true ∧ df = true ∧ bf = true) ∨
    (ad = true ∧ de = true ∧ ce = true ∧ cf = true ∧ bf = true) ∨
    (ac = true ∧ cd = true ∧ df = true ∧ ef = true ∧ be = true) := by decide +kernel

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V}
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sixForm (hc : #C = 6) {a b : V} (ca : a ∈ C) (cb : b ∈ C)
    (ab : a ≠ b) :
    ∃ c d e f : V, [a,b,c,d,e,f].Nodup ∧ C = {a,b,c,d,e,f} ∧
      edges G C ≤ 1 + ((if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) + (if G.Adj a e then 1 else 0) + (if G.Adj a f then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) + (if G.Adj b e then 1 else 0) + (if G.Adj b f then 1 else 0) + (if G.Adj c d then 1 else 0) + (if G.Adj c e then 1 else 0) + (if G.Adj c f then 1 else 0) + (if G.Adj d e then 1 else 0) + (if G.Adj d f then 1 else 0) + (if G.Adj e f then 1 else 0)) := by
  have h' : b ∈ C.erase a := mem_erase.mpr ⟨ab.symm,cb⟩
  have rem : #((C.erase a).erase b) = 4 := by
    rw [card_erase_of_mem h',card_erase_of_mem ca,hc]
  obtain ⟨c,d,e,f,cd,ce,cf,de,df,ef,eq⟩ := card_eq_four.mp rem
  have hn : a ∉ ({c,d,e,f} : Finset V) := by rw [← eq];simp
  have hm : b ∉ ({c,d,e,f} : Finset V) := by rw [← eq];simp
  have form : C = {a,b,c,d,e,f} := by rw [← eq,insert_erase h',insert_erase ca]
  refine ⟨c,d,e,f,by simp at hn hm ⊢;grind,form,?_⟩
  have hand' := hand G C
  rw [form] at hand' ⊢
  simp only [mem_insert,mem_singleton,not_or] at hn hm
  obtain ⟨ac,ad,ae,af⟩ := hn
  obtain ⟨bc,bd,be,bf⟩ := hm
  simp [-Finset.sum_boole,Six.d,N,card_filter,ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,
    G.adj_comm b a,G.adj_comm c a,G.adj_comm d a,G.adj_comm e a,G.adj_comm f a,G.adj_comm c b,G.adj_comm d b,G.adj_comm e b,G.adj_comm f b,G.adj_comm d c,G.adj_comm e c,G.adj_comm f c,G.adj_comm e d,G.adj_comm f d,G.adj_comm f e] at hand'
  have z : (if G.Adj a b then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem path4 (hc : #C = 6) (dense : 12 ≤ edges G C)
    {a b : V} (ca : a ∈ C) (cb : b ∈ C) (ab : a ≠ b) :
    ∃ u q r : V, u ∈ C ∧ q ∈ C ∧ r ∈ C ∧
      [a,u,q,r,b].Nodup ∧ G.Adj a u ∧ G.Adj u q ∧ G.Adj q r ∧ G.Adj r b := by
  obtain ⟨c,d,e,f,nd,eq,bound⟩ := sixForm G hc ca cb ab
  have z := cert4 (decide (G.Adj a c)) (decide (G.Adj a d)) (decide (G.Adj a e)) (decide (G.Adj a f)) (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj b e)) (decide (G.Adj b f)) (decide (G.Adj c d)) (decide (G.Adj c e)) (decide (G.Adj c f)) (decide (G.Adj d e)) (decide (G.Adj d f)) (decide (G.Adj e f))
  simp only [decide_eq_true_eq, bval] at z
  specialize z (by omega)
  simp at nd
  rcases z with
      ⟨ac,cd,de,be⟩
    | ⟨ad,df,cf,bc⟩
    | ⟨ac,ce,ef,bf⟩
    | ⟨ae,ce,cd,bd⟩
    | ⟨af,ef,de,bd⟩
    | ⟨ae,ce,cf,bf⟩
    | ⟨ac,cd,df,bf⟩
    | ⟨ad,de,ce,bc⟩
    | ⟨ac,cf,ef,be⟩
  · exact ⟨c,d,e,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,de,be.symm⟩
  · exact ⟨d,f,c,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,df,cf.symm,bc.symm⟩
  · exact ⟨c,e,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,ce,ef,bf.symm⟩
  · exact ⟨e,c,d,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,ce.symm,cd,bd.symm⟩
  · exact ⟨f,e,d,by simp [eq],by simp [eq],by simp [eq],by simp;grind,af,ef.symm,de.symm,bd.symm⟩
  · exact ⟨e,c,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,ce.symm,cf,bf.symm⟩
  · exact ⟨c,d,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,df,bf.symm⟩
  · exact ⟨d,e,c,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,de,ce.symm,bc.symm⟩
  · exact ⟨c,f,e,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cf,ef.symm,be.symm⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem path5 (hc : #C = 6) (dense : 13 ≤ edges G C)
    {a b : V} (ca : a ∈ C) (cb : b ∈ C) (ab : a ≠ b) :
    ∃ u q r t : V, u ∈ C ∧ q ∈ C ∧ r ∈ C ∧ t ∈ C ∧
      [a,u,q,r,t,b].Nodup ∧ G.Adj a u ∧ G.Adj u q ∧ G.Adj q r ∧ G.Adj r t ∧ G.Adj t b := by
  obtain ⟨c,d,e,f,nd,eq,bound⟩ := sixForm G hc ca cb ab
  have z := cert5 (decide (G.Adj a c)) (decide (G.Adj a d)) (decide (G.Adj a e)) (decide (G.Adj a f)) (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj b e)) (decide (G.Adj b f)) (decide (G.Adj c d)) (decide (G.Adj c e)) (decide (G.Adj c f)) (decide (G.Adj d e)) (decide (G.Adj d f)) (decide (G.Adj e f))
  simp only [decide_eq_true_eq, bval] at z
  specialize z (by omega)
  simp at nd
  rcases z with
      ⟨ac,cd,de,ef,bf⟩
    | ⟨ad,df,cf,ce,be⟩
    | ⟨ae,de,df,cf,bc⟩
    | ⟨af,ef,ce,cd,bd⟩
    | ⟨ac,ce,de,df,bf⟩
    | ⟨ad,de,ce,cf,bf⟩
    | ⟨ac,cd,df,ef,be⟩
  · exact ⟨c,d,e,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,de,ef,bf.symm⟩
  · exact ⟨d,f,c,e,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,df,cf.symm,ce,be.symm⟩
  · exact ⟨e,d,f,c,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,de.symm,df,cf.symm,bc.symm⟩
  · exact ⟨f,e,c,d,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,af,ef.symm,ce.symm,cd,bd.symm⟩
  · exact ⟨c,e,d,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,ce,de.symm,df,bf.symm⟩
  · exact ⟨d,e,c,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,de,ce.symm,cf,bf.symm⟩
  · exact ⟨c,d,f,e,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,df,ef.symm,be.symm⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem witness {a b c d e f g h : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S)
    (nd : [a,b,c,d,e,f,g,h].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (gh : G.Adj g h) (ha' : G.Adj h a) : Occurs G S 8 := by
  let p : Fin 8 → V := [a,b,c,d,e,f,g,h].get
  refine ⟨p,List.nodup_iff_injective_get.mp nd,?_,?_⟩
  · simp only [Fin.forall_fin_succ]
    exact ⟨ha,hb,hc,hd,he,hf,hg,hh,fun i => Fin.elim0 i⟩
  · simp only [Fin.forall_fin_succ]
    exact ⟨ab,bc,cd,de,ef,fg,gh,ha',fun i => Fin.elim0 i⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem disjoint12 (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 12 ≤ edges G C) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    (dx : 1 < d G C x) (dy : 1 < d G C y) : False := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨r,t,u,hr,ht,hu,nd,ar,rt,tu,ub⟩ := path4 G hc dense ca cb ab
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zn⟩ := mem_sdiff.mp hz
  have nx := xz.ne
  have ny := yz.ne
  apply free
  apply witness G (sub ca) (sub hr) (sub ht) (sub hu) (sub cb) ys zs xs _
    ar rt tu ub yb.symm yz xz.symm xa
  simp at nd ⊢
  grind (splits := 60)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem zero13 (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 13 ≤ edges G C) {x y : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (adj : G.Adj x y)
    (dx : 1 < d G C x) : d G C y = 0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne : 0 < #(N G C y))
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨r,t,u,w,hr,ht,hu,hw,nd,ar,rt,tu,uw,wb⟩ := path5 G hc dense ca cb ab
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have xy := adj.ne
  apply free
  apply witness G (sub ca) (sub hr) (sub ht) (sub hu) (sub hw) (sub cb) ys xs _
    ar rt tu uw wb yb.symm adj.symm xa
  simp at nd ⊢
  grind (splits := 60)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem edge_cap (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 12 ≤ edges G C) :
    let U := S \ C
    let H := level U (d G C) 1
    edges G U ≤ edges G (U \ H) + #U ∧
    (13 ≤ edges G C → edges G U ≤ edges G (U \ H) + (#U - #(level U (d G C) 0))) := by
  let U := S \ C
  let H := level U (d G C) 1
  let P := level U (d G C) 0
  have hs : H ⊆ U := filter_subset _ _
  have ps : P ⊆ U := filter_subset _ _
  have one (z : V) (hz : z ∈ U) : d G H z ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,zx⟩ := mem_filter.mp hx
    obtain ⟨yt,zy⟩ := mem_filter.mp hy
    by_contra xy
    exact disjoint12 G hc sub free dense (hs xt) (hs yt) hz xy zx.symm zy.symm
      (mem_filter.mp xt).2 (mem_filter.mp yt).2
  have t : edges G U ≤ edges G (U \ H) + ∑ y ∈ U, d G H y := by
    have eq : (∑ x ∈ H, d G U x) = ∑ z ∈ U, d G H z := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G H U (fun _ => 1)
    have e := split_edges G hs
    rw [sum_congr rfl (fun x _ => split_d G hs x),sum_add_distrib,hand] at eq
    omega
  constructor
  · exact t.trans (Nat.add_le_add_left (le_trans (sum_le_sum one) (by simp [U])) _)
  intro den
  apply t.trans
  apply Nat.add_le_add_left
  have zero : ∑ y ∈ P, d G H y = 0 := by
    refine sum_eq_zero fun y hy => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro x hx
    obtain ⟨xt,yx⟩ := mem_filter.mp hx
    have := zero13 G hc sub free den (hs xt) (ps hy) yx.symm (mem_filter.mp xt).2
    exact (Nat.ne_of_lt (mem_filter.mp hy).2) this.symm
  rw [← sum_sdiff ps,zero,Nat.add_zero]
  exact le_trans (sum_le_sum (fun z hz => one z (mem_sdiff.mp hz).1))
    (by simp only [sum_const_nat,Nat.mul_one,card_sdiff_of_subset ps]; exact le_rfl)
end Erdos556.Eight

namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (size : #S ≤ 29) (free : ¬ Occurs G S 8) : edges G S ≤ cap8 #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have sm := extract small_ok size
    by_cases little : #S < 8
    · rw [small,if_pos little] at sm
      exact (bound_edges G S).trans (of_decide_eq_true sm)
    by_cases cy : Occurs G S 6
    case neg => exact noC6 G (by omega) size cy
    obtain ⟨f,fi,fm,fe⟩ := cy
    let C := univ.image f
    have sub : C ⊆ S := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact fm i
    have hc : #C = 6 := by simp [C,card_image_of_injective _ fi]
    have cycle : Occurs G C 6 :=
      ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i), fe⟩
    let U := S \ C
    let a := d G C
    have eq : #U = #S-6 := by unfold U;rw [card_sdiff_of_subset sub,hc]
    have us : U ⊆ S := sdiff_subset
    have smallU : #U < #S := by omega
    have ext : ∀ T ⊆ U, edges G T ≤ cap8 #T := by
      intro T hs
      have sz := (card_le_card hs).trans_lt smallU
      refine ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hs.trans us,fun h => by rw [h] at sz;omega⟩)
        (by omega) ?_
      rintro ⟨w,wi,wm,we⟩
      exact free ⟨w,wi,fun i => us (hs (wm i)),we⟩
    have er (i : ℕ) : edges G (U \ level U a i) ≤ cap8 (#U-#(level U a i)) := by
      have ls : level U a i ⊆ U := filter_subset _ _
      rw [← card_sdiff_of_subset ls]
      exact ext _ sdiff_subset
    have edgeeq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have r : (∑ x ∈ C, d G U x) = ∑ y ∈ U, a y := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [split_edges G sub,r]
    have cap : ∀ x ∈ U, a x ≤ 6 :=
      fun x _ => (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hc.le
    by_cases hi : 13 < edges G C
    · have dense : pairs 6 - (6-4) < edges G C := hi
      have shape := near_shape G S C (by decide) sub hc free dense
      have ec := bound_edges G C
      rw [hc,show pairs 6 = 15 by decide] at ec
      rw [small,if_neg little] at sm
      simp only [Bool.and_eq_true,decide_eq_true_eq] at sm
      rw [← eq] at sm
      unfold a at edgeeq
      rcases near_delete G ext shape cap with h|⟨u,h',h⟩
      · have := sm.1.2;omega
      · have := of_decide_eq_true (extract sm.2 h');omega
    have triple : edges G U ≤ cap8 (#U - #(level U a 2)) + #U :=
      le_trans (triple_bound G hc sub cycle free) (Nat.add_le_add_right (er 2) _)
    have two (den : 12 ≤ edges G C) : edges G U ≤ cap8 (#U - #(level U a 1)) + #U :=
      le_trans (edge_cap G hc sub free den).1 (Nat.add_le_add_right (er 1) _)
    have three (den : 13 ≤ edges G C) :
        edges G U ≤ cap8 (#U - #(level U a 1)) + (#U-#(level U a 0)) :=
      le_trans ((edge_cap G hc sub free (by omega)).2 den) (Nat.add_le_add_right (er 1) _)
    have cost := step_graph G (U:=U) (a:=a) (by omega) (by omega) (edges G C)
      (by omega) cap (pair_cap G (by decide) hc sub cycle free)
      (EvenCore.charge G (by decide) (by decide) hc sub cycle free) ext triple two three
    rw [show #U+6 = #S by omega] at cost
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_eight : RamseyCycle 8 29 := by
  apply ramsey_of_upper (p:=cap8) (by decide) (by decide)
  intro c k S _ free
  exact upper (c.colourGraph k) S (by simpa using card_le_univ S) free

end Erdos556.Eight
end

-- OddPaths
section
namespace Erdos556.OddPaths

open SimpleGraph Finset Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {D : Finset V} {x y : V} {q : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem circular (hn : 2 ≤ #D) (hd : ∀ u ∈ D, #D ≤ 2 * d G D u) :
    Occurs G D #D := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #D by omega)
  have loose : Loose G D D #D := by
    refine loose_of_prefix G [u] (by simp) (by simp) (by simp) hu hu ?_ rfl
    ext z; simp; grind
  by_cases long : 3 ≤ #D
  · refine close_loose G rfl (Subset.refl _) ?_ long loose
    intro a ha b hb _ _
    have h := hd a ha
    have h' := hd b hb
    exact Or.inl (by omega)
  obtain ⟨f,fi,fm,_⟩ := loose
  refine ⟨f,fi,fm,?_⟩
  intro i
  have h := hd (f i) (fm i)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(N G D (f i)) by change 0 < d G D (f i); omega)
  obtain ⟨vm,av⟩ := mem_filter.mp hv
  have ne : f i ≠ f (next i) := fun e => next_ne_self hn i (fi e).symm
  have eq : D = {f i,f (next i)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (fm i) (singleton_subset_iff.mpr (fm _))) ?_
    rw [card_pair ne]
    omega
  rw [eq] at vm
  have := (mem_insert.mp vm).resolve_left av.ne.symm
  rw [← mem_singleton.mp this]
  exact av

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem hit [NeZero q] (hc : #D = q)
    {f : Fin q → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ D)
    (high : q < d G D x + d G D y) (r : Nat) :
    ∃ i, G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r)) := by
  by_contra no
  have h : (∑ i : Fin q, ((if G.Adj x (f (i + Fin.ofNat q 0)) then 1 else 0) +
      (if G.Adj y (f (i + Fin.ofNat q r)) then 1 else 0))) ≤ ∑ _ : Fin q, 1 := by
    refine sum_le_sum fun i _ => ?_
    have nn : ¬(G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r))) := fun e => no ⟨i,e⟩
    simp only [Fin.ofNat_zero,add_zero]
    split_ifs <;> first | decide | exact False.elim (nn (by constructor <;> assumption))
  rw [sum_add_distrib,← EvenCore.row G hc fi fm x 0,← EvenCore.row G hc fi fm y r] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem drop_degree (x : V) (z : V) :
    d G D x ≤ d G (D.erase z) x + 1 := by
  have sub : N G D x ⊆ insert z (N G (D.erase z) x) := by
    intro w hw
    obtain ⟨wd,xw⟩ := mem_filter.mp hw
    by_cases e : w = z
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨e,wd⟩,xw⟩))
  exact (card_le_card sub).trans (card_insert_le ..)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem own_drop (x : V) : d G (D.erase x) x = d G D x := by
  unfold d
  congr 1
  ext w
  simp only [N,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem williamson (δ : ∀ u ∈ D, #D + 2 ≤ 2 * d G D u) (hx : x ∈ D) (hy : y ∈ D)
    (ne : x ≠ y) (lo : 3 ≤ q) (hi : q ≤ #D) :
    ∃ f : Fin q → V, Function.Injective f ∧ (∀ i, f i ∈ D) ∧
      f ⟨0,by omega⟩ = x ∧ f ⟨q-1,by omega⟩ = y ∧
      ∀ i j : Fin q, i.val + 1 = j.val → G.Adj (f i) (f j) := by
  let C := (D.erase x).erase y
  have cx : x ∉ C := by simp [C]
  have cy : y ∉ C := by simp [C]
  have cd : C ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have sy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have cs : #C + 2 = #D := by
    unfold C;rw [card_erase_of_mem sy,card_erase_of_mem hx];omega
  have low : 2 ≤ #C := by
    have h := δ x hx
    have u : d G D x ≤ #(D.erase x) := by rw [← own_drop G x]; exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hx] at u
    omega
  have hd : ∀ u ∈ C, #C ≤ 2 * d G C u := by
    intro u hu
    have a := δ u (cd hu)
    have b := drop_degree G (D:=D) u x
    have e := drop_degree G (D:=D.erase x) u y
    unfold C at cs ⊢; omega
  have many : #C < d G C x + d G C y := by
    have a := δ x hx
    have b := δ y hy
    have e := drop_degree G (D:=D.erase x) x y
    rw [own_drop G x] at e
    have f := drop_degree G (D:=D) y x
    unfold C at cs ⊢; rw [own_drop G y]
    omega
  have : NeZero #C := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := circular G low hd
  obtain ⟨i,ix,iy⟩ := hit G rfl vi vm many (q-3)
  let r := fun j : Nat => v (i + Fin.ofNat #C j)
  let w := fun j : Nat => if j = 0 then x else if j = q-1 then y else r (j-1)
  have outx (j) : r j ≠ x := fun h => cx (h ▸ (show r j ∈ C from vm _))
  have outy (j) : r j ≠ y := fun h => cy (h ▸ (show r j ∈ C from vm _))
  refine ⟨fun j => w j.val,?_,?_,by simp [w],by simp [w,show q-1≠0 by omega],?_⟩
  · intro j k e
    change w j.val = w k.val at e
    apply Fin.ext
    unfold w at e
    split_ifs at e
    · omega
    · exact False.elim (ne e)
    · exact False.elim (outx _ e.symm)
    · exact False.elim (ne e.symm)
    · omega
    · exact False.elim (outy _ e.symm)
    · exact False.elim (outx _ e)
    · exact False.elim (outy _ e)
    have h := congrArg Fin.val (add_left_cancel (vi e))
    change (j.val-1) % #C = (k.val-1) % #C at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro j
    change w j.val ∈ D
    unfold w
    split_ifs <;> first | exact hx | exact hy | exact cd (vm _)
  · intro j k e
    change G.Adj (w j.val) (w k.val)
    by_cases h : j.val = 0
    · have k1 : k.val = 1 := by omega
      simpa [w,r,h,k1,show 1 ≠ q-1 by omega] using ix
    by_cases h' : k.val = q-1
    · have hj : j.val-1 = q-3 := by omega
      simpa [w,r,h,show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega,h',hj,
        show q-1 ≠ 0 by omega] using iy.symm
    have a := va (i + Fin.ofNat #C (j.val-1))
    rw [next_eq_add_one low,add_assoc,← EvenCore.ofSucc low,show j.val-1+1=k.val-1 by omega] at a
    simpa [w,r,h,h',show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega] using a

end Erdos556.OddPaths
end
