import Conjectures.Erdos.P556.OddLower
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineSeed
section
namespace Erdos556.Nine.Detour

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {U V X Y : Group} {a d i j : Vertex 33}

namespace Start

def allV (L : Mask 33) : Group := (verts L).toFinset
def N (c : Coloring 33) (g : Color) (U : Group) (i : Vertex 33) :=
  U.filter (fun j => c.color i j = g)
def edges (c : Coloring 33) (g : Color) (U V : Group) :=
  ∑ i ∈ U, (N c g V i).card

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
@[simp] theorem allSize (L : Mask 33) : (allV L).card = size L := by
  rw [allV,List.toFinset_card_of_nodup (distinctVerts _),verts_length]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem swap (c : Coloring 33) (g : Color) (U V : Group) :
    edges c g U V = edges c g V U := by
  have sum (U V : Group) :
      edges c g U V = ∑ i ∈ U, ∑ j ∈ V, if c.color i j = g then 1 else 0 := by
    simp only [edges,N,Finset.sum_boole,Nat.cast_id]
  rw [sum,sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [c.symmetric]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper (c : Coloring 33) (g : Color) (U V : Group) :
    edges c g U V ≤ U.card * V.card := by
  rw [←smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun _ _ => Finset.card_filter_le _ _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem split (c : Coloring 33) (g : Color) (dis : Disjoint U V) (X : Group) :
    edges c g (U ∪ V) X = edges c g U X + edges c g V X := Finset.sum_union dis

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem splitRight (c : Coloring 33) (g : Color) (U : Group) (dis : Disjoint X Y) :
    edges c g U (X ∪ Y) = edges c g U X + edges c g U Y := by
  rw [swap,split _ _ dis,swap _ _ X,swap _ _ Y]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem takeOut (c : Coloring 33) (g : Color) (V : Group) (m : i ∈ U) :
    edges c g U V = (N c g V i).card + edges c g (U.erase i) V :=
  (Finset.add_sum_erase _ _ m).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem total (s : Setup c g B L R) :
    e c g B = edges c g (allV L) (allV R) := by
  rw [s.el,cutSum _ _ s.ap,←List.sum_toFinset _ (distinctVerts _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _),List.toFinset_filter]
  simp only [N,allV,decide_eq_true_eq]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem inB (s : Setup c g B L R) (m : i ∈ allV L) : i ∈ verts B := by
  rw [←s.union]
  simp [join,mem_verts.mp (List.mem_toFinset.mp m)]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem apart (s : Setup c g B L R) (m : i ∈ allV L) (n : j ∈ allV R) :
    i ≠ j := by
  rintro rfl
  exact Bool.false_ne_true ((s.ap _ (mem_verts.mp (List.mem_toFinset.mp m))).symm.trans
    (mem_verts.mp (List.mem_toFinset.mp n)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem deg (s : Setup c g B L R) (m : i ∈ allV L) : 5 ≤ (N c g (allV R) i).card := by
  have d := s.degree _ (inB s m)
  rw [contacts,List.countP_eq_length_filter,←List.toFinset_card_of_nodup
    ((distinctVerts _).filter _)] at d
  apply le_trans d
  apply Finset.card_le_card
  intro j t
  obtain ⟨u,w⟩ := List.mem_filter.mp (List.mem_toFinset.mp t)
  have v := mem_verts.mp u
  simp only [dropOne,Bool.and_eq_true,decide_eq_true_eq] at v
  have h := v.1
  rw [←s.union] at h
  simp only [join,Bool.or_eq_true] at h
  have r := h.resolve_left (fun l => s.fl _ (List.mem_toFinset.mp m) _ (mem_verts.mpr l)
    (Ne.symm v.2) (of_decide_eq_true w))
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_verts.mpr r),of_decide_eq_true w⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem loseOne (c : Coloring 33) (g : Color) (U : Group) (i j : Vertex 33) :
    (N c g U i).card ≤ (N c g (U.erase j) i).card + 1 := by
  have sub : N c g U i ⊆ insert j (N c g (U.erase j) i) := by
    intro x m
    obtain ⟨t,e⟩ := Finset.mem_filter.mp m
    by_cases h : x = j
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h,t⟩,e⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

def rest (L : Mask 33) (a d : Vertex 33) := ((allV L).erase a).erase d

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem remDegree (s : Setup c g B L R) (a d : Vertex 33)
    (m : j ∈ allV R) : 3 ≤ (N c g (rest L a d) j).card := by
  have bd := deg (Ear.flipSetup s) m
  have l := loseOne c g (allV L) j a
  have r := loseOne c g ((allV L).erase a) j d
  unfold rest
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem remSize (ha : a ∈ allV L) (hd : d ∈ allV L) (ne : a ≠ d) :
    (rest L a d).card + 2 = size L := by
  have e := Finset.card_erase_add_one ha
  have f := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hd⟩)
  change (rest L a d).card + 1 = ((allV L).erase a).card at f
  rw [allSize] at e
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem bridge (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z t w : Vertex 33} (mz : z ∈ rest L a d)
    (u : t ∈ N c g (allV R) a) (v : w ∈ N c g (allV R) d)
    (zt : c.color z t = g) (zw : c.color z w = g) : t = w := by
  obtain ⟨zd,h⟩ := Finset.mem_erase.mp mz
  obtain ⟨za,ml⟩ := Finset.mem_erase.mp h
  obtain ⟨mt,at'⟩ := Finset.mem_filter.mp u
  obtain ⟨mw,dw⟩ := Finset.mem_filter.mp v
  by_contra bad
  refine no ⟨[a,t,z,w,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha mt,Ne.symm za,apart s ha mw,ne,(apart s ml mt).symm,bad,
      (apart s hd mt).symm,apart s ml mw,zd,(apart s hd mw).symm]
  · simp [List.cons_subset,inB s ha,inB s hd,inB s ml,inB (Ear.flipSetup s) mt,
      inB (Ear.flipSetup s) mw]
  · simp [at',(c.symmetric _ _).trans zt,zw,(c.symmetric _ _).trans dw]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem largeUnion (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    (small : size L ≤ 16) :
    6 ≤ (N c g (allV R) a ∪ N c g (allV R) d).card := by
  let A := N c g (allV R) a
  let D := N c g (allV R) d
  let T := rest L a d
  by_contra! bad
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  change (A ∪ D).card < 6 at bad
  have eq : A = D :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := D)) (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
  have low : A.card*3 ≤ edges c g A T := by
    rw [←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun _ m => remDegree s _ _ (Finset.mem_filter.mp m).1)
  have upper : edges c g T A ≤ T.card := by
    rw [←Nat.mul_one T.card,←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    apply Finset.card_le_one.mpr
    intro t ht w hw
    obtain ⟨u,p⟩ := Finset.mem_filter.mp ht
    obtain ⟨v,q⟩ := Finset.mem_filter.mp hw
    exact bridge s ha hd ne no m u (show w ∈ D by rw [←eq]; exact v) p q
  rw [swap] at low
  have len : T.card+2 = size L := remSize ha hd ne
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem missing (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L)
    (ne : a ≠ d) (no : ¬PathOn c g B a d 5)
    {z : Vertex 33} (mz : z ∈ rest L a d) :
    let A := N c g (allV R) a
    let D := N c g (allV R) d
    let Z := N c g (allV R) z
    Z.card + (if size L ≤ 16 then 5 else 4) ≤ size R ∧
    (¬Disjoint Z A → Z.card + D.card ≤ size R + 1) ∧
    (¬Disjoint Z D → Z.card + A.card ≤ size R + 1) := by
  intro A D Z
  have sum : ∀ V, V ⊆ allV R → V.card + Z.card ≤ size R + (Z ∩ V).card := by
    intro V sub
    have e := Finset.card_union_add_card_inter Z V
    have k : (Z ∪ V).card ≤ size R :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) sub)).trans
        (allSize R).le
    omega
  have ar : A ⊆ allV R := Finset.filter_subset _ _
  have dr : D ⊆ allV R := Finset.filter_subset _ _
  have aa : 5 ≤ A.card := deg s ha
  have dd : 5 ≤ D.card := deg s hd
  have eq : ∀ i ∈ Z ∩ A, ∀ j ∈ Z ∩ D, i = j := by
    intro i m j n
    obtain ⟨p,u⟩ := Finset.mem_inter.mp m
    obtain ⟨q,v⟩ := Finset.mem_inter.mp n
    exact bridge s ha hd ne no mz u v (Finset.mem_filter.mp p).2 (Finset.mem_filter.mp q).2
  have first : ¬Disjoint Z A → Z.card + D.card ≤ size R + 1 := by
    intro hit
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp hit
    have e := eq i (Finset.mem_inter.mpr ⟨m,u⟩)
    have k := (Finset.card_le_one (s := Z ∩ D)).mpr
      (fun _ p _ q => (e _ p).symm.trans (e _ q))
    have := sum D dr
    omega
  have last : ¬Disjoint Z D → Z.card + A.card ≤ size R + 1 := by
    intro hit
    obtain ⟨j,m,v⟩ := Finset.not_disjoint_iff.mp hit
    have e := fun i u => eq i u j (Finset.mem_inter.mpr ⟨m,v⟩)
    have k := (Finset.card_le_one (s := Z ∩ A)).mpr
      (fun _ p _ q => (e _ p).trans (e _ q).symm)
    have := sum A ar
    omega
  refine ⟨?_,first,last⟩
  by_cases l : Disjoint Z A
  · have e := sum A ar
    rw [Finset.disjoint_iff_inter_eq_empty.mp l,Finset.card_empty] at e
    split <;> omega
  by_cases r : Disjoint Z D
  · have e := sum D dr
    rw [Finset.disjoint_iff_inter_eq_empty.mp r,Finset.card_empty] at e
    split <;> omega
  split
  · rename_i small
    have big : 6 ≤ (A ∪ D).card := largeUnion s ha hd ne no small
    obtain ⟨i,m,u⟩ := Finset.not_disjoint_iff.mp l
    obtain ⟨j,n,v⟩ := Finset.not_disjoint_iff.mp r
    have t : i ∈ Z ∩ A := Finset.mem_inter.mpr ⟨m,u⟩
    have w : j ∈ Z ∩ D := Finset.mem_inter.mpr ⟨n,v⟩
    have all : ∀ k ∈ Z ∩ (A ∪ D), k = j := by
      intro k mk
      obtain ⟨p,q⟩ := Finset.mem_inter.mp mk
      rcases Finset.mem_union.mp q with a|d
      · exact eq k (Finset.mem_inter.mpr ⟨p,a⟩) _ w
      · exact (eq _ t k (Finset.mem_inter.mpr ⟨p,d⟩)).symm.trans (eq _ t _ w)
    have one := (Finset.card_le_one (s := Z ∩ (A ∪ D))).mpr
      (fun _ p _ q => (all _ p).trans (all _ q).symm)
    have := sum _ (Finset.union_subset ar dr)
    omega
  · have := first l
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem twoRows (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV L) :
    let T := rest L a d
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      ¬Disjoint (N c g (allV R) i) (N c g (allV R) a) ∧
      ¬Disjoint (N c g (allV R) j) (N c g (allV R) d) := by
  intro T
  obtain ⟨u,mu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s ha))
  obtain ⟨v,mv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (deg s hd))
  have del := remDegree s a d (Finset.mem_filter.mp mu).1
  have der := remDegree s a d (Finset.mem_filter.mp mv).1
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) del)
  obtain ⟨j,mj,ne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide) der) i
  obtain ⟨ti,ei⟩ := Finset.mem_filter.mp mi
  obtain ⟨tj,ej⟩ := Finset.mem_filter.mp mj
  exact ⟨i,ti,j,tj,ne.symm,Finset.not_disjoint_iff.mpr
    ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mu).1,(c.symmetric _ _).trans ei⟩,mu⟩,
    Finset.not_disjoint_iff.mpr
    ⟨v,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mv).1,(c.symmetric _ _).trans ej⟩,mv⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rowCheck : ∀ a b : Fin 27, a.val+b.val ≤ 26 → 5 ≤ a.val → 5 ≤ b.val →
    2*(b.val+1) + (a.val-4)*(b.val - if a.val ≤ 16 then 5 else 4) ≤ 4*(a.val+b.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem four (s : Setup c g B L R) (hi : size B ≤ 26)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ne : a ≠ d) :
    PathOn c g B a d 5 := by
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dl : d ∈ allV L := List.mem_toFinset.mpr hd
  have pos : 0 < size B := by
    have := List.length_pos_of_mem (inB s al)
    rwa [verts_length] at this
  have split := s.split
  obtain ⟨_,l,r⟩ := s.range.resolve_left (by omega)
  by_contra no
  let T := rest L a d
  obtain ⟨i,mi,j,mj,ij,u,v⟩ := twoRows s al dl
  have left := (missing s al dl ne no mi).2.1 u
  have right := (missing s al dl ne no mj).2.2 v
  let W := (T.erase i).erase j
  have len : W.card = size L - 4 := by
    have a : T.card+2 = size L := remSize al dl ne
    have b : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one mi
    have z : W.card + 1 = (T.erase i).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)
    omega
  have row : edges c g W (allV R) ≤ W.card * (size R - if size L ≤ 16 then 5 else 4) := by
    rw [←smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro z m
    have t := (missing s al dl ne no (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m))).1
    omega
  rw [len] at row
  have eq := total s
  rw [takeOut _ _ _ al,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ne.symm,dl⟩)] at eq
  change e c g B = _ + (_ + edges c g T (allV R)) at eq
  rw [takeOut _ _ _ mi,takeOut _ _ _ (Finset.mem_erase.mpr ⟨ij.symm,mj⟩)] at eq
  have ar : 2*(size R+1) + (size L-4)*(size R - if size L ≤ 16 then 5 else 4) ≤
      4*(size L+size R) :=
    rowCheck ⟨size L,by omega⟩ ⟨size R,by omega⟩ (by change size L+size R ≤ 26; omega) l r
  have aboveLimit := s.strict pos
  unfold W T at *
  omega

end Start

namespace Start

def reach (c : Coloring 33) (g : Color) (U V : Group) :=
  U.filter (fun i => (N c g V i).Nonempty)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem apart3 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4)
    (u : i ∈ N c g ((allV L).erase a) d) (v : j ∈ N c g ((allV R).erase d) a) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,di⟩ := Finset.mem_filter.mp u
  obtain ⟨r,aj⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha jr,Ne.symm ia,apart s ha hd,(apart s il jr).symm,jd,apart s il hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [aj,(c.symmetric _ _).trans e,(c.symmetric _ _).trans di]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem apart5 (s : Setup c g B L R) (ha : a ∈ allV L) (hd : d ∈ allV R)
    (no : ¬PathOn c g B a d 4) (long : ¬PathOn c g B a d 6)
    (u : i ∈ reach c g ((allV L).erase a) (N c g ((allV R).erase d) a))
    (v : j ∈ reach c g ((allV R).erase d) (N c g ((allV L).erase a) d)) :
    c.color i j ≠ g := by
  intro e
  obtain ⟨l,p,mp⟩ := Finset.mem_filter.mp u
  obtain ⟨r,q,mq⟩ := Finset.mem_filter.mp v
  obtain ⟨ia,il⟩ := Finset.mem_erase.mp l
  obtain ⟨jd,jr⟩ := Finset.mem_erase.mp r
  obtain ⟨pa,ip⟩ := Finset.mem_filter.mp mp
  obtain ⟨qd,jq⟩ := Finset.mem_filter.mp mq
  have miss := apart3 s ha hd no qd pa
  have iq : i ≠ q := fun k => miss (k ▸ ip)
  have pj : p ≠ j := fun k => miss ((c.symmetric _ _).trans (k.symm ▸ jq))
  obtain ⟨t,ap⟩ := Finset.mem_filter.mp pa
  obtain ⟨m,dq⟩ := Finset.mem_filter.mp qd
  obtain ⟨pd,pr⟩ := Finset.mem_erase.mp t
  obtain ⟨qa,ql⟩ := Finset.mem_erase.mp m
  refine long ⟨[a,p,i,j,q,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp [apart s ha pr,Ne.symm ia,apart s ha jr,Ne.symm qa,apart s ha hd,
      (apart s il pr).symm,pj,(apart s ql pr).symm,pd,apart s il jr,iq,
      apart s il hd,(apart s ql jr).symm,jd,apart s ql hd]
  · simp [List.cons_subset,inB s ha,inB s il,inB s ql,inB (Ear.flipSetup s) pr,
      inB (Ear.flipSetup s) jr,inB (Ear.flipSetup s) hd]
  · simp [ap,(c.symmetric _ _).trans ip,e,jq,(c.symmetric _ _).trans dq]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem grow (s : Setup c g B L R) (ha : a ∈ allV L) (d : Vertex 33) :
    let U := (allV L).erase a
    let A := N c g ((allV R).erase d) a
    4 ≤ A.card ∧ 4 ≤ (reach c g U A).card := by
  intro U A
  have n := loseOne c g (allV R) a d
  have o := deg s ha
  have l : 4 ≤ A.card := by unfold A; omega
  obtain ⟨p,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) l)
  have t := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  have h := deg (Ear.flipSetup s) t
  have k := loseOne c g (allV L) p a
  have sub : N c g U p ⊆ reach c g U A := by
    intro i mi
    obtain ⟨li,e⟩ := Finset.mem_filter.mp mi
    exact Finset.mem_filter.mpr ⟨li,p,Finset.mem_filter.mpr ⟨m,(c.symmetric _ _).trans e⟩⟩
  exact ⟨l,le_trans (by unfold U; omega) (Finset.card_le_card sub)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem unreachable (c : Coloring 33) (g : Color) {U V : Group} :
    ∀ i ∈ U \ reach c g U V, ∀ j ∈ V, c.color i j ≠ g := by
  intro i mi j mj e
  obtain ⟨m,no⟩ := Finset.mem_sdiff.mp mi
  exact no (Finset.mem_filter.mpr ⟨m,j,Finset.mem_filter.mpr ⟨mj,e⟩⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem noEdges (h : ∀ i ∈ U, ∀ j ∈ V, c.color i j ≠ g) : edges c g U V = 0 := by
  apply Finset.sum_eq_zero
  intro i m
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_of_forall_notMem (fun j t =>
    h _ m j (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2)

end Start

namespace Start

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem layerArithmetic {a b c d u v : Nat}
    (la : 4 ≤ a) (lb : 4 ≤ b) (lc : 4 ≤ c) (ld : 4 ≤ d)
    (hi : 2+a+b+c+d+u+v ≤ 26) :
    1+a+b+c*a+b*d+c*v+u*d+u*v ≤ 4*(2+a+b+c+d+u+v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le la
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ld
  have small : ∀ x y : Fin 9, x.val+y.val ≤ 8 → x.val*y.val ≤ 16 := by decide +kernel
  have cap : (c+b+u)*(a+d+v) ≤ 16 :=
    small ⟨c+b+u,by omega⟩ ⟨a+d+v,by omega⟩ (by change c+b+u+(a+d+v) ≤ 8; omega)
  simp only [Nat.add_mul,Nat.mul_add] at cap ⊢
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem layers {A D : Group} (asub : A ⊆ V) (dsub : D ⊆ U)
    (no : ∀ i ∈ D, ∀ j ∈ A, c.color i j ≠ g)
    (long : ∀ i ∈ reach c g U A, ∀ j ∈ reach c g V D, c.color i j ≠ g)
    (la : 4 ≤ A.card) (ld : 4 ≤ D.card) (ls : 4 ≤ (reach c g U A).card)
    (lt : 4 ≤ (reach c g V D).card) (hi : 2+U.card+V.card ≤ 26) :
    1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card) := by
  let S := reach c g U A
  let T := reach c g V D
  let W := (U \ S) \ D
  let Z := (V \ T) \ A
  have su : S ⊆ U := Finset.filter_subset _ _
  have tv : T ⊆ V := Finset.filter_subset _ _
  have ds : D ⊆ U \ S := by
    intro i m
    refine Finset.mem_sdiff.mpr ⟨dsub m,?_⟩
    intro h
    obtain ⟨_,j,t⟩ := Finset.mem_filter.mp h
    exact no _ m _ (Finset.mem_filter.mp t).1 (Finset.mem_filter.mp t).2
  have at' : A ⊆ V \ T := by
    intro j m
    refine Finset.mem_sdiff.mpr ⟨asub m,?_⟩
    intro h
    obtain ⟨_,i,t⟩ := Finset.mem_filter.mp h
    exact no _ (Finset.mem_filter.mp t).1 _ m ((c.symmetric _ _).trans (Finset.mem_filter.mp t).2)
  have wa : edges c g W A = 0 :=
    noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have dz : edges c g D Z = 0 := by
    rw [swap]
    exact noEdges (fun _ m => unreachable c g _ (Finset.mem_sdiff.mp m).1)
  have st : edges c g S T = 0 := noEdges long
  have da : edges c g D A = 0 := noEdges no
  have left (V : Group) :
      edges c g U V = edges c g W V + edges c g D V + edges c g S V := by
    have e := split c g (show Disjoint (U \ S) S from Finset.sdiff_disjoint) V
    have f := split c g (show Disjoint W D from Finset.sdiff_disjoint) V
    have k : W ∪ D = U \ S := Finset.sdiff_union_of_subset ds
    rw [k] at f
    rw [Finset.sdiff_union_of_subset su,f] at e
    exact e
  have right (U : Group) :
      edges c g U V = edges c g U Z + edges c g U A + edges c g U T := by
    have e := splitRight c g U (show Disjoint (V \ T) T from Finset.sdiff_disjoint)
    have f := splitRight c g U (show Disjoint Z A from Finset.sdiff_disjoint)
    have k : Z ∪ A = V \ T := Finset.sdiff_union_of_subset at'
    rw [k] at f
    rw [Finset.sdiff_union_of_subset tv,f] at e
    exact e
  have l : W.card+D.card+S.card = U.card := by
    rw [show W.card+D.card = (U \ S).card from Finset.card_sdiff_add_card_eq_card ds,
      Finset.card_sdiff_add_card_eq_card su]
  have r : Z.card+A.card+T.card = V.card := by
    rw [show Z.card+A.card = (V \ T).card from Finset.card_sdiff_add_card_eq_card at',
      Finset.card_sdiff_add_card_eq_card tv]
  change 4 ≤ S.card at ls
  change 4 ≤ T.card at lt
  have bound := layerArithmetic (u := W.card) (v := Z.card) la ld ls lt (by omega)
  rw [left,right W,right D,right S,wa,dz,st,da]
  have wz := upper c g W Z
  have wt := upper c g W T
  have dt := upper c g D T
  have sz := upper c g S Z
  have sa := upper c g S A
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem five (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26)
    (ha : a ∈ verts L) (hd : d ∈ verts R) : PathOn c g B a d 6 := by
  by_cases short : PathOn c g B a d 4
  · exact extendPath s lo hi ha (by decide) (by decide) short
  by_contra long
  have al : a ∈ allV L := List.mem_toFinset.mpr ha
  have dr : d ∈ allV R := List.mem_toFinset.mpr hd
  let U := (allV L).erase a
  let V := (allV R).erase d
  let A := N c g V a
  let D := N c g U d
  have eq : 2+U.card+V.card = size B := by
    have l : U.card+1 = size L := (Finset.card_erase_add_one al).trans (allSize _)
    have r : V.card+1 = size R := (Finset.card_erase_add_one dr).trans (allSize _)
    have t := s.split
    omega
  obtain ⟨la,ls⟩ := grow s al d
  obtain ⟨ld,lt⟩ := grow (Ear.flipSetup s) dr a
  have cap : 1+A.card+D.card+edges c g U V ≤ 4*(2+U.card+V.card) :=
    layers (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ p _ q => apart3 s al dr short p q)
      (fun _ p _ q => apart5 s al dr short long p q) la ld ls lt (eq.le.trans hi)
  have cost := total s
  rw [takeOut _ _ _ al,swap _ _ _ (allV R),takeOut _ _ _ dr,swap _ _ V U] at cost
  have upper : (N c g (allV R) a).card ≤ A.card+1 := loseOne c g (allV R) a d
  change e c g B = (N c g (allV R) a).card + (D.card + edges c g U V) at cost
  have gain := s.strict (by omega)
  omega

end Start

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem paths (s : Setup c g B L R) (lo : 17 ≤ size B) (hi : size B ≤ 26) :
    Ear.Paths c g B L R := by
  have flip := Ear.flipSetup s
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x m y n
    exact extendPath s lo hi m (by decide) (by decide) (Start.five s lo hi m n)
  · intro x m y n ne
    exact extendPath s lo hi m (by decide) (by decide) (Start.four s hi m n ne)
  · intro x m y n ne
    exact extendPath flip lo hi m (by decide) (by decide) (Start.four flip hi m n ne)
  · exact fun _ m _ n => Start.five s lo hi m n
  · exact fun _ m _ n ne => Start.four s hi m n ne
  · exact fun _ m _ n ne => Start.four flip hi m n ne

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem medium (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 26) :
    size B ≤ 23 ∧ ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v := by
  have p := paths s lo hi
  have k := s.strictRange avoid p.seven p.sixL p.sixR
  exact ⟨k,Ear.noEar s avoid lo k p⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem remaining (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) :
    size B = 0 ∨ 27 ≤ size B ∨
      (17 ≤ size B ∧ size B ≤ 23 ∧ ¬ ∃ n v, Ear.Wrong c g B (whole 33) L n v) := by
  rcases s.range with empty|⟨low,_⟩
  · exact .inl empty
  by_cases hi : size B ≤ 26
  · exact .inr (.inr ⟨low,medium s avoid low hi⟩)
  · exact .inr (.inl (by omega))

end Erdos556.Nine.Detour
end

-- OddSmallRound
section
namespace Erdos556.OddSmallRound
open Finset SimpleGraph Six Levels OddGeneral OddAggregate

variable {m k : ℕ} {c : Coloring m}

def value (k x : ℕ) := x*x+4*k*x

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem profile (hk : 16 ≤ k) (up : k ≤ 22) :
    value k (4*k+1-3*k/2) + value k (3*k/2) + value k 9 + 12*(15*k-142) <
      4*k*(8*k+1) := by
  rcases show k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem square {x y A B : ℕ} (ord : y ≤ x) (high : x ≤ A) (ba : B ≤ A) :
    x*x + y*y + (A+B)*(y+B) ≤ A*A + B*B + (x+y)*(y+B) := by
  have c := Nat.mul_le_mul_left (A-x) (show y+B ≤ x+A by omega)
  have e : (A-x)*x+x*x = A*x := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  have f : (A-x)*A+x*A = A*A := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  have g : (A-x)*(y+B)+x*(y+B) = A*(y+B) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  rw [Nat.mul_add (A-x) x, Nat.mul_comm A x] at *
  rw [Nat.add_mul A, Nat.add_mul x, Nat.mul_add B, Nat.mul_add y, Nat.mul_comm B y]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem convex (hk : 16 ≤ k) {x y z : ℕ} (a : x ≤ 4*k+1-3*k/2)
    (b : y ≤ x) (c : z ≤ y) (sz : z=0 ∨ x+y+z ≤ 4*k+10) :
    value k x + value k y + value k z ≤
      value k (4*k+1-3*k/2) + value k (3*k/2) + value k 9 + 8*k*(x+y-(4*k+1)) := by
  let A := 4*k+1-3*k/2
  let B := 3*k/2
  have ba : B ≤ A := by unfold A B;omega
  have total : A+B=4*k+1 := by unfold A B;omega
  have s := square b a ba
  change x*x + y*y + (A+B)*(y+B) ≤ A*A + B*B + (x+y)*(y+B) at s
  have yh : y+B ≤ 4*k+1 := by unfold B;omega
  have zl : z+9 ≤ y+B := by unfold B;omega
  have parts : x+y+z ≤ 4*k+10 ∨ z=0 := sz.symm
  have head : (x+y+z)*(4*k) = x*(4*k)+y*(4*k)+z*(4*k) := by grind
  have tail : (A+B+9)*(4*k) = A*(4*k)+B*(4*k)+9*(4*k) := by grind
  change value k x + value k y + value k z ≤
    value k A + value k B + value k 9 + 8*k*(x+y-(4*k+1))
  simp only [value,Nat.mul_comm (4*k),Nat.mul_comm (8*k)]
  by_cases lt : x+y ≤ A+B
  · have sum : x+y+z ≤ A+B+9 := by omega
    have h := Nat.mul_le_mul_right (4*k) sum
    have smooth := Nat.mul_le_mul_left (A+B-(x+y)) zl
    have w := Nat.mul_le_mul_right (z+9) sum
    have norm (u : ℕ) : (A+B-(x+y))*u + (x+y)*u = (A+B)*u := by
      rw [← Nat.add_mul,Nat.sub_add_cancel lt]
    have v := norm (z+9)
    have q := norm (y+B)
    rw [Nat.add_mul (x+y), Nat.add_mul (A+B), Nat.mul_add z, Nat.mul_add 9] at w
    omega
  let e := x+y-(4*k+1)
  have diff : x+y = A+B+e := by unfold e;omega
  have un : (x+y)*(y+B) = (A+B)*(y+B)+e*(y+B) := by rw [diff,Nat.add_mul]
  have pay := Nat.mul_le_mul_left e yh
  rw [Nat.mul_add _ _ 1, Nat.mul_one] at pay
  have ev : e*(8*k)=e*(4*k)+e*(4*k) := by grind
  have low := Nat.mul_le_mul_left e (show 1 ≤ 4*k by omega)
  rw [Nat.mul_one] at low
  change x*x+x*(4*k)+(y*y+y*(4*k))+(z*z+z*(4*k)) ≤
    A*A+A*(4*k)+(B*B+B*(4*k))+(9*9+9*(4*k))+e*(8*k)
  rcases parts with sum|empty
  · have h := Nat.mul_le_mul_right (4*k) (show x+y+z ≤ A+B+9 by omega)
    have q := Nat.mul_le_mul (show z ≤ 9 by omega) (show z ≤ 9 by omega)
    omega
  · have q : e ≤ 4*k := by unfold e;omega
    have h := congrArg (fun u => u*(4*k)) diff
    simp only [Nat.add_mul] at h
    rw [empty,Nat.zero_mul,Nat.zero_mul]
    omega

def total (f : Vertex m → Vertex m → ℕ) := ∑ x, ∑ y, f x y
def box (A B : Finset (Vertex m)) (x y : Vertex m) := if x ∈ A ∧ y ∈ B then 1 else 0
def piece (A : Finset (Vertex m)) (s : Vertex m → Bool) (b : Bool) := A.filter (s · = b)
def cross (A : Finset (Vertex m)) (s : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ A ∧ y ∈ A ∧ s x ≠ s y then 1 else 0
def both (U : Finset (Vertex m)) (s t : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ U ∧ y ∈ U ∧ s x ≠ s y ∧ t x ≠ t y then 1 else 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sumBox (A B : Finset (Vertex m)) : total (box A B) = #A * #B := by
  unfold total box
  have row (x : Vertex m) :
      (∑ y : Vertex m, if x ∈ A ∧ y ∈ B then 1 else 0 : ℕ) = if x ∈ A then #B else 0 := by
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [row]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem split (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    #(piece A s true) + #(piece A s false) = #A := by
  simpa [piece] using card_filter_add_card_filter_not (s:=A) (fun x => s x = true)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem totalAdd (f g : Vertex m → Vertex m → ℕ) :
    total (fun x y => f x y + g x y) = total f + total g := by
  simp only [total,sum_add_distrib]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sumCross (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    2 * total (cross A s) ≤ #A * #A := by
  let a := piece A s true
  let b := piece A s false
  have eq : cross A s = fun x y => box a b x y + box b a x y := by
    funext x y
    cases p : s x <;> cases q : s y <;> simp [cross,box,a,b,piece,p,q]
  have ab : #a + #b = #A := split A s
  rw [eq,totalAdd,sumBox,sumBox,←ab]
  have prod : #a * #b + #b * #a ≤ #a * #a + #b * #b := by
    rcases le_total #a #b with h|h
    · have p := Nat.mul_le_mul_right (#b-#a) h
      rw [Nat.mul_sub,Nat.mul_sub] at p
      have y := Nat.mul_le_mul_left #a h
      have z := Nat.mul_le_mul_left #b h
      omega
    have p := Nat.mul_le_mul_right (#a-#b) h
    rw [Nat.mul_sub,Nat.mul_sub] at p
    have y := Nat.mul_le_mul_left #a h
    have z := Nat.mul_le_mul_left #b h
    omega
  simp only [Nat.add_mul,Nat.mul_add]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem opposite {x y : ℕ} (hx : x ≤ 2*k) (hy : y ≤ 2*k) :
    2*k*(x+y) ≤ x*y + 2*k*(2*k) := by
  have p := Nat.mul_le_mul_right (2*k-y) hx
  rw [Nat.mul_sub,Nat.mul_sub] at p
  have q := Nat.mul_le_mul_left x hy
  have z := Nat.mul_le_mul_left (2*k) hy
  rw [Nat.mul_comm x (2*k)] at p q
  rw [Nat.mul_add];omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sumBoth (U : Finset (Vertex m)) (s t : Vertex m → Bool)
    (cap : ∀ a b, #(piece (piece U s a) t b) ≤ 2*k) :
    4*k*(#U-4*k) ≤ total (both U s t) := by
  let F := fun a b => piece (piece U s a) t b
  have eq : both U s t = fun x y => (box (F true true) (F false false) x y +
      box (F false false) (F true true) x y) + (box (F true false) (F false true) x y +
      box (F false true) (F true false) x y) := by
    funext x y
    cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
      simp [both,box,F,piece,a,b,p,q]
  rw [eq,totalAdd,totalAdd,totalAdd,sumBox,sumBox,sumBox,sumBox]
  have ord : #(F true true)+#(F false false)+(#(F true false)+#(F false true)) = #U := by
    unfold F
    have a := split (piece U s true) t
    have b := split (piece U s false) t
    have h := split U s
    omega
  have p := opposite (cap true true) (cap false false)
  have q := opposite (cap true false) (cap false true)
  have u := Nat.add_le_add p q
  change 2*k*(#(F true true)+#(F false false))+2*k*(#(F true false)+#(F false true)) ≤
    #(F true true) * #(F false false)+2*k*(2*k)+(#(F true false) * #(F false true)+2*k*(2*k)) at u
  rw [← Nat.mul_add,ord] at u
  rw [Nat.mul_sub,Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
  have a : 4*k * #U = 2*(2*k * #U) := by grind
  have b : 4*k*(4*k) = 4*(2*k*(2*k)) := by grind
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem arrange (f : Color → ℕ) : ∃ i j g, i ≠ j ∧ i ≠ g ∧ j ≠ g ∧
    f j ≤ f i ∧ f g ≤ f j := by
  by_cases h : f 0 ≤ f 1
  · by_cases a : f 1 ≤ f 2
    · exact ⟨2,1,0,by decide,by decide,by decide,a,h⟩
    by_cases b : f 0 ≤ f 2
    · exact ⟨1,2,0,by decide,by decide,by decide,by omega,b⟩
    exact ⟨1,0,2,by decide,by decide,by decide,h,by omega⟩
  by_cases a : f 0 ≤ f 2
  · exact ⟨2,0,1,by decide,by decide,by decide,a,by omega⟩
  by_cases b : f 1 ≤ f 2
  · exact ⟨0,2,1,by decide,by decide,by decide,by omega,b⟩
  exact ⟨0,1,2,by decide,by decide,by decide,by omega,by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem allThree : ∀ i j g : Color, i ≠ j → i ≠ g → j ≠ g →
    ∀ u : Color, u=i ∨ u=j ∨ u=g := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem edgeTotal (c : Coloring m) {i j g : Color}
    (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g) (eq : m = 8*k+1) :
    edges (c.colourGraph i) univ + edges (c.colourGraph j) univ +
      edges (c.colourGraph g) univ = 4*k*m := by
  let F := fun h => pair (c.colourGraph h) univ univ
  have each (x y : Vertex m) :
      F i x y + F j x y + F g x y = if x=y then 0 else 1 := by
    have d := allThree i j g ij ig jg (c.color x y)
    simp only [F,pair,mem_univ,true_and]
    change (if x ≠ y ∧ c.color x y = i then 1 else 0) +
      (if x ≠ y ∧ c.color x y = j then 1 else 0) +
      (if x ≠ y ∧ c.color x y = g then 1 else 0) = _
    split_ifs <;> grind
  have row (x : Vertex m) : (∑ y, if x=y then (0:ℕ) else 1) = 8*k := by
    have a := sum_congr (s₁:=univ) rfl fun y _ =>
      (show (if x=y then (0:ℕ) else 1) + (if x=y then 1 else 0) = 1 by split <;> decide)
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin,mul_one] at a
    omega
  have all := sum_congr (s₁:=univ) rfl fun x _ => sum_congr (s₁:=univ) rfl fun y _ => each x y
  simp only [F,sum_add_distrib,pairSum,hand,row,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at all
  have id : m*(8*k)=2*(4*k*m) := by grind
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem duplicate (c : Coloring m) {i j : Color} (ij : i ≠ j)
    {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph i).Adj x y → s x ≠ s y)
    (tb : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → t x ≠ t y) :
    2*edges (c.colourGraph i) A + 2*edges (c.colourGraph j) B +
      total (both (A ∩ B) s t) ≤ total (cross A s) + total (cross B t) := by
  let F := pair (c.colourGraph i) A A
  let G := pair (c.colourGraph j) B B
  have step (x y : Vertex m) :
      F x y + G x y + both (A ∩ B) s t x y ≤ cross A s x y + cross B t x y := by
    have u : F x y = 0 ∨ F x y = 1 ∧ cross A s x y = 1 ∧ c.color x y = i := by
      unfold F pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have v : G x y = 0 ∨ G x y = 1 ∧ cross B t x y = 1 ∧ c.color x y = j := by
      unfold G pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,tb x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have f : F x y + G x y ≤ 1 := by
      rcases u with h|⟨a,b,d⟩ <;> rcases v with h'|⟨a',b',d'⟩ <;>
        first | omega | exact False.elim (ij (d.symm.trans d'))
    unfold both
    split
    · next h =>
      obtain ⟨a,b⟩ := mem_inter.mp h.1
      obtain ⟨a',b'⟩ := mem_inter.mp h.2.1
      rw [show cross A s x y=1 from if_pos ⟨a,a',h.2.2.1⟩,
        show cross B t x y=1 from if_pos ⟨b,b',h.2.2.2⟩]
      omega
    omega
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  simp only [F,G,sum_add_distrib,pairSum,hand] at z
  exact z

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem individual (c : Coloring m) {g : Color} {A : Finset (Vertex m)}
    {s : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph g).Adj x y → s x ≠ s y) :
    2*edges (c.colourGraph g) A ≤ total (cross A s) := by
  have step (x y : Vertex m) : pair (c.colourGraph g) A A x y ≤ cross A s x y := by
    unfold pair
    split
    · next h => exact le_of_eq (if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩).symm
    exact Nat.zero_le _
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  rw [pairSum,hand] at z
  exact z

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem limits (hk : 16 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B C : Finset (Vertex m)} {s t u : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph i).Adj x y → s x ≠ s y)
    (tb : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → t x ≠ t y)
    (uc : ∀ x ∈ C, ∀ y ∈ C, (c.colourGraph g).Adj x y → u x ≠ u y) :
    Finset.card A + #B + #C ≤ 2*m+8 ∧
    4*k*(#(A ∩ B)-4*k) ≤ total (both (A ∩ B) s t) := by
  let U := A ∩ B
  have forced (x) (hx : x ∈ U) (y) (hy : y ∈ U) (ne : x ≠ y)
      (a : s x = s y) (b : t x = t y) : c.color x y = g := by
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    obtain ⟨ya,yb⟩ := mem_inter.mp hy
    rcases allThree i j g ij ig jg (c.color x y) with h|h|h
    · exact False.elim (sa x xa y ya ⟨ne,h⟩ a)
    · exact False.elim (tb x xb y yb ⟨ne,h⟩ b)
    exact h
  constructor
  · let v := fun x => (s x,t x,u x)
    have dist : Set.InjOn v ↑(U ∩ C : Finset (Vertex m)) := by
      intro x hx y hy e
      have a : s x=s y ∧ t x=t y ∧ u x=u y := by simpa [v] using e
      obtain ⟨xv,xc⟩ := mem_inter.mp hx
      obtain ⟨yv,yc⟩ := mem_inter.mp hy
      by_contra ne
      exact uc x xc y yc ⟨ne,forced x xv y yv ne a.1 a.2.1⟩ a.2.2
    have sm : #(U ∩ C) ≤ 8 := by
      rw [← card_image_of_injOn dist]
      exact (card_le_univ _).trans (by decide)
    have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
    have b : #(U ∪ C) ≤ m := (card_le_univ _).trans (by simp)
    have p : #(A ∪ B) + #U = #A + #B := card_union_add_card_inter A B
    have q := card_union_add_card_inter U C
    omega
  · apply sumBoth
    intro a b
    let L := piece (piece U s a) t b
    have cl : Repair.Clique c g L.toList := by
      intro x hx y hy ne
      obtain ⟨o,p⟩ := mem_filter.mp (mem_toList.mp hx)
      obtain ⟨v,w⟩ := mem_filter.mp (mem_toList.mp hy)
      obtain ⟨xu,f⟩ := mem_filter.mp o
      obtain ⟨yu,h⟩ := mem_filter.mp v
      exact forced x xu y yu ne (f.trans h.symm) (p.trans w.symm)
    change #L ≤ 2*k
    by_contra! big
    exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList];omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem balance {A : Finset (Vertex m)} (h : A = ∅ ∨ 4*k < #A) :
    Finset.card A * #A + 4*(k * #(univ \ A)) = value k (#A-4*k) + 4*k*m := by
  have v : #(univ \ A) + #A = m := (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  have z := congrArg (fun q => 4*k*q) v
  rw [Nat.mul_add] at z
  rw [←Nat.mul_assoc]
  unfold value
  rcases h with h|h
  · subst A
    simp at z ⊢
  have p : #A = (#A-4*k)+4*k := by omega
  have f : #A * #A = (#A-4*k)*(#A-4*k) + 4*k*(#A-4*k) + 4*k * #A := by
    let r := #A-4*k
    suffices ∀ a : ℕ, a = r+4*k → a*a = r*r+4*k*r+4*k*a from this _ p
    intro a e;rw [e];grind
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem finish (hk : 16 ≤ k) (up : k ≤ 22) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      (∀ x ∈ B, ∀ y ∈ B, (c.colourGraph g).Adj x y → s x ≠ s y) ∧
      (3*k)/2 ≤ #(univ \ B) ∧ (B = ∅ ∨ 4*k < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + (15*k-142)) : False := by
  choose B s side floor order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := arrange fun a => #(B a)
  have budget := edgeTotal c ij ig jg eq
  have ab := duplicate c ij (side i) (side j)
  have cc := individual c (side g)
  obtain ⟨sum,dup⟩ := limits hk avoid ij ig jg (side i) (side j) (side g)
  let x := #(B i)-4*k
  let y := #(B j)-4*k
  let z := #(B g)-4*k
  have hb : #(univ \ B i) + #(B i) = m :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
  have high : x ≤ 4*k+1-3*k/2 := by unfold x; have := floor i;omega
  have b : y ≤ x := Nat.sub_le_sub_right h₁ _
  have a : z ≤ y := Nat.sub_le_sub_right h₂ _
  have sz : z=0 ∨ x+y+z ≤ 4*k+10 := by unfold x y z;omega
  have arithmetic := convex hk high b a sz
  have law := profile hk up
  rw [←eq] at law
  have le : #(B i ∪ B j) ≤ m := (card_le_univ _).trans (by simp)
  have u := card_union_add_card_inter (B i) (B j)
  have v : x+y-(4*k+1) ≤ #(B i ∩ B j)-4*k := by unfold x y;omega
  have w := (Nat.mul_le_mul_left (4*k) v).trans dup
  have factor : 8*k*(x+y-(4*k+1)) = 2*(4*k*(x+y-(4*k+1))) := by grind
  have xa := sumCross (B i) (s i)
  have xb := sumCross (B j) (s j)
  have xc := sumCross (B g) (s g)
  have p := pay i
  have q := pay j
  have r := pay g
  have a₁ := balance (order i)
  have a₂ := balance (order j)
  have a₃ := balance (order g)
  unfold x y z at arithmetic
  unfold x y at factor w
  omega

section Optimum
open OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem incident (x : V) (out : x ∉ B) :
    edges G (insert x B) = edges G B + d G B x := by
  have a := split_edges G (U:=insert x B) (singleton_subset_iff.mpr (mem_insert_self x B))
  have rem : (insert x B) \ {x} = B := by rw [sdiff_singleton_eq_erase,erase_insert out]
  have zero : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  simpa [rem,zero] using a

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem strictInsert (h : strict G k B) (x : V) (out : x ∉ B) (big : k < d G B x) :
    strict G k (insert x B) := by
  intro R rs
  rw [incident G x out,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one]
  have sub : R.erase x ⊆ B := by
    intro y hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact (mem_insert.mp (rs.1 m)).resolve_left ne
  by_cases m : x ∈ R
  · have proper : R.erase x ⊂ B := by
      refine ⟨sub,?_⟩
      intro s
      apply rs.2
      rw [Subset.antisymm s sub,insert_erase m]
    have gain := h _ proper
    have de : d G (R.erase x) x ≤ d G B x :=
      card_le_card (filter_subset_filter _ sub)
    have e := incident G (B:=R.erase x) x (notMem_erase _ _)
    rw [insert_erase m] at e
    have q := congrArg (fun t => k*t) (card_erase_add_one m)
    rw [Nat.mul_add, Nat.mul_one] at q
    omega
  rw [erase_eq_of_notMem m] at sub
  by_cases other : B ⊆ R
  · rw [Subset.antisymm sub other];omega
  have p := h _ ⟨sub,other⟩
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem avoidSub (h : ¬OddIn G B) (sub : A ⊆ B) : ¬OddIn G A := by
  rintro ⟨n,hn,odd,f,fi,fm,fe⟩
  exact h ⟨n,hn,odd,f,fi,fun i => sub (fm i),fe⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bestBip [Fintype V] (k : ℕ) :
    ∃ B, ¬OddIn G B ∧ strict G k B ∧ (B = ∅ ∨ 4*k < #B) ∧
      ∀ R : Finset V, ¬OddIn G R → edges G R + k * #B ≤ edges G B + k * #R := by
  classical
  let F := univ.filter fun T : Finset V => ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,fun h => by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free := avoidSub G (mem_filter.mp ha).2 bs
  have best (R : Finset V) (h : ¬OddIn G R) :
      edges G R + k * #B ≤ edges G B + k * #R := by
    have q := max R (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold f at q;omega
  refine ⟨B,free,st,?_,best⟩
  by_cases z : B = ∅
  · exact Or.inl z
  right
  have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G free
  by_contra! small
  have u := Nat.mul_le_mul_right (#B) small
  rw [Nat.mul_assoc] at u
  omega

end Optimum

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ofGain (hk : 16 ≤ k) (up : k ≤ 22) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (gain : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∃ B : Finset (Vertex m), ¬ OddBlock.OddIn (c.colourGraph g) B ∧
        edges (c.colourGraph g) H + k * #B ≤ edges (c.colourGraph g) B + k * #H + (15*k-142))
    (single : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∀ x ∈ H, ¬ OddBlock.OddIn (c.colourGraph g) (H.erase x) →
      ¬ OddBlock.OddIn (c.colourGraph g) H) : False := by
  apply finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
  refine ⟨B,s,col,?_,order,?_⟩
  · apply floorWithLoss (σ:=0) (by omega) eq avoid g B s col
    intro x out
    rw [Nat.add_zero]
    by_contra! big
    have good := single g _ (strictInsert G st x out big) x (mem_insert_self x B)
      (by rwa [erase_insert out])
    have h := best _ good
    rw [incident G x out,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one] at h
    unfold G at *
    omega
  · obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨A,af,lo⟩ := gain g H hs
    have a := best A af
    have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
    rw [Nat.mul_add] at t
    unfold G at *
    omega

end Erdos556.OddSmallRound
end

-- OddTeenSeed
section
namespace Erdos556.OddTeenSeed
open Finset SimpleGraph Six Levels EvenCore OddGeneral OddLong OddBlock OddLinkage
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C H Y T : Finset V} {k n l t z : ℕ}

private def Long (z : ℕ) (S : Finset V) := ∃ l : ℕ, z+2 ≤ l ∧ l % 2=1 ∧ Occurs G S l

section Arcs
omit [DecidableEq V] [DecidableRel G.Adj]
variable [NeZero n] {v : Fin n → V} {P : List V} {x y : V} {i j : Fin n}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem forwardShort {h : Nat}
    (wide : 4 ≤ n) (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i)))
    (big : 2 ≤ h) (small : h < n) (arrive : i + Fin.ofNat n h = j)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) :
    Occurs G S (P.length+h-1) := by
  have nz : P ≠ [] := by intro e; simp [e] at head
  have pos : 0 < P.length := List.length_pos_of_ne_nil nz
  let w := fun r : Nat => if e : r < P.length then P[r] else v (i + Fin.ofNat n (r+1-P.length))
  have atP (r) (hr : r < P.length) : w r = P[r] := dif_pos hr
  have wh : w 0 = v j := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    rfl
  have arc (r) (hr : P.length ≤ r+1) : w r = v (i + Fin.ofNat n (r+1-P.length)) := by
    by_cases e : r < P.length
    · rw [atP _ e,show r+1-P.length=0 by omega,Fin.ofNat_zero,add_zero]
      rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
      simpa [show r = P.length-1 by omega] using Option.some.inj last
    exact dif_neg e
  have distinct {a b} (ha : a < n) (hb : b < n)
      (e : i + Fin.ofNat n a = i + Fin.ofNat n b) : a = b := by
    have f := congrArg Fin.val (add_left_cancel e)
    simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using f
  have away (r s : Nat) (hr : r < P.length) (hs : P.length ≤ s)
      (end' : s < P.length+h-1) (eq : w r = w s) : False := by
    rw [atP _ hr,arc _ (by omega)] at eq
    rcases only (i + Fin.ofNat n (s+1-P.length)) (eq ▸ List.getElem_mem hr) with e|e
    · have f := distinct (a:=s+1-P.length) (b:=0) (by omega) (by omega) (by simpa using e)
      omega
    · have f := distinct (by omega) small (e.trans arrive.symm);omega
  have step (r) (hr : P.length ≤ r+1) :
      G.Adj (w r) (v (i+Fin.ofNat n (r+2-P.length))) := by
    have f := vadj (i + Fin.ofNat n (r+1-P.length))
    rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega),
      show r+1-P.length+1=r+2-P.length by omega] at f
    rwa [arc _ hr]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro r _
    by_cases hr : r < P.length
    · rw [atP _ hr];exact inside _ (List.getElem_mem _)
    rw [arc _ (by omega)];exact vs _
  · intro r s hr hs e
    by_cases a : r < P.length
    · by_cases b : s < P.length
      · rw [atP _ a,atP _ b] at e
        exact nd.getElem_inj_iff.mp e
      exact False.elim (away r s a (by omega) hs e)
    by_cases b : s < P.length
    · exact False.elim (away s r b (by omega) hr e.symm)
    rw [arc r (by omega),arc s (by omega)] at e
    have := distinct (by omega) (by omega) (vi e)
    omega
  · intro r _
    by_cases e : r+1 < P.length
    · rw [atP _ (by omega),atP _ e]
      exact chain.getElem _ e
    rw [arc (r+1) (by omega)]
    exact step r (by omega)
  · have f := step (P.length+h-1-1) (by omega)
    rw [show P.length+h-1-1+2-P.length=h by omega,arrive] at f
    rwa [wh]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem parityShort (hz : 9 ≤ z) (wide : 2*z+2 ≤ n) (even : n % 2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ Long G z S)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) (ne : i ≠ j) :
    (j.val+P.length) % 2 = (i.val+1) % 2 := by
  have pos : 2 ≤ P.length := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    cases a with
    | nil => exact False.elim (ne (vi (Option.some.inj last).symm))
    | cons => simp
  have ineq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  let h := if i.val < j.val then j.val-i.val else j.val+n-i.val
  have ar : 0 < h ∧ h < n ∧ (i.val+h=j.val ∨ i.val+h=j.val+n) := by unfold h;split <;> omega
  by_contra wrong
  by_cases he : z+1 ≤ h
  · exact miss ⟨_,by omega,by omega,forwardShort G (by omega) vi vs vadj (by omega : 2 ≤ h) ar.2.1
      (move ar.2.1 ar.2.2) head last nd chain inside only⟩
  have rev := forwardShort G (by omega) vi vs vadj (by omega : 2 ≤ n-h) (by omega)
    (move (i:=j) (j:=i) (by omega : n-h < n) (by omega))
    (by rw [List.head?_reverse,last] : P.reverse.head? = some (v i))
    (by rw [List.getLast?_reverse,head]) (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun _ _ e => e.symm))
    (fun _ hm => inside _ (List.mem_reverse.mp hm))
    (fun t ht => (only t (List.mem_reverse.mp ht)).symm)
  rw [List.length_reverse] at rev
  exact miss ⟨_,by omega,by omega,rev⟩
end Arcs

section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem earShort [NeZero n] {v : Fin n → V}
    (hz : 9 ≤ z) (wide : 2*z+2 ≤ n) (even : n % 2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ Long G z S)
    (ts : T ⊆ S) (yt : univ.image v ⊆ T)
    (good : Good (cutGraph G f) T (univ.image v)) (col : ∀ i, f (v i) % 2=i.val % 2)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y) (ear : Ear G T S x y L) :
    (f x+L.length+1) % 2=f y % 2 := by
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  have chain : (a.reverse ++ (L ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have c : ([x] ++ (L ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp c
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have away : a.reverse.Disjoint L := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have away' : L.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have dis : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd away')
    (List.disjoint_append_right.mpr ⟨away,dis⟩)
  have inside : ∀ z ∈ a.reverse ++ (L ++ b), z ∈ S := by
    intro z hz
    simp only [List.mem_append,List.mem_reverse] at hz
    rcases hz with h|h|h
    · exact ts (ea.inside _ h)
    · exact (mem_sdiff.mp (ear.outside _ h)).1
    · exact ts (eb.inside _ h)
  have only : ∀ t, v t ∈ a.reverse ++ (L ++ b) → t=i ∨ t=j := by
    intro t ht
    have m : v t ∈ univ.image v := mem_image_of_mem _ (mem_univ t)
    simp only [List.mem_append,List.mem_reverse] at ht
    rcases ht with h|h|h
    · exact Or.inr (vi (Option.some.inj ((ea.interior _ h m).symm.trans al)))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ h)).2 (yt m))
    · exact Or.inl (vi (Option.some.inj ((eb.interior _ h m).symm.trans bl)))
  have par := parityShort G hz wide even vi vs vadj miss
    (by rw [List.head?_append,List.head?_reverse,al];rfl :
      (a.reverse ++ (L ++ b)).head?=some (v j))
    (by rw [List.getLast?_append,List.getLast?_append,bl];rfl)
    nd chain inside only ij
  rw [List.length_append,List.length_append,List.length_reverse] at par
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col i
  have cj := col j
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem forceShort [NeZero n] (hz : 9 ≤ z) (wide : 2*z+2 ≤ n) (even : n % 2=0)
    (ring : Occurs G S n) (odd : OddIn G S) (nc : NoCut G S) : Long G z S := by
  classical
  by_contra miss
  obtain ⟨v,vi,vs,vadj⟩ := ring
  let Y := univ.image v
  have size : 2 ≤ #Y := by
    unfold Y;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin];omega
  have sub : Y ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vs _
  let P := fun T => Y ⊆ T ∧ ∃ f : V → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i, f (v i) % 2=i.val % 2
  let c := fun x => if e : ∃ i, v i=x then e.choose.val else 0
  have py : P Y := by
    refine ⟨Subset.refl _,c,fun u hu w hw uw =>
      ⟨[u],[w],root _ hu,root _ hw,by simp [uw.symm]⟩,?_⟩
    intro i
    have e : ∃ j, v j=v i := ⟨i,rfl⟩
    simp only [c,dif_pos e,vi e.choose_spec]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    apply notCut G (f:=f) odd
    intro x hx y hy xy
    have ear : Ear G S S x y [] := ⟨by simp,by simp [xy],by simp⟩
    have par := earShort G hz wide even vi vs vadj miss (Subset.refl _) yt good col hx hy xy.ne ear
    simp only [List.length_nil] at par;omega
  obtain ⟨u,ut,w,wt,uw,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  have par := earShort G hz wide even vi vs vadj miss t yt good col ut wt uw h
  have out (r) (hr : r ∈ T) : r ∉ L :=
    fun m => (mem_sdiff.mp (h.outside _ m)).2 hr
  obtain ⟨g,eq,chain⟩ := paint G h.nd (out _ ut) (out _ wt) h.chain par
  have same : ∀ r ∈ T, g r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear (cutGraph G g) T U u w L := ⟨h.nd,chain,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (h.outside _ hz)).2⟩⟩
  have gu := extend _ (goodCopy G good same) tu yt ut wt uw ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i, g (v i) % 2=i.val % 2 := fun i => by
    rw [same _ (yt (mem_image_of_mem _ (mem_univ i))),col]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,g,gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact out a (equal.symm ▸ au) al
end Colouring

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem terminalShort (hz : 9 ≤ z) (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ z) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      z+1 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ z) < #S by omega)
  have dx : z < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < #(N G S x) by change 0 < d G S x;omega)
  obtain ⟨ys,xy⟩ := mem_filter.mp h
  have small : ok [x,y] := ⟨by simp [xy.ne],by simp [xy],by simp [xs,ys]⟩
  let P := fun j : Nat => ∃ L, ok L ∧ L.length = j
  obtain ⟨m,hm,hmx⟩ := exists_max_image ((range (#S+1)).filter P) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),[x,y],small,rfl⟩⟩
  have best (L : List V) (h : ok L) : L.length ≤ m :=
    hmx _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound L h)),L,h,rfl⟩)
  have m2 : 2 ≤ m := best _ small
  obtain ⟨L,ol,len⟩ := (mem_filter.mp hm).2
  have nz : L ≠ [] := by intro e;rw [e] at len;simp at len;omega
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ z+1 ≤ d G S a := by
    by_cases hd : z+1 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : z+1 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ z)⟩) _ (mem_filter.mpr
          ⟨ol.2.2 _ (List.getLast_mem nz),by omega⟩)
      rw [List.head_eq_getElem,List.getLast_eq_getElem] at e
      have := ol.1.getElem_inj_iff.mp e
      omega
    have or : ok L.reverse :=
      ⟨List.nodup_reverse.mpr ol.1,List.isChain_reverse.mpr (ol.2.1.imp fun _ _ e => e.symm),
        fun _ h => ol.2.2 _ (List.mem_reverse.mp h)⟩
    obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp (show L.reverse.head? = some (L.getLast nz) by
      rw [List.head?_reverse,List.getLast?_eq_getLast_of_ne_nil nz])
    exact ⟨_,t,et ▸ or,by rw [← et,List.length_reverse,len],endhigh⟩
  let p := fun i : Nat => (a::r)[i]?.getD a
  have atI (i : Nat) (hi : i < m) : p i = (a::r)[i]'(by omega) := by
    simp [p,List.getElem?_eq_getElem (show i < (a::r).length by omega)]
  have z : p 0 = a := rfl
  refine ⟨m,p,by omega,?_,?_,?_,?_⟩
  · intro i hi; rw [atI i hi]; exact good.2.2 _ (List.getElem_mem _)
  · intro i j hi hj e; rw [atI i hi,atI j hj] at e; exact good.1.getElem_inj_iff.mp e
  · intro i hi; rw [atI i (by omega),atI _ hi]; exact good.2.1.getElem _ (by omega)
  · have sub : N G S a ⊆ ((range m).filter fun i => G.Adj (p 0) (p i)).image p := by
      intro b hb
      obtain ⟨bs,ab⟩ := mem_filter.mp hb
      have bm : b ∈ a :: r := by
        by_contra no
        have hh := best (b::a::r) ⟨List.nodup_cons.mpr ⟨no,good.1⟩,
          List.IsChain.cons_cons ab.symm good.2.1,by
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · exact bs
            · exact good.2.2 _ ht⟩
        rw [List.length_cons,eq] at hh;omega
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp bm
      have im : i < m := by omega
      have ep : p i = b := (atI i im).trans e
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr im,by rwa [ep,z]⟩,ep⟩
    exact deg.trans ((card_le_card sub).trans card_image_le)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem longShort (hz : 9 ≤ z) (zo : z % 2=1) (hk : z ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) : Long G z S := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ z) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminalShort G hz (by omega) b
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change z+1 ≤ #I at many
    omega
  have pos (i) (hi : i ∈ I) : 0 < i := by
    by_contra! h
    have adj := (mem_filter.mp hi).2
    exact adj.ne (congrArg p (by omega : 0=i))
  have bound (i) (hi : i ∈ I) : (i % 2=0 → i ≤ z-1) ∧ (i % 2=1 → i ≤ 2*z-1) := by
    by_cases h : i ≤ 1
    · omega
    obtain ⟨r,a⟩ := mem_filter.mp hi
    have cyc := chord G mem inj step le_rfl (by omega : 1 < i) (mem_range.mp r) (step 0 d1) a
    constructor
    · intro e
      by_contra hh
      exact miss ⟨_,by omega,by omega,cyc⟩
    intro e
    by_contra hh
    have : NeZero (i-1+2) := ⟨by omega⟩
    exact miss (forceShort G hz (by omega) (by omega) cyc odd nc)
  let f := fun i : ℕ => if i % 2 = 0 then i+z else i
  have sep (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (diff : i+z=j) : False := by
    have cyc := chord G mem inj step (pos i hi) (by omega : i < j)
      (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have distinct : Set.InjOn f I := by
    intro i hi j hj eq
    unfold f at eq
    split_ifs at eq
    · omega
    · exact False.elim (sep i j hi hj eq)
    · exact False.elim (sep j i hj hi eq.symm)
    · exact eq
  let g := fun i => f i / 2
  have info (i : ℕ) (hi : i ∈ I) : f i % 2 = 1 ∧ f i < 2*z := by
    have := bound i hi
    unfold f
    split <;> omega
  have injg : Set.InjOn g I := by
    intro i hi j hj eq
    unfold g at eq
    have := info i hi
    have := info j hj
    apply distinct hi hj
    omega
  have sub : I.image g ⊆ range z := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    have := info i hi
    unfold g
    omega
  have val := card_le_card sub
  rw [card_range,card_image_of_injOn injg] at val
  exact (show z+1 ≤ #I from many).not_gt (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pick {P : Finset ℕ} {a : ℕ} (le : a+1 ≤ #P) :
    ∃ i ∈ P, ∃ Q ⊆ P, a ≤ #Q ∧ ∀ j ∈ Q, i < j := by
  have ne := card_pos.mp (show 0 < #P by omega)
  let i := P.min' ne
  have hi : i ∈ P := min'_mem P ne
  refine ⟨i,hi,P.erase i,erase_subset ..,by rw [card_erase_of_mem hi];omega,?_⟩
  intro j hj
  obtain ⟨x,y⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (min'_le P j y) (Ne.symm x)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem five {P : Finset ℕ} (hz : 9 ≤ z) (zu : z ≤ 13) (hl : 2*z+5 ≤ l)
    (odd : l % 2=1) (zo : z % 2=1) (sub : P ⊆ range l)
    (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
      (2 ≤ j-i → l-z < 2*(j-i)) ∧ (2 ≤ l-(j-i) → l-z < 2*(l-(j-i)))) :
    Finset.card P ≤ 4 := by
  by_contra! big
  obtain ⟨a,ha,A,ap,na,ua⟩ := pick (a:=4) big
  obtain ⟨b,hb,B,ba,nb,ub⟩ := pick (a:=3) na
  obtain ⟨c,hc,C,cb,nc,uc⟩ := pick (a:=2) nb
  obtain ⟨d,hd,D,dc,nd,ud⟩ := pick (a:=1) nc
  obtain ⟨e,he⟩ := card_pos.mp nd
  have ab := ua _ hb
  have bc := ub _ hc
  have cd := uc _ hd
  have de := ud _ he
  have bp := ap hb
  have cp := ap (ba hc)
  have dp := ap (ba (cb hd))
  have ep := ap (ba (cb (dc he)))
  have el := mem_range.mp (sub ep)
  have s1 := (gap _ ha _ cp (by omega)).1 (by omega)
  have s2 := (gap _ bp _ dp (by omega)).1 (by omega)
  have s3 := (gap _ cp _ ep (by omega)).1 (by omega)
  have s4 := (gap _ ha _ dp (by omega)).2 (by omega)
  have s5 := (gap _ bp _ ep (by omega)).2 (by omega)
  have g1 := (gap _ ha _ bp ab).1
  have g2 := (gap _ bp _ cp bc).1
  have g3 := (gap _ cp _ dp cd).1
  have g4 := (gap _ dp _ ep de).1
  have g5 := (gap _ ha _ ep (by omega)).2
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem two {P : Finset ℕ} (hl : 5 ≤ l) (sub : P ⊆ range l)
    (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
      (2 ≤ j-i → l < 2*(j-i)) ∧ (2 ≤ l-(j-i) → l < 2*(l-(j-i)))) :
    Finset.card P ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha,A,ap,na,ua⟩ := pick (a:=2) big
  obtain ⟨b,hb,B,ba,nb,ub⟩ := pick (a:=1) na
  obtain ⟨c,hc⟩ := card_pos.mp nb
  have ab := ua _ hb
  have bc := ub _ hc
  have bp := ap hb
  have cp := ap (ba hc)
  have cl := mem_range.mp (sub cp)
  have s := gap _ ha _ bp ab
  have t := gap _ bp _ cp bc
  have u := gap _ ha _ cp (by omega)
  omega

section Chord
variable [NeZero l] {f : Fin l → V}

omit [NeZero l] [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem splice {p : ℕ → V} {d j : ℕ}
    (mem : ∀ i, p i ∈ S) (inj : ∀ i h, i < l → h < l → p i = p h → i = h)
    (edge : ∀ i, G.Adj (p i) (p (i+1))) (wrap : p l = p 0)
    (hz : 9 ≤ z) (hl : 2*z+5 ≤ l) (odd : l % 2=1)
    (hd : 2 ≤ d) (du : d < z) (hj : 2 ≤ j) (ju : 2*j ≤ l-z ∨ (d ≤ 4 ∧ 2*j ≤ l))
    (x : G.Adj (p 0) (p d)) (y : G.Adj (p j) (p (j+d)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q % 2=1 → ¬Occurs G S q) : False := by
  let a := min j d
  let b := max j d
  let m := l-2*a+2
  let r := b-a+1
  have geom : 2 ≤ a ∧ 1 ≤ r ∧ r+1 < m ∧ m < l ∧ z+2 ≤ m ∧ m % 2=1 ∧
      j+d = r+1+2*a-2 ∧ ((j ≤ d ∧ a=j ∧ b=d) ∨ (d < j ∧ a=d ∧ b=j)) := by
    unfold m r a b;omega
  let u := fun i : ℕ => if i = 0 then 0 else if i ≤ r then
    (if j ≤ d then d+1-i else i+d-1) else i+2*a-2
  have bounds (i : ℕ) (hi : i < m) :
      (i = 0 ∧ u i = 0) ∨
      (1 ≤ i ∧ i ≤ r ∧ a ≤ u i ∧ u i ≤ b ∧
        ((j ≤ d ∧ u i = d+1-i) ∨ (d < j ∧ u i = i+d-1))) ∨
      (r < i ∧ j+d ≤ u i ∧ u i = i+2*a-2 ∧ u i < l) := by
    unfold r m at *
    unfold u r
    split_ifs <;> omega
  apply minimal m (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=fun i => p (u i)) (fun _ _ => mem _) ?_ ?_ ?_
  · intro i h hi hh eq
    have one := bounds i hi
    have two := bounds h hh
    have := inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi
    have cur := bounds i (by omega)
    have suc := bounds (i+1) hi
    by_cases z : i = 0
    · rw [show u i=0 by omega, show u (i+1)=d by omega]
      exact x
    by_cases e : i = r
    · rw [show u i=j by unfold r at e;omega,show u (i+1)=j+d by omega]
      exact y
    rcases show u (i+1)=u i+1 ∨ u i=u (i+1)+1 by omega with h|h
    · rw [h];exact edge _
    rw [h];exact (edge _).symm
  · have endpos := bounds (m-1) (by omega)
    have t : u (m-1) = l-1 := by unfold m at endpos ⊢;omega
    rw [t,show u 0=0 by simp [u]]
    simpa [show l-1+1=l by omega,wrap] using edge (l-1)

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shift {a : Fin l} (hl : 5 ≤ l) (fi : Function.Injective f)
    (fe : ∀ i, G.Adj (f i) (f (next i))) :
    let p := fun i => f (a + Fin.ofNat l i)
    (∀ i h, i < l → h < l → p i = p h → i = h) ∧
    (∀ i, G.Adj (p i) (p (i+1))) ∧ p l = p 0 := by
  refine ⟨?_,?_,by simp⟩
  · intro i h hi hh eq
    have u := congrArg Fin.val (add_left_cancel (fi eq))
    change i % l=h % l at u
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hh] using u
  · intro i
    dsimp only
    rw [ofSucc (by omega : 2 ≤ l),← add_assoc,← next_eq_add_one (by omega : 2 ≤ l)]
    exact fe _

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem wrap (a : Fin l) {i : ℕ} (h : i ≤ l) :
    a + Fin.ofNat l i + Fin.ofNat l (l-i) = a := by
  rw [add_assoc,← ofAdd,Nat.add_sub_of_le h]
  simp

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sparse (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z % 2=1) (hl : 2*z+5 ≤ l) (lo : l % 2 = 1) (r : ℕ) (strong : Prop) [Decidable strong]
    (P : Fin l → Prop) [DecidablePred P]
    (conflict : ∀ a, P a → ∀ j, 2 ≤ j → 2*j ≤ (if strong then l else l-z) → P (a + Fin.ofNat l (r*j)) → False) :
    #((range l).filter fun i => P (Fin.ofNat l (r*i))) ≤ (if strong then 2 else 4) := by
  have pack (P : Finset ℕ) (sub : P ⊆ range l)
      (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
        (2 ≤ j-i → (if strong then l else l-z) < 2*(j-i)) ∧
        (2 ≤ l-(j-i) → (if strong then l else l-z) < 2*(l-(j-i)))) :
      Finset.card P ≤ (if strong then 2 else 4) := by
    by_cases h : strong
    · simp only [if_pos h] at gap ⊢
      exact two (by omega) sub gap
    simp only [if_neg h] at gap ⊢
    exact five hz zu hl lo zo sub gap
  apply pack _ (filter_subset ..)
  intro i hi j hj lt
  obtain ⟨ri,pi⟩ := mem_filter.mp hi
  obtain ⟨rj,pj⟩ := mem_filter.mp hj
  have jl := mem_range.mp rj
  have add : Fin.ofNat l (r*i) + Fin.ofNat l (r*(j-i)) = Fin.ofNat l (r*j) := by
    rw [←ofAdd,← Nat.mul_add,Nat.add_sub_of_le lt.le]
  constructor
  · intro h
    by_contra! bad
    exact conflict _ pi _ h bad (add.symm ▸ pj)
  · intro h
    by_contra! bad
    apply conflict _ pj _ h bad
    rw [←add,add_assoc,←ofAdd,← Nat.mul_add,Nat.add_sub_of_le (by omega : j-i ≤ l)]
    have zero : Fin.ofNat l (r*l) = 0 := by
      apply Fin.ext
      simp
    rwa [zero,add_zero]

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem starts (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z % 2=1) (hl : 2*z+5 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q % 2=1 → ¬Occurs G S q)
    {d : ℕ} (hd : 2 ≤ d) (du : d < z) :
    #((range l).filter fun i =>
      G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))) ≤ (if d ≤ 4 then 2 else 4) := by
  let P := fun a : Fin l => G.Adj (f a) (f (a+Fin.ofNat l d))
  suffices #((range l).filter fun i => P (Fin.ofNat l (1*i))) ≤ (if d ≤ 4 then 2 else 4) by simpa [P] using this
  apply sparse hz zu zo hl lo 1 (d ≤ 4) P
  intro a ha j hj ju h
  obtain ⟨inj,edge,w⟩ := shift G (a:=a) (by omega) fi fe
  apply splice G (fun i => fm (a + Fin.ofNat l i)) inj edge w hz hl lo hd du hj (by split at ju <;> omega) _ _ minimal
  · simpa [P] using ha
  · simpa only [P,one_mul,ofAdd,add_assoc] using h

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem outsideConflict (hz : 9 ≤ z) (hl : 2*z+5 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q % 2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C)
    (a : Fin l) (xa : G.Adj x (f a)) (j : ℕ) (hj : 2 ≤ j) (ju : 2*j ≤ l-z)
    (xb : G.Adj x (f (a + Fin.ofNat l (2*j)))) : False := by
  let b := a + Fin.ofNat l (2*j)
  let p := fun i => f (b + Fin.ofNat l i)
  let m := l-2*j
  let v := fun i => if i = m+1 then x else p i
  obtain ⟨inj,edge,_⟩ := shift G (a:=b) (by omega) fi fe
  have ne (i : ℕ) : x ≠ p i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ fm _)
  have ge : z ≤ m ∧ m+2 < l ∧ (m+2) % 2=1 := by unfold m;omega
  apply minimal (m+2) (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=v) ?_ ?_ ?_ ?_
  · intro i hi
    unfold v
    split
    · exact (mem_sdiff.mp hx).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold v at eq
    split_ifs at eq
    · omega
    · exact False.elim (ne _ eq)
    · exact False.elim (ne _ eq.symm)
    · exact inj i j (by omega) (by omega) eq
  · intro i hi
    by_cases last : i = m
    · subst i
      simpa [v,p,b,m,wrap a (by omega : 2*j ≤ l)] using
        (show G.Adj (p m) x by unfold p b m;rw [wrap a (by omega)]; exact xa.symm)
    simpa [v,p,last,show i ≠ m+1 by omega] using edge i
  · simpa [v,p,b] using xb

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem exterior (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z % 2=1) (hl : 2*z+5 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S) (hC : #C=l)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q % 2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 4 := by
  let g := fun i => f (Fin.ofNat l (2*i))
  have distinct : Set.InjOn g (range l) := by
    intro i hi j hj eq
    have u : 2*i ≡ 2*j [MOD l] := congrArg Fin.val (fi eq)
    have cp : l.Coprime 2 := Nat.coprime_two_right.mpr ⟨l/2,by omega⟩
    exact (Nat.ModEq.cancel_left_of_coprime cp u).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have eq : C = (range l).image g := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy;obtain ⟨i,_,rfl⟩ := mem_image.mp hy;exact fm _
    rw [card_image_of_injOn distinct,card_range,hC]
  unfold d N
  rw [eq,filter_image,card_image_of_injOn (distinct.mono (filter_subset _ _))]
  apply sparse hz zu zo hl lo 2 False (fun a => G.Adj x (f a))
  simp only [if_neg (not_false)]
  exact outsideConflict G hz hl lo fi fm sub fe minimal hx

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem internal (hz : 9 ≤ z) (zu : z ≤ 13) (zo : z % 2=1) (hl : 2*z+5 ≤ l) (lo : l % 2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, z+2 ≤ q → q < l → q % 2=1 → ¬Occurs G S q) :
    edges G (univ.image f) ≤ l+(2*z-6) := by
  let C := univ.image f
  let A := fun d => (range l).filter fun i =>
    G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))
  let F := fun d => (A d).image fun i =>
    (f (Fin.ofNat l i),f (Fin.ofNat l i + Fin.ofNat l d))
  let D := (range (z/2)).biUnion fun i => F (2*(i+1))
  let E := F (l-1) ∪ D
  have sz : #E ≤ l+(2*z-6) := by
    have lim : #D ≤ 2*z-6 := by
      refine card_biUnion_le.trans ?_
      have bd : (∑ i ∈ range (z/2), #(F (2*(i+1)))) ≤
          ∑ i ∈ range (z/2), (if 2*(i+1) ≤ 4 then 2 else 4 : ℕ) :=
        sum_le_sum fun i hi => card_image_le.trans
          (starts G hz zu zo hl lo fi fm fe minimal (by omega) (by have := mem_range.mp hi;omega))
      apply bd.trans
      rcases show z=9 ∨ z=11 ∨ z=13 by omega with rfl|rfl|rfl <;> decide +kernel
    have b : #(F (l-1)) ≤ l := card_image_le.trans ((card_filter_le ..).trans (card_range _).le)
    exact (card_union_le ..).trans (Nat.add_le_add b lim)
  have directed (a : Fin l) (d : ℕ) (du : d < l) (even : d % 2=0)
      (edge : G.Adj (f a) (f (a + Fin.ofNat l d))) :
      (f a, f (a + Fin.ofNat l d)) ∈ E := by
    have val : Fin.ofNat l a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have self : (f a, f (a + Fin.ofNat l d)) ∈ F d := mem_image.mpr
      ⟨a.val,mem_filter.mpr ⟨mem_range.mpr a.isLt,by rwa [val]⟩,by rw [val]⟩
    by_cases h : d = l-1
    · subst d;exact mem_union_left _ self
    have pos : d ≠ 0 := by intro e;subst d;simp at edge
    have small : d < z := by
      by_contra! bad
      obtain ⟨inj,flow,_⟩ := shift G (a:=a) (by omega) fi fe
      apply minimal (d+1) (by omega) (by omega) (by omega)
      refine occurs_nat G (w:=fun i => f (a+Fin.ofNat l i)) (fun _ _ => fm _)
        (fun i j hi hj => inj i j (by omega) (by omega)) (fun i _ => flow i) ?_
      simpa using edge.symm
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨d/2-1,mem_range.mpr (by omega),by rwa [show 2*(d/2-1+1)=d by omega]⟩)
  let P := (C ×ˢ C).filter fun q => G.Adj q.1 q.2
  have cover : P ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨xy,e⟩ := mem_filter.mp h
    obtain ⟨xx,yy⟩ := mem_product.mp xy
    obtain ⟨a,_,rfl⟩ := mem_image.mp xx
    obtain ⟨b,_,rfl⟩ := mem_image.mp yy
    change G.Adj (f a) (f b) at e
    let d := (b-a).val
    have du : d < l := (b-a).isLt
    have v : a + Fin.ofNat l d = b := by
      rw [show Fin.ofNat l d = b-a from Fin.ext (Nat.mod_eq_of_lt du)]
      exact add_sub_cancel _ _
    have pos : d ≠ 0 := by
      intro h
      rw [h] at v
      simp at v
      exact e.ne (congrArg f v)
    by_cases even : d % 2=0
    · exact mem_union_left _ (by simpa only [v] using directed a d du even (by rwa [v]))
    have w : b + Fin.ofNat l (l-d) = a := by rw [←v];exact wrap a du.le
    exact mem_union_right _ (mem_image.mpr
      ⟨(f b,f a),by simpa only [w] using directed b (l-d) (by omega) (by omega) (by rw [w];exact e.symm),rfl⟩)
  have eq : #P = 2*edges G C := by
    unfold P
    rw [card_filter,sum_product,←hand]
    simp only [d,N,card_filter]
  have card := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add sz (card_image_le.trans sz))
  change edges G C ≤ l+(2*z-6)
  omega
end Chord

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem seed12 (hk : 12 ≤ k) (up : k ≤ 15) (sz : #S ≤ 8*k+1) (ht : t ≤ 1) (attached : t=1 → #S ≤ 4*k+2)
    (block : blockStrict G k t S)
    (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, (if k ≤ 13 then 13 else 15) ≤ l ∧ l+2 ≤ 2*k+1 ∧ l % 2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  let z := if k ≤ 13 then 11 else 13
  have hz : 9 ≤ z := by unfold z;split <;> omega
  have zu : z ≤ 13 := by unfold z;split <;> omega
  have zo : z % 2=1 := by unfold z;split <;> omega
  have zk : z < k := by unfold z;split <;> omega
  have long := longShort G hz zo (by omega) low odd nc
  let P := fun j => z+2 ≤ j ∧ j % 2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,lo,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have hl : 2*z+5 ≤ l := by omega
    have minimal (j : ℕ) (hj : z+2 ≤ j) (small : j < l) (o : j % 2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    let _ : NeZero l := ⟨by omega⟩
    obtain ⟨f,fi,fm,fe⟩ := cycle
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
    have hC : #C = l := by simp [C,card_image_of_injective _ fi]
    have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
    have e : edges G C ≤ l+(2*z-6) := internal G hz zu zo hl lo fi fm fe minimal
    have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*4 := by
      unfold OddGeneral.contacts
      calc
        _ ≤ ∑ _ ∈ S \ C, 4 := sum_le_sum fun _ hx =>
          exterior G hz zu zo hl lo fi inn sub hC fe minimal hx
        _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
    have h := (demands G block sub (by omega)).1
    rw [hC] at h
    have ex := Nat.mul_le_mul_left k ht
    have diff := card_le_card sub
    have extra : t=0 ∨ t=1 ∧ #S ≤ 4*k+2 := by
      by_cases p : t=1
      · exact Or.inr ⟨p,attached p⟩
      exact Or.inl (by omega)
    unfold z at *
    rcases show k=12 ∨ k=13 ∨ k=14 ∨ k=15 by omega with rfl|rfl|rfl|rfl <;>
      (split_ifs at e <;> omega)
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  refine ⟨j,?_,b,by omega,d,e⟩
  unfold z at *
  split_ifs at large ⊢ <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem gap9 {a : ℕ} (hk : 10 ≤ k) (up : k ≤ 11) (cap : #S ≤ 8*k+1)
    (ak : k ≤ a) (room : 4*#S+12 ≤ (a+3)*(2*k+3))
    (st : strict G a S) (odd : OddIn G S) (avoid : ¬Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 11 ≤ l ∧ l % 2=1 ∧ l+1 ≤ 2*k ∧ #C=l ∧
      Occurs G C l ∧ ¬Occurs G S (l+2) := by
  classical
  let P := fun l => 11 ≤ l ∧ l % 2=1 ∧ Occurs G S l
  have long : ∃ l, P l := by
    by_cases yes : Occurs G S (2*a+1)
    · exact ⟨_,by omega,by omega,yes⟩
    obtain ⟨T,t,ts,_,_,_,_,_,low,ot,nc⟩ :=
      OddBlock.extract G (by omega) (by omega) st odd yes
    obtain ⟨j,hj,o,f,fi,fm,fe⟩ := longShort G le_rfl (by decide) (by omega) low ot nc
    exact ⟨j,hj,o,f,fi,fun i => ts (fm i),fe⟩
  let l := Nat.find long
  have p : P l := Nat.find_spec long
  obtain ⟨large,lo,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have hl : 2*9+5 ≤ l := by omega
    have minimal (j : ℕ) (hj : 11 ≤ j) (small : j < l) (o : j % 2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    let _ : NeZero l := ⟨by omega⟩
    obtain ⟨f,fi,fm,fe⟩ := cycle
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
    have hC : #C = l := by simp [C,card_image_of_injective _ fi]
    have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
    have e : edges G C ≤ l+12 := internal G le_rfl (by decide) (by decide) hl lo fi fm fe minimal
    have d : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*4 := by
      unfold OddGeneral.contacts
      calc
        _ ≤ ∑ _ ∈ S \ C, 4 := sum_le_sum fun _ hx =>
          exterior G le_rfl (by decide) (by decide) hl lo fi inn sub hC fe minimal hx
        _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
    have h := (demands G (strict_block G st) sub (by omega)).1
    rw [hC,mul_zero] at h
    have cost := room.trans (Nat.mul_le_mul_left (a+3) (show 2*k+3 ≤ l by omega))
    rw [Nat.add_mul] at cost
    have le := card_le_card sub
    omega
  obtain ⟨j,u,v,o,⟨f,fi,fm,fe⟩,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
  exact ⟨j,C,sub,by omega,by omega,by omega,by simp [C,card_image_of_injective _ fi],
    ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩,e⟩

end Erdos556.OddTeenSeed
end
