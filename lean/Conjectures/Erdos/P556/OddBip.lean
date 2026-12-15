import Conjectures.Erdos.P556.OddLong
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- NineEarLoss
section
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B H L R Z : Mask 33}
variable {n q : Nat} {v : Nat → Vertex 33} {x a d : Vertex 33}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem flipPath (p : PathOn c g B a d q) : PathOn c g B d a q := by
  obtain ⟨T,nd,sub,len,h,t,e⟩ := p
  refine ⟨T.reverse,by simpa using nd,fun _ m => sub (List.mem_reverse.mp m),by simpa using len,
    by simpa using t,by simpa using h,List.isChain_reverse.mpr ?_⟩
  exact e.imp (fun i j a => (c.symmetric j i).trans a)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem flipSetup (s : Setup c g B L R) : Setup c g B R L := by
  refine ⟨s.dense,s.target,s.opt,?_,?_,s.fr,s.fl,?_,?_,?_,s.strict,s.degree,?_⟩
  · intro i m
    exact Bool.eq_false_iff.mpr (fun k => Bool.false_ne_true ((s.ap _ k).symm.trans m))
  · rw [←s.union]
    funext i
    simp [join,Bool.or_comm]
  · rw [s.el]
    apply List.countP_congr
    intro i _
    simp [across,Bool.or_comm]
  · rw [Nat.add_comm,s.split]
  · rw [Nat.mul_comm]
    exact s.bound
  · exact s.range.imp_right (fun h => ⟨h.1,h.2.2,h.2.1⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem balanced (s : Setup c g B L R) :
    size L * size R ≤ size B * size B / 4 := by
  rw [s.split]
  generalize size L = a
  generalize size R = b
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem badCount (s : Setup c g B L R)
    {T : List (Vertex 33 × Vertex 33)} (nd : T.Nodup)
    (bad : ∀ i j, (i,j) ∈ T → i ∈ verts L ∧ j ∈ verts R ∧ c.color i j ≠ g) :
    e c g B + T.length ≤ size B * size B / 4 := by
  let U := verts L ×ˢ verts R
  let p := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  have sub : T ⊆ U.filter (fun q => !p q) := by
    rintro ⟨i,j⟩ m
    obtain ⟨u,w,t⟩ := bad _ _ m
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨u,w⟩,by simp [p,t]⟩
  apply le_trans _ (balanced s)
  rw [s.el,cutProduct c g s.ap,List.countP_eq_length_filter]
  have len := (List.filter_append_perm p U).length_eq
  rw [List.length_append] at len
  have total : U.length = size L * size R := by unfold U; rw [List.length_product,verts_length,verts_length]
  rw [←total,←len]
  exact Nat.add_le_add_left (nd.length_le_of_subset sub) _

private def nbr (c : Coloring 33) (g : Color) (a : Vertex 33)
    (U : List (Vertex 33)) := U.filter (fun y => decide (c.color a y = g))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem degree (s : Setup c g B L R) (ha : a ∈ verts L) :
    5 ≤ (nbr c g a (verts R)).length := by
  have m : a ∈ verts B := by rw [←s.union]; simp [join,mem_verts.mp ha]
  have d := s.degree _ m
  rw [contacts,List.countP_eq_length_filter] at d
  apply le_trans d
  apply ((distinctVerts (dropOne B a)).filter _).length_le_of_subset
  intro i hi
  obtain ⟨u,w⟩ := List.mem_filter.mp hi
  have t := mem_verts.mp u
  simp only [dropOne,Bool.and_eq_true,decide_eq_true_eq] at t
  have h := t.1
  rw [←s.union] at h
  simp only [join,Bool.or_eq_true] at h
  exact List.mem_filter.mpr ⟨mem_verts.mpr (h.resolve_left (fun l =>
    s.fl _ ha _ (mem_verts.mpr l) (Ne.symm t.2) (of_decide_eq_true w))),w⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem sep (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R) :
    a ≠ d := by
  rintro rfl
  exact Bool.false_ne_true ((s.ap _ (mem_verts.mp ha)).symm.trans (mem_verts.mp hd))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem inB (s : Setup c g B L R) (ha : a ∈ verts L) : a ∈ verts B := by
  rw [←s.union]
  simp [join,mem_verts.mp ha]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lossOne (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R)
    (no : ¬ PathOn c g B a d 2) : e c g B + 1 ≤ size B * size B / 4 := by
  have miss : c.color a d ≠ g := by
    intro m
    refine no ⟨[a,d],by simp [sep s ha hd],?_,rfl,rfl,rfl,by simp [m]⟩
    simp [List.cons_subset,inB s ha,inB (flipSetup s) hd]
  apply badCount s (T := [(a,d)]) (by simp)
  rintro i j m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  exact ⟨ha,hd,miss⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lossTwo (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts L)
    (ne : a ≠ d) (no : ¬ PathOn c g B a d 3) :
    e c g B + 10 ≤ size B * size B / 4 := by
  let A := nbr c g a (verts R)
  let D := nbr c g d (verts R)
  have m : ∀ y ∈ verts R, c.color a y = g → c.color d y = g → False := by
    intro y hy u w
    have e := (c.symmetric _ _).trans w
    refine no ⟨[a,y,d],by simp [sep s ha hy,ne,(sep s hd hy).symm],?_,rfl,rfl,rfl,by simp [u,e]⟩
    simp [List.cons_subset,inB s ha,inB s hd,inB (flipSetup s) hy]
  let T := ([d] ×ˢ A) ++ ([a] ×ˢ D)
  have nd : T.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_singleton _).product ((distinctVerts _).filter _),
      (List.nodup_singleton _).product ((distinctVerts _).filter _),?_⟩
    rintro ⟨i,j⟩ u z w rfl
    exact ne ((List.mem_singleton.mp (List.mem_product.mp w).1).symm.trans
      (List.mem_singleton.mp (List.mem_product.mp u).1))
  have len : 10 ≤ T.length := by
    rw [show T.length = A.length + D.length by
      simp only [T,List.length_append,List.length_product,List.length_singleton,Nat.one_mul]]
    exact Nat.add_le_add (degree s ha) (degree s hd)
  apply le_trans (Nat.add_le_add_left len _)
  apply badCount s nd
  intro i j t
  rcases List.mem_append.mp t with u|w
  · obtain ⟨l,r⟩ := List.mem_product.mp u
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨jR,e⟩ := List.mem_filter.mp r
    exact ⟨hd,jR,m j jR (of_decide_eq_true e)⟩
  · obtain ⟨l,r⟩ := List.mem_product.mp w
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨jR,e⟩ := List.mem_filter.mp r
    exact ⟨ha,jR,fun f => m j jR f (of_decide_eq_true e)⟩

private def miss (c : Coloring 33) (g : Color) (a : Vertex 33)
    (U : List (Vertex 33)) := U.filter (fun y => !decide (c.color a y = g))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem trim (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R) :
    let X := (verts R).erase d
    4 ≤ (nbr c g a X).length ∧
    (nbr c g a X).length + (miss c g a X).length + 1 = size R := by
  intro X
  have big := degree s ha
  have sub : (nbr c g a (verts R)).erase d ⊆ nbr c g a X := by
    intro y m
    obtain ⟨ne,z⟩ := (((distinctVerts R).filter _).mem_erase_iff.mp m)
    obtain ⟨t,e⟩ := List.mem_filter.mp z
    exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne ne).mpr t,e⟩
  have high := (((distinctVerts R).filter _).erase _).length_le_of_subset sub
  change ((nbr c g a (verts R)).erase d).length ≤ (nbr c g a X).length at high
  have len := (List.filter_append_perm (fun y => decide (c.color a y = g)) X).length_eq
  rw [List.length_append] at len
  change (nbr c g a X).length + (miss c g a X).length = X.length at len
  refine ⟨?_,?_⟩
  · by_cases m : d ∈ nbr c g a (verts R)
    · rw [List.length_erase_of_mem m] at high
      omega
    · rw [List.erase_of_not_mem m] at high
      omega
  · rw [len,List.length_erase_of_mem hd,verts_length]
    have pos := List.length_pos_of_mem hd
    rw [verts_length] at pos
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lossThree (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R)
    (no : ¬ PathOn c g B a d 4) : e c g B + (size B+6) ≤ size B * size B / 4 := by
  let X := (verts R).erase d
  let Y := (verts L).erase a
  let A := nbr c g a X
  let D := nbr c g d Y
  let M := miss c g a X
  let N := miss c g d Y
  let T := ([a] ×ˢ M) ++ ((N ×ˢ [d]) ++ (D ×ˢ A))
  have xy : ∀ j ∈ X, j ≠ d ∧ j ∈ verts R := fun _ t => (distinctVerts R).mem_erase_iff.mp t
  have yx : ∀ i ∈ Y, i ≠ a ∧ i ∈ verts L := fun _ t => (distinctVerts L).mem_erase_iff.mp t
  have nx : X.Nodup := (distinctVerts _).erase _
  have ny : Y.Nodup := (distinctVerts _).erase _
  have nd : T.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_singleton _).product (nx.filter _),
      List.nodup_append.mpr ⟨(ny.filter _).product (List.nodup_singleton _),
        (ny.filter _).product (nx.filter _),?_⟩,?_⟩
    · rintro ⟨i,j⟩ u z w rfl
      exact (xy _ (List.mem_filter.mp (List.mem_product.mp w).2).1).1
        (List.mem_singleton.mp (List.mem_product.mp u).2)
    · rintro ⟨i,j⟩ u z w rfl
      have ia := List.mem_singleton.mp (List.mem_product.mp u).1
      rcases List.mem_append.mp w with t|t
      · exact (yx _ (List.mem_filter.mp (List.mem_product.mp t).1).1).1 ia
      · exact (yx _ (List.mem_filter.mp (List.mem_product.mp t).1).1).1 ia
  have len : size B + 6 ≤ T.length := by
    obtain ⟨a4,ar⟩ : 4 ≤ A.length ∧ A.length + M.length + 1 = size R := trim s ha hd
    obtain ⟨d4,dl⟩ : 4 ≤ D.length ∧ D.length + N.length + 1 = size L :=
      trim (flipSetup s) hd ha
    have e := Nat.mul_le_mul_right A.length d4
    have f := Nat.mul_le_mul_left 4 a4
    have k : D.length + A.length + 8 ≤ D.length * A.length := by
      have b := Nat.mul_le_mul_left D.length a4
      omega
    simp only [s.split,T,List.length_append,List.length_product,List.length_singleton,
      Nat.one_mul,Nat.mul_one]
    omega
  apply le_trans (Nat.add_le_add_left len _)
  apply badCount s nd
  intro i j t
  rcases List.mem_append.mp t with t|t
  · obtain ⟨l,r⟩ := List.mem_product.mp t
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨m,e⟩ := List.mem_filter.mp r
    exact ⟨ha,(xy _ m).2,by simpa using e⟩
  rcases List.mem_append.mp t with t|t
  · obtain ⟨l,r⟩ := List.mem_product.mp t
    obtain rfl := List.mem_singleton.mp r
    obtain ⟨m,e⟩ := List.mem_filter.mp l
    exact ⟨(yx _ m).2,hd,by rw [c.symmetric]; simpa using e⟩
  obtain ⟨l,r⟩ := List.mem_product.mp t
  obtain ⟨u,e⟩ := List.mem_filter.mp l
  obtain ⟨w,f⟩ := List.mem_filter.mp r
  obtain ⟨ia,iL⟩ := yx _ u
  obtain ⟨jd,jR⟩ := xy _ w
  refine ⟨iL,jR,?_⟩
  intro ij
  have ji := (c.symmetric _ _).trans ij
  have aj : c.color a j = g := of_decide_eq_true f
  have id : c.color i d = g := (c.symmetric _ _).trans (of_decide_eq_true e)
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,by simp [aj,ji,id]⟩
  · simp [sep s ha jR,ia.symm,sep s ha hd,(sep s iL jR).symm,jd,sep s iL hd]
  · simp [List.cons_subset,inB s ha,inB (flipSetup s) jR,inB s iL,inB (flipSetup s) hd]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Shortest.noComplement (h : Shortest c g B H L n v)
    (avoid : ¬HasMonoCycle c 9) (lo : 2 ≤ n) (total : q+n = 10) :
    ¬PathOn c g B (v 0) (v n) q := by
  intro path
  let W := interiorList n v
  have len : W.length = n-1 := by simp [W,interiorList]
  have elem : ∀ i (hi : i < W.length), W[i] = v (i+1) := by
    intro i hi
    simp [W,interiorList]
  have nd : W.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j eq
    have k := h.inj (i.val+1) (j.val+1) (by omega) (by omega) eq
    exact Fin.ext (by omega)
  have fst : W.head? = some (v 1) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),elem]
  have lst : W.getLast? = some (v (n-1)) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),elem,
      show W.length-1+1 = n-1 by omega]
  have last : c.color (v (n-1)) (v n) = g := by
    have e := h.edge (n-1) (by omega)
    rwa [Nat.sub_add_cancel h.pos] at e
  refine avoid (closeEar (flipPath path) nd ?_ (by omega) fst lst ?_ (h.edge 0 h.pos) last)
  · intro i m
    exact h.regionApart i (decide_eq_true m)
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [elem,elem]
    exact h.edge (i+1) (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem shore (s : Setup c g B L R) (m : B x = true) :
    (x ∈ verts L ∧ L x = true) ∨ (x ∈ verts R ∧ L x = false) := by
  by_cases l : L x = true
  · exact .inl ⟨mem_verts.mpr l,l⟩
  rw [←s.union] at m
  simp only [join,Bool.or_eq_true] at m
  exact .inr ⟨mem_verts.mpr (m.resolve_left l),Bool.eq_false_iff.mpr l⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem Shortest.ends (h : Shortest c g B H L n v) (s : Setup c g B L R) :
    ((v 0 ∈ verts L ∧ v n ∈ verts L ∨ v 0 ∈ verts R ∧ v n ∈ verts R) ∧ n % 2 = 1) ∨
    ((v 0 ∈ verts L ∧ v n ∈ verts R ∨ v 0 ∈ verts R ∧ v n ∈ verts L) ∧ n % 2 = 0) := by
  rcases shore s h.start with ⟨a,l⟩|⟨a,l⟩ <;> rcases shore s h.stop with ⟨d,r⟩|⟨d,r⟩
  · exact .inl ⟨.inl ⟨a,d⟩,h.parity.mp (l.trans r.symm)⟩
  · have e : n % 2 ≠ 1 := fun t => Ne.symm Bool.false_ne_true (l.symm.trans ((h.parity.mpr t).trans r))
    exact .inr ⟨.inl ⟨a,d⟩,by omega⟩
  · have e : n % 2 ≠ 1 := fun t => Bool.false_ne_true (l.symm.trans ((h.parity.mpr t).trans r))
    exact .inr ⟨.inr ⟨a,d⟩,by omega⟩
  · exact .inl ⟨.inr ⟨a,d⟩,h.parity.mp (l.trans r.symm)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Shortest.loss (h : Shortest c g B H L n v) (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) :
    e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4 := by
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  unfold h₀
  split
  · have no := h.noComplement (q := 4) avoid (by omega) (by omega)
    rcases h.ends s with ⟨_,k⟩|⟨⟨a,d⟩|⟨a,d⟩,_⟩
    · omega
    · exact lossThree s a d no
    · exact lossThree (flipSetup s) a d no
  split
  · have no := h.noComplement (q := 3) avoid (by omega) (by omega)
    rcases h.ends s with ⟨⟨a,d⟩|⟨a,d⟩,_⟩|⟨_,k⟩
    · exact lossTwo s a d ne no
    · exact lossTwo (flipSetup s) a d ne no
    · omega
  split
  · have no := h.noComplement (q := 2) avoid (by omega) (by omega)
    rcases h.ends s with ⟨_,k⟩|⟨⟨a,d⟩|⟨a,d⟩,_⟩
    · omega
    · exact lossOne s a d no
    · exact lossOne (flipSetup s) a d no
  exact s.bound.trans (balanced s)

structure Paths (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  seven : Opposite c g B L R
  sixL : Same c g B L
  sixR : Same c g B R
  five : ∀ a ∈ verts L, ∀ d ∈ verts R, PathOn c g B a d 6
  fourL : ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d → PathOn c g B a d 5
  fourR : ∀ a ∈ verts R, ∀ d ∈ verts R, a ≠ d → PathOn c g B a d 5

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Shortest.long (h : Shortest c g B H L n v) (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) (p : Paths c g B L R) : 6 ≤ n := by
  by_contra! short
  have pos := h.pos
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  have no1 : n ≠ 1 := by
    intro e
    have f : c.color (v 0) (v n) = g := by rw [e]; exact h.edge 0 pos
    rcases h.ends s with ⟨⟨a,d⟩|⟨a,d⟩,_⟩|⟨_,k⟩
    · exact s.fl _ a _ d ne f
    · exact s.fr _ a _ d ne f
    · omega
  rcases h.ends s with ⟨same,k⟩|⟨opp,k⟩
  · by_cases t : n = 3
    · apply h.noComplement (q := 7) avoid (by omega) (by omega)
      rcases same with ⟨a,d⟩|⟨a,d⟩
      · exact p.sixL _ a _ d ne
      · exact p.sixR _ a _ d ne
    · apply h.noComplement (q := 5) avoid (by omega) (by omega)
      rcases same with ⟨a,d⟩|⟨a,d⟩
      · exact p.fourL _ a _ d ne
      · exact p.fourR _ a _ d ne
  · by_cases t : n = 2
    · apply h.noComplement (q := 8) avoid (by omega) (by omega)
      rcases opp with ⟨a,d⟩|⟨a,d⟩
      · exact p.seven _ a _ d
      · exact flipPath (p.seven _ d _ a)
    · apply h.noComplement (q := 6) avoid (by omega) (by omega)
      rcases opp with ⟨a,d⟩|⟨a,d⟩
      · exact p.five _ a _ d
      · exact flipPath (p.five _ d _ a)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem withEar (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 23) (p : Paths c g B L R)
    (sub : ∀ x, B x = true → H x = true) (ear : ∃ n v, Wrong c g B H L n v) :
    phi c g 4 H ≤ 42 := by
  classical
  let n := Nat.find ear
  obtain ⟨v,w⟩ := Nat.find_spec ear
  have h : Shortest c g B H L n v :=
    ⟨w,fun _ lt u t => Nat.find_min ear lt ⟨u,t⟩⟩
  let P := join (region n v) B
  let Z : Mask 33 := fun x => H x && !P x
  have incl : ∀ x, P x = true → H x = true := by
    intro x m
    rcases Bool.or_eq_true _ _ |>.mp m with t|t
    · obtain ⟨l,r,e⟩ := atPos t
      exact e ▸ (h.inside _ l r).2
    · exact sub _ t
  have ap : Apart Z P := by
    intro x m
    simp [Z] at m
    exact m.2
  have eq : join Z P = H := by
    funext x
    by_cases m : P x = true
    · simp [join,m,incl x m]
    · simp [join,Z,m]
  have bd := h.budget s avoid p.seven p.sixL p.sixR lo hi (h.long s avoid p) ap
    (fun x m => (Bool.and_eq_true _ _ |>.mp (mem_verts.mp m)).1) (h.loss s avoid)
  rw [←eq]
  exact bd

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem noEar (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 23) (p : Paths c g B L R) :
    ¬ ∃ n v, Wrong c g B (whole 33) L n v := by
  intro ear
  have bd := withEar (H := whole 33) s avoid lo hi p (fun _ _ => rfl) ear
  have t := s.target
  omega

end Erdos556.Nine.Ear
end

-- OddBip
section
namespace Erdos556.OddBip
open Finset SimpleGraph Levels OddBlock OddLong
variable {V : Type} (G : SimpleGraph V) {S : Finset V} {x y z : V} {f : V → Nat}

def Flip (S : Finset V) (x : V) (f : V → Nat) (z : V) :=
  ∃ (L : List V) (w : V), L.head? = some z ∧ L.getLast? = some w ∧
    L.Nodup ∧ L.IsChain G.Adj ∧ (∀ u ∈ L, u ∈ S) ∧ G.Adj x w ∧ f w % 2 = 1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem spread (hz : Flip G S x f z) (ys : y ∈ S) (zy : G.Adj z y) : Flip G S x f y := by
  obtain ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩ := hz
  by_cases ym : y ∈ L
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp ym
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at tl
    exact ⟨y :: b,w,rfl,tl,nd.of_append_right,ch.right_of_append,
      fun u hu => mem _ (List.mem_append_right a hu),xw,fw⟩
  refine ⟨y::L,w,rfl,?_,List.nodup_cons.mpr ⟨ym,nd⟩,?_,?_,xw,fw⟩
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    rwa [List.getLast?_cons_cons]
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    exact List.IsChain.cons_cons zy.symm ch
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact ys
    · exact mem _ h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem close {P : List V} (nd : P.Nodup) (chain : P.IsChain G.Adj)
    (mem : ∀ u ∈ P, u ∈ S) (head : P.head? = some x) (last : P.getLast? = some y)
    (xy : G.Adj x y) : Occurs G S P.length := by
  have nz : P ≠ [] := by intro e;simp [e] at head
  let w := fun i : Nat => P[i]?.getD x
  have atP (i : Nat) (hi : i < P.length) : w i = P[i] := by
    simp [w,List.getElem?_eq_getElem hi]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi;rw [atP _ hi];exact mem _ (List.getElem_mem _)
  · intro i j hi hj e;rw [atP _ hi,atP _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [atP _ (by omega),atP _ hi];exact chain.getElem i hi
  · have pos : 0 < P.length := List.length_pos_of_ne_nil nz
    rw [List.head?_eq_some_head nz,List.head_eq_getElem] at head
    rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
    rw [atP _ (by omega),atP _ pos,Option.some.inj head,Option.some.inj last]
    exact xy.symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem agree [DecidableEq V] (h : ¬OddIn G (insert x S)) (nx : x ∉ S)
    (proper : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u % 2 ≠ f v % 2)
    (ys : y ∈ S) (xy : G.Adj x y) : Flip G S x f y ↔ f y % 2=1 := by
  constructor
  · rintro ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩
    have p : L.IsChain (cutGraph G f).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have e := ch.getElem i hi
      exact ⟨e,proper _ (mem _ (List.getElem_mem _)) _ (mem _ (List.getElem_mem _)) e⟩
    have alt := chainMod G hd tl p
    by_contra bad
    have nz : L ≠ [] := by intro e;simp [e] at hd
    have pos := List.length_pos_of_ne_nil nz
    have nd' := List.nodup_cons.mpr (show x ∉ L ∧ L.Nodup from ⟨fun hx => nx (mem _ hx),nd⟩)
    have ch' : (x :: L).IsChain G.Adj := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      exact List.IsChain.cons_cons xy ch
    have tl' : (x :: L).getLast? = some w := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      rwa [List.getLast?_cons_cons]
    have mem' : ∀ u ∈ x :: L, u ∈ insert x S := by
      intro u hu
      exact mem_insert.mpr ((List.mem_cons.mp hu).imp_right (mem _))
    have cyc := close G nd' ch' mem' rfl tl' xw
    rw [List.length_cons] at cyc
    exact h ⟨_,by omega,by omega,cyc⟩
  · intro fy
    exact ⟨[y],y,rfl,rfl,by simp,by simp,by simp [ys],xy,fy⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem colour (h : ¬OddIn G S) :
    ∃ f : V → Nat, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u % 2 ≠ f v % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x S nx ih =>
    have sub : ¬OddIn G S := by
      rintro ⟨l,hl,par,v,vi,vs,va⟩
      exact h ⟨l,hl,par,v,vi,fun i => mem_insert_of_mem (vs i),va⟩
    obtain ⟨f,p⟩ := ih sub
    let g := fun y => if y=x then 1 else if Flip G S x f y then f y+1 else f y
    have old (y) (hy : y ∈ S) :
        g y = if Flip G S x f y then f y+1 else f y := by
      simp [g,show y ≠ x from fun e => nx (e ▸ hy)]
    have new (y) (hy : y ∈ S) (xy : G.Adj x y) : g x % 2 ≠ g y % 2 := by
      rw [show g x=1 by simp [g],old _ hy,agree G h nx p hy xy]
      split <;> omega
    refine ⟨g,?_⟩
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|us
    · exact new v ((mem_insert.mp hv).resolve_left e.ne.symm) e
    rcases mem_insert.mp hv with rfl|vs
    · exact (new u us e.symm).symm
    have iff : Flip G S x f u ↔ Flip G S x f v :=
      ⟨fun m => spread G m vs e,fun m => spread G m us e.symm⟩
    have ne := p u us v vs e
    rw [old u us,old v vs,iff]
    split <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bipOfNoOdd (h : ¬OddIn G S) :
    ∃ side : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → side x ≠ side y := by
  obtain ⟨f,hf⟩ := colour G h
  refine ⟨fun z => decide (f z % 2=1),?_⟩
  intro x hx y hy xy e
  have ne := hf x hx y hy xy
  simp only [decide_eq_decide] at e
  omega

end Erdos556.OddBip
end
