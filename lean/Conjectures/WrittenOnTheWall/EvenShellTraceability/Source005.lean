import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source004
import Mathlib.Combinatorics.SimpleGraph.Clique

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open SimpleGraph Finset
namespace Graph189FourTerminalGap
open Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
theorem impossible_of_exact_length (p : G.Walk a b) (hp : p.IsPath) {x : V} (outside : x ∉ p.support)
    {i j lo hi m : ℕ} (left : 0 < i) (spaced : i+2 ≤ j) (right : j+1 < p.support.length)
    (marks : contactPositions p x = {i,j})
    (bound : hi ≤ p.support.length) (size : lo+m=hi)
    (unmarked : ∀ h ∈ Ico lo hi, h ≠ i ∧ h ≠ j)
    (via : ∀ h ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w)
    (quota : (univ.filter (fun y => G.dist x y=2)).card ≤ m+1) : False := by
  classical
  let J := Ico lo hi
  let W : Finset ℕ := {i-1,i+1,j-1,j+1}
  have skipI : ¬(lo ≤ i ∧ i < hi) := fun h => (unmarked i (mem_Ico.mpr h)).1 rfl
  have skipJ : ¬(lo ≤ j ∧ j < hi) := fun h => (unmarked j (mem_Ico.mpr h)).2 rfl
  have pair : ∃ u ∈ W, ∃ v ∈ W, u≠v ∧ u∉J ∧ v∉J := by
    by_cases before : hi ≤ i
    · refine ⟨j-1,by simp [W],j+1,by simp [W],by omega,?_,?_⟩ <;> simp [J] <;> omega
    by_cases after : j < lo
    · refine ⟨i-1,by simp [W],i+1,by simp [W],by omega,?_,?_⟩ <;> simp [J] <;> omega
    refine ⟨i-1,by simp [W],j+1,by simp [W],by omega,?_,?_⟩ <;> simp [J] <;> omega
  obtain ⟨u,hu,v,hv,ne,uout,vout⟩ := pair
  have mark {h : ℕ} (m : h=i ∨ h=j) : G.Adj x (p.getVert h) := by
    have hm : h ∈ contactPositions p x := by simpa [marks] using m
    exact ((mem_contactPositions p x h).mp hm).2.symm
  have charge (h : ℕ) (hh : h < p.support.length) (missing : h≠i ∧ h≠j)
      (link : ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w) : G.dist x (p.getVert h)=2 := by
    obtain ⟨w,hx,hw⟩ := link
    have different : x ≠ p.getVert h := fun eq => outside (eq ▸ p.getVert_mem_support h)
    apply two_step_metric different _ hx hw
    intro adj
    have hm := (mem_contactPositions p x h).mpr ⟨hh,adj.symm⟩
    rw [marks] at hm
    simp only [mem_insert,mem_singleton,missing.1,missing.2,or_self] at hm
  have shifts (h : ℕ) (hh : h∈W) : h < p.support.length ∧ G.dist x (p.getVert h)=2 := by
    have len := p.length_support
    have before (t : ℕ) (pos : 0 < t) (range : t < p.support.length) (hit : t=i ∨ t=j)
        (miss : t-1≠i ∧ t-1≠j) : G.dist x (p.getVert (t-1))=2 := by
      have step := p.adj_getVert_succ (i:=t-1) (by omega)
      rw [show t-1+1=t by omega] at step
      exact charge _ (by omega) miss ⟨_,mark hit,step⟩
    have after (t : ℕ) (range : t+1 < p.support.length) (hit : t=i ∨ t=j)
        (miss : t+1≠i ∧ t+1≠j) : G.dist x (p.getVert (t+1))=2 :=
      charge _ range miss ⟨_,mark hit,(p.adj_getVert_succ (i:=t) (by omega)).symm⟩
    simp only [W,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · exact ⟨by omega,before i left (by omega) (Or.inl rfl) (by omega)⟩
    · exact ⟨by omega,after i (by omega) (Or.inl rfl) (by omega)⟩
    · exact ⟨by omega,before j (by omega) (by omega) (Or.inr rfl) (by omega)⟩
    · exact ⟨right,after j right (Or.inr rfl) (by omega)⟩
  let T := insert u (insert v J)
  have good (h : ℕ) (hh : h ∈ T) : h < p.support.length ∧ G.dist x (p.getVert h)=2 := by
    rcases mem_insert.mp hh with rfl | hrest
    · exact shifts _ hu
    rcases mem_insert.mp hrest with rfl | member
    · exact shifts _ hv
    have r := (mem_Ico.mp member).2.trans_le bound
    exact ⟨r,charge _ r (unmarked _ member) (via _ member)⟩
  have count : T.card=m+2 := by
    have jcard : J.card=hi-lo := Nat.card_Ico _ _
    rw [show T=insert u (insert v J) from rfl,card_insert_of_notMem (by simpa [ne] using uout),
      card_insert_of_notMem vout,jcard]
    omega
  have inj : Set.InjOn p.getVert (T : Set ℕ) := by
    intro h hh e he eq
    have := (good _ hh).1
    have := (good _ he).1
    have := p.length_support
    exact hp.getVert_injOn (by change h ≤ p.length; omega) (by change e ≤ p.length; omega) eq
  have sub : T.image p.getVert ⊆ univ.filter (fun y => G.dist x y=2) := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(good _ he).2⟩
  have large := (card_le_card sub).trans quota
  rw [card_image_of_injOn inj,count] at large
  omega
theorem impossible_of_exact (p : G.Walk a b) (hp : p.IsPath) {x : V} (outside : x ∉ p.support)
    {i j lo hi : ℕ} (left : 0 < i) (spaced : i+2 ≤ j) (right : j+1 < p.support.length)
    (marks : contactPositions p x = {i,j})
    (bound : hi ≤ p.support.length) (size : lo+3=hi)
    (unmarked : ∀ h ∈ Ico lo hi, h ≠ i ∧ h ≠ j)
    (via : ∀ h ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w)
    (quota : (univ.filter (fun y => G.dist x y=2)).card ≤ 4) : False :=
  impossible_of_exact_length p hp outside left spaced right marks bound size unmarked via quota
theorem impossible_of_length (p : G.Walk a b) (hp : p.IsPath) {x : V} (outside : x ∉ p.support)
    {i j lo hi m : ℕ} (left : 0 < i) (spaced : i+2 ≤ j) (right : j+1 < p.support.length)
    (marks : contactPositions p x = {i,j})
    (bound : hi ≤ p.support.length) (size : lo+m=hi)
    (unmarked : ∀ h ∈ Ico lo hi, h ≠ i ∧ h ≠ j)
    (via : ∀ h ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w)
    (cap : G.distEven x ≤ m+2) : False := by
  classical
  apply impossible_of_exact_length p hp outside left spaced right marks bound size unmarked via
  let T := univ.filter (fun y => G.dist x y=2)
  have missing : x ∉ T := by simp [T]
  have sub : insert x T ⊆ univ.filter (fun y => Even (G.dist x y)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
  have count := card_le_card sub
  rw [card_insert_of_notMem missing] at count
  change T.card+1 ≤ G.distEven x at count
  change T.card ≤ m+1
  omega
theorem impossible (p : G.Walk a b) (hp : p.IsPath) {x : V} (outside : x ∉ p.support)
    {i j lo hi : ℕ} (left : 0 < i) (spaced : i+2 ≤ j) (right : j+1 < p.support.length)
    (marks : contactPositions p x = {i,j})
    (bound : hi ≤ p.support.length) (size : lo+3=hi)
    (unmarked : ∀ h ∈ Ico lo hi, h ≠ i ∧ h ≠ j)
    (via : ∀ h ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w)
    (cap : G.distEven x ≤ 5) : False :=
  impossible_of_length p hp outside left spaced right marks bound size unmarked via cap
end Graph189FourTerminalGap
end

section
namespace Graph189ExteriorGap
theorem exists_tight_protected_gap {L j m : ℕ} (t : Fin L)
    (a : Fin (j+1) ↪o Fin L)
    (prefix_pos : 0 < (a 0).val)
    (suffix_pos : (a (Fin.last j)).val+1 < L)
    (gap_pos : ∀ i : Fin j, (a i.castSucc).val+2 ≤ (a i.succ).val)
    (prefix_min : a 0 ≤ t → m ≤ (a 0).val)
    (suffix_min : t ≤ a (Fin.last j) → (a (Fin.last j)).val+1+m ≤ L)
    (gap_min : ∀ i : Fin j, a i.succ ≤ t ∨ t ≤ a i.castSucc →
      (a i.castSucc).val+1+m ≤ (a i.succ).val)
    (cap : L ≤ (j+1)*m+2*(j+1)) :
    (a 0 ≤ t ∧ (a 0).val=m) ∨
    (t ≤ a (Fin.last j) ∧ (a (Fin.last j)).val+1+m=L) ∨
    ∃ i : Fin j, (a i.succ ≤ t ∨ t ≤ a i.castSucc) ∧
      (a i.castSucc).val+1+m=(a i.succ).val := by
  by_contra! fail
  obtain ⟨first,last,inside⟩ := fail
  let pos (i : Fin (j+1)) := (a i).val + if t < a i then m else 0
  have base : m+1 ≤ pos 0 := by
    by_cases h : t < a 0
    · simp only [pos,if_pos h]; omega
    have le := le_of_not_gt h
    have := first le
    have := prefix_min le
    simp only [pos,if_neg h]; omega
  have step (i : Fin j) : pos i.castSucc+(m+2) ≤ pos i.succ := by
    have ordered := a.strictMono i.castSucc_lt_succ
    by_cases l : t < a i.castSucc
    · have h : a i.succ ≤ t ∨ t ≤ a i.castSucc := Or.inr l.le
      have := gap_min i h
      have := inside i h
      simp only [pos,if_pos l,if_pos (l.trans ordered)]; omega
    by_cases r : t < a i.succ
    · have := gap_pos i
      simp only [pos,if_neg l,if_pos r]; omega
    have h : a i.succ ≤ t ∨ t ≤ a i.castSucc := Or.inl (le_of_not_gt r)
    have := gap_min i h
    have := inside i h
    simp only [pos,if_neg l,if_neg r]; omega
  have acc (i : Fin (j+1)) : m+1+i.val*(m+2) ≤ pos i := by
    induction i using Fin.induction with
    | zero => simpa using base
    | succ i ih =>
      have h := step i
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_mul] at ih ⊢
      omega
  have finish : pos (Fin.last j)+2 ≤ L := by
    by_cases h : t < a (Fin.last j)
    · have := suffix_min h.le
      have := last h.le
      simp only [pos,if_pos h]; omega
    · simp only [pos,if_neg h]; omega
  have lower := acc (Fin.last j)
  simp only [Fin.val_last,Nat.mul_add,Nat.succ_mul] at lower cap
  omega
end Graph189ExteriorGap
end

section
namespace Graph189ExteriorGap
open Finset
theorem locate_tight_protected_gap {L j m : ℕ} (t : Fin L)
    (M : Finset (Fin L)) (count : M.card=j+1) (positive : 0 < m)
    (prefix_pos : 0 < (M.orderEmbOfFin count 0).val)
    (suffix_pos : (M.orderEmbOfFin count (Fin.last j)).val+1 < L)
    (gap_pos : ∀ i : Fin j, (M.orderEmbOfFin count i.castSucc).val+2 ≤ (M.orderEmbOfFin count i.succ).val)
    (prefix_min : M.orderEmbOfFin count 0 ≤ t → m ≤ (M.orderEmbOfFin count 0).val)
    (suffix_min : t ≤ M.orderEmbOfFin count (Fin.last j) →
      (M.orderEmbOfFin count (Fin.last j)).val+1+m ≤ L)
    (gap_min : ∀ i : Fin j, M.orderEmbOfFin count i.succ ≤ t ∨ t ≤ M.orderEmbOfFin count i.castSucc →
      (M.orderEmbOfFin count i.castSucc).val+1+m ≤ (M.orderEmbOfFin count i.succ).val)
    (cap : L ≤ (j+1)*m+2*(j+1)) :
    ∃ lo hi, lo < hi ∧ hi ≤ L ∧ hi-lo=m ∧ (t.val < lo ∨ hi ≤ t.val) ∧
      (lo=0 ∨ ∃ i∈M, i.val+1=lo) ∧ (hi=L ∨ ∃ i∈M, i.val=hi) ∧
      (0 < lo ∨ hi < L) ∧ ∀ i∈M, i.val < lo ∨ hi ≤ i.val := by
  let a := M.orderEmbOfFin count
  have marked (i : Fin (j+1)) : a i ∈ M := M.orderEmbOfFin_mem count i
  have preimage (i : Fin L) (hi : i∈M) : ∃ h, a h=i := by
    change i ∈ Set.range (M.orderEmbOfFin count)
    rwa [M.range_orderEmbOfFin]
  rcases exists_tight_protected_gap t a prefix_pos suffix_pos gap_pos prefix_min suffix_min gap_min cap
      with ⟨safe,size⟩ | ⟨safe,size⟩ | ⟨d,safe,size⟩
  · refine ⟨0,(a 0).val,by omega,(a 0).isLt.le,by omega,Or.inr safe,Or.inl rfl,
      Or.inr ⟨_,marked 0,rfl⟩,Or.inr (a 0).isLt,?_⟩
    intro i hi
    obtain ⟨d,rfl⟩ := preimage i hi
    exact Or.inr (a.monotone (Fin.zero_le d))
  · refine ⟨(a (Fin.last j)).val+1,L,by omega,le_rfl,by omega,Or.inl ?_,
      Or.inr ⟨_,marked _,rfl⟩,Or.inl rfl,Or.inl (by omega),?_⟩
    · change t.val ≤ (a (Fin.last j)).val at safe
      omega
    · intro i hi
      obtain ⟨d,rfl⟩ := preimage i hi
      exact Or.inl (Nat.lt_succ_of_le (show (a d).val ≤ (a (Fin.last j)).val from a.monotone (Fin.le_last d)))
  · refine ⟨(a d.castSucc).val+1,(a d.succ).val,by omega,(a d.succ).isLt.le,by omega,?_,
      Or.inr ⟨_,marked _,rfl⟩,Or.inr ⟨_,marked _,rfl⟩,Or.inl (by omega),?_⟩
    · rcases safe with left|right
      · exact Or.inr left
      · exact Or.inl (Nat.lt_succ_of_le right)
    · intro i hi
      obtain ⟨h,rfl⟩ := preimage i hi
      by_cases small : h ≤ d.castSucc
      · exact Or.inl (Nat.lt_succ_of_le (show (a h).val ≤ (a d.castSucc).val from a.monotone small))
      · exact Or.inr (a.monotone (show d.succ ≤ h by
          change ¬ h.val ≤ d.val at small
          change d.val+1 ≤ h.val
          omega))
end Graph189ExteriorGap
end

section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {a b x y : V}
theorem protected_swap_neighbors_with_route (p : G.Walk a b) (hp : p.IsPath) (z : V)
    (A J B : List V) (split : p.support=A++J++B) (kept : z ∈ A ∨ z ∈ B)
    (q : G.Walk x y) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
    (size : q.support.length=J.length)
    (left : ∀ v∈A.getLast?, G.Adj v x) (right : ∀ v∈B.head?, G.Adj y v)
    (uniform : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → z ∈ r.support → q.support ⊆ r.support → r.length=p.length →
      ∀ c ∈ r.support, ∀ v ∉ r.support, ∀ w ∉ r.support, G.Adj c v → G.Adj c w)
    {c : V} (contact : c ∈ A ∨ c ∈ B) (neighbor : ∃ v ∈ J, G.Adj c v) :
    ∀ v ∈ J, G.Adj c v := by
  obtain ⟨i,j,r,hr,e⟩ := splice_support p hp A J B split q hq dis left right
  have nd := hp.support_nodup
  rw [split] at nd
  have separated (v : V) (hv : v ∈ J) : v ∉ r.support := by
    rw [e]
    intro h
    rcases List.mem_append.mp h with mid | last
    · rcases List.mem_append.mp mid with first | new
      · exact List.disjoint_left.mp nd.of_append_left.disjoint first hv
      · exact List.disjoint_left.mp dis new (by simp [split,hv])
    · exact List.disjoint_left.mp nd.disjoint (by simp [hv]) last
  have length : r.length=p.length := by
    have h := r.length_support
    have g := p.length_support
    rw [split] at g
    rw [e] at h
    simp only [List.length_append,size] at h g
    omega
  have keep (v : V) (h : v∈A ∨ v∈B) : v∈r.support := by
    rw [e]
    rcases h with h | h <;> simp [h]
  obtain ⟨v,hv,edge⟩ := neighbor
  exact fun w hw => uniform r hr (keep z kept) (fun v hv => by rw [e]; simp [hv]) length c (keep c contact)
    v (separated v hv) w (separated w hw) edge
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {a b x y : V}
theorem interval_exchange_witnesses_with_route (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (M : Finset (Fin p.support.length)) (q : G.Walk x y) (hq : q.IsPath)
    (dis : List.Disjoint q.support p.support)
    (touch : ∀ i ∈ M, G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y)
    (uniform : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val] ∈ r.support → q.support ⊆ r.support → r.length=p.length →
      ∀ c ∈ r.support, ∀ v ∉ r.support, ∀ w ∉ r.support, G.Adj c v → G.Adj c w)
    {lo hi : ℕ} (nonempty : lo < hi) (bound : hi ≤ p.support.length) (size : hi-lo=q.support.length)
    (safe : t.val < lo ∨ hi ≤ t.val) (lower : lo=0 ∨ ∃ i∈M, i.val+1=lo)
    (upper : hi=p.support.length ∨ ∃ i∈M, i.val=hi) (one : 0 < lo ∨ hi < p.support.length) :
    ∀ i ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert i) w := by
  let L := p.support
  let A := L.take lo
  let J := (L.drop lo).take (hi-lo)
  let B := L.drop hi
  have split : p.support=A++J++B := by
    change L=L.take lo++(L.drop lo).take (hi-lo)++L.drop hi
    rw [←List.take_add, Nat.add_sub_of_le nonempty.le,List.take_append_drop]
  have kept (i : Fin L.length) (s : i.val < lo ∨ hi ≤ i.val) : L[i.val]∈A ∨ L[i.val]∈B := by
    rcases s with u|v
    · exact Or.inl (List.mem_take_iff_getElem.mpr ⟨i.val,lt_min u i.isLt,rfl⟩)
    · exact Or.inr (List.mem_drop_iff_getElem.mpr
        ⟨i.val-hi,by have := i.isLt; omega,by simp [Nat.add_sub_of_le v]⟩)
  have inside (i : ℕ) (u : lo ≤ i) (v : i < hi) : p.getVert i ∈ J := by
    have ri : i < L.length := v.trans_le bound
    apply List.mem_take_iff_getElem.mpr
    refine ⟨i-lo,?_,?_⟩
    · rw [List.length_drop]
      exact lt_min (Nat.sub_lt_sub_right u v) (Nat.sub_lt_sub_right u ri)
    · simpa only [List.getElem_drop, Nat.add_sub_of_le u] using get_at p ri
  have left : ∀ v∈A.getLast?, G.Adj v x := by
    intro v hv
    rcases lower with h | ⟨i,mem,e⟩
    · simp [A,h] at hv
    · have last : A.getLast? = some L[i.val] := by
        change (L.take lo).getLast? = _
        rw [←e]
        exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
          (l:=L) (i:=i.val) i.isLt)).trans List.getLast?_concat
      have same : L[i.val]=v := by simpa [last] using hv
      exact same ▸ (touch i mem).1
  have right : ∀ v∈B.head?, G.Adj y v := by
    intro v hv
    rcases upper with h | ⟨i,mem,e⟩
    · simp [B,L,h] at hv
    · have first : B.head?=some L[i.val] := by simp [B,←e,List.head?_drop]
      have same : L[i.val]=v := by simpa [first] using hv
      exact same ▸ (touch i mem).2.symm
  have length : q.support.length=J.length := by
    simp only [J,List.length_take,List.length_drop]
    rw [min_eq_left (Nat.sub_le_sub_right bound lo)]
    exact size.symm
  have witness : ∃ c, (c∈A ∨ c∈B) ∧ G.Adj x c ∧ ∃ v∈J, G.Adj c v := by
    rcases one with first|last
    · obtain zero | ⟨i,mem,e⟩ := lower
      · omega
      have edge := p.adj_getVert_succ (i:=i.val) (by have := p.length_support; omega)
      rw [e] at edge
      refine ⟨L[i.val],kept i (Or.inl (by omega)),(touch i mem).1.symm,
        p.getVert lo,inside lo le_rfl nonempty,?_⟩
      change G.Adj p.support[i.val] _
      rw [get_at p i.isLt]
      exact edge
    · obtain tail | ⟨i,mem,e⟩ := upper
      · omega
      have edge := p.adj_getVert_succ (i:=hi-1) (by have := p.length_support; omega)
      rw [show hi-1+1=hi by omega] at edge
      refine ⟨L[i.val],kept i (Or.inr e.ge),(touch i mem).1.symm,
        p.getVert (hi-1),inside _ (by omega) (by omega),?_⟩
      change G.Adj p.support[i.val] _
      rw [get_at p i.isLt,e]
      exact edge.symm
  obtain ⟨c,hc,cx,neighbor⟩ := witness
  have all := protected_swap_neighbors_with_route p hp _ A J B split (kept t safe) q hq dis length left right uniform hc neighbor
  intro i h
  exact ⟨c,cx,(all _ (inside i (mem_Ico.mp h).1 (mem_Ico.mp h).2)).symm⟩
theorem interval_exchange_witnesses (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (M : Finset (Fin p.support.length)) (q : G.Walk x y) (hq : q.IsPath)
    (dis : List.Disjoint q.support p.support)
    (touch : ∀ i ∈ M, G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y)
    (uniform : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val] ∈ r.support → r.length=p.length →
      ∀ c ∈ r.support, ∀ v ∉ r.support, ∀ w ∉ r.support, G.Adj c v → G.Adj c w)
    {lo hi : ℕ} (nonempty : lo < hi) (bound : hi ≤ p.support.length) (size : hi-lo=q.support.length)
    (safe : t.val < lo ∨ hi ≤ t.val) (lower : lo=0 ∨ ∃ i∈M, i.val+1=lo)
    (upper : hi=p.support.length ∨ ∃ i∈M, i.val=hi) (one : 0 < lo ∨ hi < p.support.length) :
    ∀ i ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert i) w := by
  apply interval_exchange_witnesses_with_route p hp t M q hq dis touch _ nonempty bound size safe lower upper one
  exact fun r hr hz _ => uniform r hr hz
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b : V}
theorem two_mark_exchange (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (E : Finset V) (many : 1 < E.card) (outside : ∀ {v}, v∈E → v∉p.support)
    (routes : ∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian)
    (M : Finset (Fin p.support.length)) (sz : M.card=2)
    (links : ∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M)
    (common : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val]∈r.support →
      r.length=p.length → ∀ v∈r.support, ∀ u∉r.support, ∀ w∉r.support, G.Adj v u → G.Adj v w)
    (room : p.support.length ≤ 2*E.card+4) (cap : ∀ x∈E, G.distEven x ≤ E.card+2) : False := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < E.card)
  let X : E := ⟨x,hx⟩
  obtain ⟨y,hy,ne⟩ := exists_mem_ne many x
  let Y : E := ⟨y,hy⟩
  obtain ⟨w,hw⟩ := routes X Y (fun e => ne (congrArg Subtype.val e).symm)
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact outside u.property
  have qlen : q.support.length=E.card := by
    change (w.map inc).support.length=E.card
    rw [Walk.support_map,List.length_map,hw.length_support]
    exact Fintype.card_coe E
  have touch (i : Fin p.support.length) (hi : i∈M) :
      G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y := ⟨(links x hx i).mpr hi,(links y hy i).mpr hi⟩
  let A := M.orderEmbOfFin (show M.card=1+1 from sz)
  have mem (i : Fin 2) : A i∈M := M.orderEmbOfFin_mem sz i
  have adj (i : Fin 2) := touch (A i) (mem i)
  have first := (protected_contact_internal p hp t mx (outside hx) _ (adj 0).1).1
  have last := (protected_contact_internal p hp t mx (outside hx) _ (adj (Fin.last 1)).1).2
  have space (i : Fin 1) := protected_contact_spacing p hp t mx (outside hx) _ _ (A.strictMono i.castSucc_lt_succ)
    (adj i.castSucc).1 (adj i.succ).1
  obtain ⟨lo,hi,nonempty,bound,len,safe,lb,ub,one,unmarked⟩ := locate_tight_protected_gap t M
    (j:=1) (m:=E.card) sz (by omega) first last space
    (fun h => by have ql := protected_prefix_of_detour p hp t mx _ h q hq dis (adj 0).2.symm; simpa only [qlen] using ql)
    (fun h => by have ql := protected_suffix_of_detour p hp t mx _ h q hq dis (adj _).1; simpa only [qlen] using ql)
    (fun i h => by have ql := protected_interval_of_detour p hp t mx _ _ (A.strictMono i.castSucc_lt_succ) h
                    q hq dis (adj i.castSucc).1 (adj i.succ).2.symm; simpa only [qlen] using ql)
    room
  have witnesses := interval_exchange_witnesses p hp t M q hq dis touch common nonempty bound
    (len.trans qlen.symm) safe lb ub one
  let I := A 0
  let J := A (Fin.last 1)
  have spaced : I.val+2 ≤ J.val := space 0
  have neq : I≠J := fun e => by rw [e] at spaced; omega
  have pair : M={I,J} := by
    symm
    apply eq_of_subset_of_card_le (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem 0
      obtain rfl := mem_singleton.mp h
      exact mem (Fin.last 1))
    rw [card_pair neq,sz]
  have mark : contactPositions p x = {I.val,J.val} := by
    ext l
    constructor
    · intro h
      obtain ⟨hl,edge⟩ := (mem_contactPositions p x l).mp h
      have inM := (links x hx ⟨l,hl⟩).mp (by simpa [get_at] using edge)
      rw [pair] at inM
      simpa only [mem_insert,mem_singleton,Fin.ext_iff] using inM
    · intro h
      rcases mem_insert.mp h with rfl|other
      · exact (mem_contactPositions p x I.val).mpr ⟨I.isLt,by simpa [get_at] using (adj 0).1⟩
      have e := mem_singleton.mp other
      subst l
      exact (mem_contactPositions p x J.val).mpr ⟨J.isLt,by rw [←get_at p J.isLt]; exact (adj (Fin.last 1)).1⟩
  have range : lo+E.card=hi := by rw [←len,Nat.add_sub_of_le nonempty.le]
  refine Graph189FourTerminalGap.impossible_of_length p hp (outside hx) (i:=I.val) (j:=J.val) (lo:=lo) (hi:=hi) first spaced last mark bound range ?_ witnesses ?_
  · intro l hl
    have h := mem_Ico.mp hl
    have old := unmarked I (mem 0)
    have next := unmarked J (mem (Fin.last 1))
    omega
  · exact cap x hx
end Graph189ExteriorGap
end

section
open Finset SimpleGraph
namespace Graph189ExteriorAttachment
theorem extra_port {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (p : G.Walk x y) (W : Finset V) (j : ℕ) (many : j < W.card)
    (rows : ∀ w ∈ W, j ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card)
    (cover : j < (W.biUnion (fun w => (univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w))).card) :
    ∃ marks : Finset (Fin p.support.length), marks.card = j+1 ∧
      ∃ attach : marks ↪ W, ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val := by
  classical
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let F (w : W) := N w.val
  have size : Fintype.card W = W.card := Fintype.card_coe W
  have whole : (univ.biUnion F).card = (W.biUnion N).card := by
    congr 1
    ext i
    constructor
    · intro hi
      obtain ⟨w,_,hw⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨w.val,w.property,hw⟩
    · intro hi
      obtain ⟨w,hw,edge⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨⟨w,hw⟩,mem_univ _,edge⟩
  have hall (T : Finset W) : T.card ≤ (T.biUnion F).card + (Fintype.card W-(j+1)) := by
    by_cases all : T=univ
    · rw [all,card_univ,whole,size]
      change j < (W.biUnion N).card at cover
      omega
    rcases T.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
    · simp
    have proper : T.card < W.card := by
      by_contra! h
      exact all (Finset.eq_of_subset_of_card_le (subset_univ _) (by simpa using h))
    have incl : F w ⊆ T.biUnion F := fun i hi => mem_biUnion.mpr ⟨w,hw,hi⟩
    have lower := (rows w.val w.property).trans (card_le_card incl)
    omega
  obtain ⟨U,large,f,edge⟩ := Graph189ExteriorGap.hall_at_least F (j+1) (by omega) hall
  obtain ⟨B,sub,cardB⟩ := exists_subset_card_eq large
  let inc : B ↪ U := ⟨fun b => ⟨b.val,sub b.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun w : U => w.val) e)⟩
  let pos := inc.trans f
  let M := (univ : Finset B).image pos
  let chosen (b : B) : M := ⟨pos b,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective chosen := by
    constructor
    · intro u v eq
      exact pos.injective (congrArg Subtype.val eq)
    · intro i
      obtain ⟨b,_,eq⟩ := mem_image.mp i.property
      exact ⟨b,Subtype.ext eq⟩
  let equiv := Equiv.ofBijective chosen bij
  let vertex : B ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
  have card : M.card = B.card := by simpa using Fintype.card_congr equiv.symm
  refine ⟨M,card.trans cardB,equiv.symm.toEmbedding.trans vertex,?_⟩
  intro i
  have value : pos (equiv.symm i) = i.val := congrArg Subtype.val (equiv.apply_symm_apply i)
  have adj := (mem_filter.mp (edge (inc (equiv.symm i)))).2
  change G.Adj p.support[(pos (equiv.symm i)).val] (equiv.symm i).val.val at adj
  exact (congrArg (fun index : Fin p.support.length =>
    G.Adj (p.support.get index) (equiv.symm i).val.val) value).mp adj
end Graph189ExteriorAttachment
end

section
open SimpleGraph Finset
namespace Graph189LayerCover
variable {V : Type*} [Fintype V]
noncomputable def layer (G : SimpleGraph V) (z : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist z v = n)
@[simp] theorem in_layer {G : SimpleGraph V} {z y : V} {n : ℕ} :
    y ∈ layer G z n ↔ G.dist z y = n := by classical simp [layer]
theorem minimal_cover (A B : Finset V) (R : V → V → Prop)
    (hc : ∀ b ∈ B, ∃ a ∈ A, R a b) :
    ∃ T ⊆ A, (∀ b ∈ B, ∃ a ∈ T, R a b) ∧
      ∀ a ∈ T, ∃ b ∈ B, R a b ∧ ∀ a' ∈ T, a' ≠ a → ¬ R a' b := by
  classical
  let covers (S : Finset V) := ∀ b ∈ B, ∃ a ∈ S, R a b
  let family := A.powerset.filter covers
  have ha : A ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), hc⟩
  obtain ⟨T,hT,hmin⟩ := family.exists_min_image Finset.card ⟨A,ha⟩
  obtain ⟨hsub,hcovers⟩ := mem_filter.mp hT
  have hsub' := mem_powerset.mp hsub
  refine ⟨T,hsub',hcovers,?_⟩
  intro a haT
  have missing : ¬ covers (T.erase a) := by
    intro h
    have hs : T.erase a ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset a T).trans hsub'),h⟩
    exact (not_le_of_gt (card_erase_lt_of_mem haT)) (hmin _ hs)
  change ¬ (∀ b ∈ B, ∃ a' ∈ T.erase a, R a' b) at missing
  push Not at missing
  obtain ⟨b,hb,hprivate⟩ := missing
  obtain ⟨x,hx,hxb⟩ := hcovers b hb
  have hxa : x = a := by
    by_contra h
    exact hprivate x (mem_erase.mpr ⟨h,hx⟩) hxb
  exact ⟨b,hb,hxa ▸ hxb,fun a' ha' hdiff => hprivate a' (mem_erase.mpr ⟨hdiff,ha'⟩)⟩
omit [Fintype V] in
theorem predecessor {G : SimpleGraph V} {z y : V} {d : ℕ}
    (h : G.dist z y = d+1) : ∃ p, G.dist z p = d ∧ G.Adj p y := by
  have hr : G.dist y z = d+1 := by rwa [dist_comm]
  have hpos : G.Reachable y z := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hpos.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at h
  | cons hy tail =>
    rename_i p
    have hlen' : tail.length = d := by rw [Walk.length_cons,hr] at hlen; omega
    have hle : G.dist z p ≤ d := by rw [dist_comm]; exact hlen' ▸ G.dist_le tail
    have ht := hy.diff_dist_adj (u := z)
    exact ⟨p,by omega,hy.symm⟩
omit [Fintype V] in
theorem dist_two {G : SimpleGraph V} {x y q : V}
    (hne : x ≠ y) (hna : ¬G.Adj x y) (h1 : G.Adj x q) (h2 : G.Adj q y) :
    G.dist x y = 2 := by
  let w : G.Walk x y := .cons h1 (.cons h2 .nil)
  have hlo := w.reachable.one_lt_dist_of_ne_of_not_adj hne hna
  have hhi : G.dist x y ≤ 2 := G.dist_le w
  omega
omit [Fintype V] in
theorem second_step {G : SimpleGraph V} (hc : G.Connected) (z y : V)
    (h : 2 ≤ G.dist z y) : ∃ b, G.dist z b = 2 ∧ G.dist z y = 2 + G.dist b y := by
  generalize hd : G.dist z y = d at h ⊢
  induction d using Nat.strong_induction_on generalizing y with
  | ind d ih =>
    by_cases e : d=2
    · exact ⟨y,hd.trans e,by simp [e]⟩
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
      obtain ⟨p,hp,hpy⟩ := predecessor hd
      obtain ⟨b,hb,split⟩ := ih m (by omega) p hp (by omega)
      have up := hc.dist_triangle (u:=b) (v:=p) (w:=y)
      rw [dist_eq_one_iff_adj.mpr hpy] at up
      have low := hc.dist_triangle (u:=z) (v:=b) (w:=y)
      exact ⟨b,hb,by omega⟩
theorem order_of_cover (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (R : Finset V)
    (arms : ∀ a ∈ R, G.Adj z a)
    (covers : ∀ b ∈ layer G z 2, ∃ a ∈ R, G.Adj a b) :
    ∃ t ≤ R.card, t ≤ k+1 ∧ Fintype.card V ≤ 1+G.degree z+k+t*(k+1-t) := by
  classical
  obtain ⟨T,hTR,hTc,hTp⟩ := minimal_cover R (layer G z 2) G.Adj covers
  let port (a : V) : V := if h : a ∈ T then (hTp a h).choose else z
  have hp (a : V) (h : a ∈ T) : G.dist z (port a) = 2 ∧ G.Adj a (port a) ∧
      ∀ a' ∈ T, a' ≠ a → ¬ G.Adj a' (port a) := by
    simpa [port,h] using (hTp a h).choose_spec
  have hA (a : V) (h : a ∈ T) : G.dist z a = 1 := dist_eq_one_iff_adj.mpr (arms a (hTR h))
  let evenSet (a : V) := (univ.filter (fun v => Even (G.dist a v))).erase a
  have quota (a : V) : (evenSet a).card ≤ k := by
    have self : a ∈ univ.filter (fun v => Even (G.dist a v)) := by simp
    have bound := cap a
    change (univ.filter (fun v => Even (G.dist a v))).card ≤ k+1 at bound
    unfold evenSet
    rw [card_erase_of_mem self]
    omega
  have evenMem {a v : V} (n : a ≠ v) (ev : Even (G.dist a v)) : v ∈ evenSet a :=
    mem_erase.mpr ⟨Ne.symm n, mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  let F := univ.filter (fun v => 3 ≤ G.dist z v ∧ ¬ Even (G.dist z v))
  let W (a : V) := F.filter (fun c => c ∈ evenSet a)
  have cov : F ⊆ T.biUnion W := by
    intro c hcF
    obtain ⟨far,odd⟩ := (mem_filter.mp hcF).2
    obtain ⟨b,hb,hsplit⟩ := second_step hc z c (by omega)
    obtain ⟨a,ha,hab⟩ := hTc b (in_layer.mpr hb)
    have upper := hc.dist_triangle (u:=a) (v:=b) (w:=c)
    rw [dist_eq_one_iff_adj.mpr hab] at upper
    have lower := hc.dist_triangle (u:=z) (v:=a) (w:=c)
    have unit := hA a ha
    have distinct : a ≠ c := by rintro rfl; omega
    have even : Even (G.dist a c) := by rw [Nat.even_iff] at odd ⊢; omega
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hcF,evenMem distinct even⟩⟩
  have row (a : V) (ha : a ∈ T) : (W a).card + T.card ≤ k+1 := by
    let f (j : V) := if G.Adj a j then port j else j
    have hzj (j : V) (hj : j ∈ T) : G.dist z (f j) ≤ 2 := by
      by_cases h : G.Adj a j <;> simp [f,h,(hp j hj).1,hA j hj]
    have finj : Set.InjOn f ↑(T.erase a) := by
      intro j hj l hl hEq
      obtain ⟨_,hjT⟩ := mem_erase.mp hj
      obtain ⟨_,hlT⟩ := mem_erase.mp hl
      by_cases hjA : G.Adj a j <;> by_cases hlA : G.Adj a l <;> simp [f,hjA,hlA] at hEq
      · by_contra hne
        exact (hp l hlT).2.2 j hjT hne (hEq ▸ (hp j hjT).2.1)
      · have h1 := (hp j hjT).1; have h2 := hA l hlT; rw [hEq] at h1; omega
      · have h1 := (hp l hlT).1; have h2 := hA j hjT; rw [hEq] at h2; omega
      · exact hEq
    let E := (T.erase a).image f
    have heq : E.card = (T.erase a).card := card_image_of_injOn finj
    have hdis : Disjoint (W a) E := by
      apply Finset.disjoint_left.mpr
      intro x hx hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have h1 := (mem_filter.mp (mem_filter.mp hx).1).2.1
      have h2 := hzj j (mem_erase.mp hj).2
      omega
    have incl : W a ∪ E ⊆ evenSet a := by
      intro x hx
      rcases mem_union.mp hx with hw|he
      · exact (mem_filter.mp hw).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        suffices hd : G.dist a (f j) = 2 by
          apply evenMem _ (by simp [hd])
          intro eq
          rw [← eq, SimpleGraph.dist_self] at hd
          omega
        by_cases haj : G.Adj a j
        · simp only [f,if_pos haj]
          have hza := hA a ha
          have hzj' := (hp j hj).1
          apply dist_two _ ((hp j hj).2.2 a ha hne.symm) haj (hp j hj).2.1
          rintro heq'; rw [heq'] at hza; omega
        · simp only [f,if_neg haj]
          exact dist_two hne.symm haj (dist_eq_one_iff_adj.mp (hA a ha)).symm
            (dist_eq_one_iff_adj.mp (hA j hj))
    have hcount := (card_le_card incl).trans (quota a)
    rw [card_union_of_disjoint hdis,heq] at hcount
    have he := card_erase_add_one ha
    omega
  have hsize : T.card ≤ k+1 := by
    rcases T.eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    · have := row a ha; omega
  have farCount : F.card ≤ T.card*(k+1-T.card) := by
    calc F.card ≤ (T.biUnion W).card := card_le_card cov
         _ ≤ ∑ a ∈ T, (W a).card := card_biUnion_le
         _ ≤ ∑ _ ∈ T, (k+1-T.card) := sum_le_sum (fun a ha => by have := row a ha; omega)
         _ = T.card*(k+1-T.card) := by simp
  have all : (univ : Finset V) ⊆ (({z} ∪ G.neighborFinset z) ∪ evenSet z) ∪ F := by
    intro v hv
    by_cases same : v = z
    · subst v; simp
    by_cases adj : G.Adj z v
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset z v).mpr adj)))
    by_cases e : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_right _ (evenMem (Ne.symm same) e))
    have pos := (hc z v).one_lt_dist_of_ne_of_not_adj (Ne.symm same) adj
    exact mem_union_right _ (mem_filter.mpr ⟨hv,by rw [Nat.even_iff] at e; omega, e⟩)
  have one := card_union_le ({z} : Finset V) (G.neighborFinset z)
  have two := card_union_le ({z} ∪ G.neighborFinset z) (evenSet z)
  have three := card_union_le (({z} ∪ G.neighborFinset z) ∪ evenSet z) F
  have hcard := card_le_card all
  rw [card_univ] at hcard
  simp only [card_singleton,G.card_neighborFinset_eq_degree] at one
  exact ⟨T.card,card_le_card hTR,hsize,by have h := quota z; omega⟩
end Graph189LayerCover
end

section
open SimpleGraph Finset
namespace Graph189LayerCutoff
variable {V : Type*} [Fintype V]
theorem row_mono {a t k : ℕ} (hta : t ≤ a) (ha : 2*a ≤ k+1) :
    t*(k+1-t) ≤ a*(k+1-a) := by
  have ht : t ≤ k+1 := by omega
  have hak : a ≤ k+1 := by omega
  have hsum : a+t ≤ k+1 := by omega
  have h : 0 ≤ (a-t : ℤ) * ((k:ℤ)+1-a-t) :=
    mul_nonneg (by omega) (by omega)
  zify [ht, hak]
  nlinarith
theorem order_of_small_cover (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (R : Finset V)
    (arms : ∀ a ∈ R, G.Adj z a)
    (covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ R, G.Adj a b)
    (hs : 2*R.card ≤ k+1) :
    Fintype.card V ≤ 1+G.degree z+k+R.card*(k+1-R.card) := by
  obtain ⟨t, hta, _, horder⟩ := Graph189LayerCover.order_of_cover G hc z k cap R arms covers
  exact horder.trans (Nat.add_le_add_left (row_mono hta hs) _)
theorem order_of_small_degree (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (hs : 2*G.degree z ≤ k+1) :
    Fintype.card V ≤ 1+G.degree z+k+G.degree z*(k+1-G.degree z) := by
  classical
  have covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ G.neighborFinset z, G.Adj a b := by
    intro b hb
    have two := Graph189LayerCover.in_layer.mp hb
    obtain ⟨walk, hlen⟩ := (hc b z).exists_walk_length_eq_dist
    have hdist : G.dist b z = 2 := by rwa [dist_comm]
    rw [hdist] at hlen
    cases walk with
    | nil => simp at hlen
    | cons e walk =>
      rename_i a
      have hlen' : walk.length = 1 := by rw [Walk.length_cons] at hlen; omega
      have hle : G.dist z a ≤ 1 := by rw [dist_comm]; exact hlen' ▸ G.dist_le walk
      have had := e.diff_dist_adj (u := z)
      exact ⟨a, (G.mem_neighborFinset z a).mpr (dist_eq_one_iff_adj.mp (by omega)), e.symm⟩
  simpa only [G.card_neighborFinset_eq_degree] using
    (order_of_small_cover G hc z k cap (G.neighborFinset z)
      (fun a ha => (G.mem_neighborFinset z a).mp ha) covers (by simpa using hs))
end Graph189LayerCutoff
end

section
namespace Graph189ProtectedRigidity
theorem saturated {k n s m u : ℕ} (positive : 3 ≤ s) (ratio : 3*s < k)
    (sum : m+u=k+1) (su : s ≤ u) (um : u ≤ m)
    (lower : (u+1)*m+u ≤ n) (upper : n ≤ 1+s+k+s*(k+1-s)) :
    u=s ∧ m=k+1-s ∧ s < m ∧ n < (s+2)*m+(s+1) := by
  have sk : s ≤ k+1 := by omega
  have value : u=s := by
    by_contra! ne
    have su1 : s+1 ≤ u := by omega
    have sm1 : s+1 ≤ m := by omega
    zify [sk] at lower upper sum ⊢
    have am : 0 ≤ (m:ℤ)-s-1 := by omega
    have au : 0 ≤ (u:ℤ)-s-1 := by omega
    have times := congrArg (fun a : ℤ => (s:ℤ)*a) sum
    nlinarith only [mul_nonneg am au, lower, upper, sum, times, (show 3*(s:ℤ) < k by omega)]
  subst u
  have measure : m = k+1-s := by omega
  refine ⟨rfl,measure,by omega,?_⟩
  rw [←measure] at upper
  nlinarith only [upper,sum,(show s < m by omega)]
end Graph189ProtectedRigidity
end

section
open Finset SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem protected_saturation_data (hc : G.Connected) (z : V)
    (cap : EvenBoundRight G)
    (nontrace : ¬ Traceable G)
    {x y : {v : V | v ≠ z}} (p : (G.induce {v : V | v ≠ z}).Walk x y) (hp : p.IsHamiltonian)
    {a b : V} (Q : G.Walk a b) (hQ : Q.IsPath) (t : Fin Q.support.length) (eq : Q.support[t.val]=z)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length)
    (pos : 3 ≤ G.degree z) (ratio : 3*G.degree z < G.secondSmallestDegree) :
    let s := G.degree z
    let k := G.secondSmallestDegree
    let m := (Q.support.toFinsetᶜ : Finset V).card
    m=k+1-s ∧ s < m ∧ Fintype.card V < (s+2)*m+(s+1) ∧
      ∀ v ∈ (Q.support.toFinsetᶜ : Finset V), s ≤ ((univ : Finset (Fin Q.support.length)).filter
        (fun i => G.Adj Q.support[i.val] v)).card := by
  classical
  let s := G.degree z
  let k := G.secondSmallestDegree
  let m := (Q.support.toFinsetᶜ : Finset V).card
  let u := k+1-m
  let n := Fintype.card V
  change 3 ≤ s at pos
  change 3*s < k at ratio
  change m=k+1-s ∧ s < m ∧ n < (s+2)*m+(s+1) ∧ _
  have upper := Graph189LayerCutoff.order_of_small_degree G hc z k cap (by change 2*s ≤ k+1; omega)
  have gap := protected_size_of_traceable_deletion z (by change 0 < s; omega) p hp Q hQ maximal
  change n ≤ 1+s+k+s*(k+1-s) at upper
  change 1+s+(s+1)*m ≤ n at gap
  have room : m+s ≤ k+1 := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (s+1) (show (k+1-s)+1 ≤ m by omega)
    rw [Nat.mul_succ,Nat.succ_mul] at cmp
    omega
  have omits : (Q.support.toFinsetᶜ : Finset V).Nonempty := by
    by_contra empty
    apply nontrace
    refine ⟨a,b,Q,hQ.isHamiltonian_of_mem (fun v => ?_)⟩
    by_contra absent
    exact empty ⟨v,by simpa using absent⟩
  have max' : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → Q.support[t.val] ∈ r.support → r.length ≤ Q.length :=
    fun r hr h => maximal r hr (eq ▸ h)
  have low : G.degree Q.support[t.val] < k := by rw [eq]; change s < k; omega
  obtain ⟨um,bound,rows⟩ := protected_contact_witness Q hQ t max' low cap omits pos (by omega) room
  change u ≤ m at um
  change (u+1)*m+u ≤ n at bound
  have sum : m+u=k+1 := by dsimp [u]; omega
  have su : s ≤ u := by dsimp [u]; omega
  obtain ⟨us,me,sm,noextra⟩ := Graph189ProtectedRigidity.saturated pos ratio sum su um bound upper
  exact ⟨me,sm,noextra,fun v hv => us.ge.trans (rows v hv)⟩
end Graph189ExteriorGap
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b : V}
theorem uniform_contacts_of_order (Q : G.Walk a b) (hQ : Q.IsPath)
    (t : Fin Q.support.length)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → Q.support[t.val] ∈ r.support → r.length ≤ Q.length)
    (E : Finset V) (outside : ∀ w ∈ E, w ∉ Q.support) (many : 1 < E.card)
    (routes : ∀ x y : E, x ≠ y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian)
    (s : ℕ) (small : s < E.card) (upper : Fintype.card V < (s+2)*E.card+(s+1))
    (rows : ∀ v ∈ E, s ≤ ((univ : Finset (Fin Q.support.length)).filter
      (fun i => G.Adj Q.support[i.val] v)).card) :
    ∃ marks : Finset (Fin Q.support.length), marks.card = s ∧
      ∀ w ∈ E, ∀ i : Fin Q.support.length, G.Adj Q.support[i.val] w ↔ i ∈ marks := by
  classical
  let N (w : V) := (univ : Finset (Fin Q.support.length)).filter (fun i => G.Adj Q.support[i.val] w)
  let A := E.biUnion N
  have bound : A.card ≤ s := by
    by_contra! extra
    obtain ⟨marks,number,f,edge⟩ := Graph189ExteriorAttachment.extra_port Q E s small rows extra
    have order := protected_hamilton_connected_matching Q hQ t maximal E many outside routes marks
      (card_pos.mp (by omega)) f edge
    rw [number] at order
    exact (not_lt_of_ge order) upper
  have incl {w : V} (hw : w ∈ E) : N w ⊆ A := fun _ hi => mem_biUnion.mpr ⟨w,hw,hi⟩
  have same {w : V} (hw : w ∈ E) : N w = A :=
    eq_of_subset_of_card_le (incl hw) (bound.trans (rows w hw))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < E.card by omega)
  exact ⟨A,le_antisymm bound ((rows w hw).trans (card_le_card (incl hw))),fun v hv i => by
    rw [← same hv]
    simp [N]⟩
theorem exterior_clique_of_common_contacts (Q : G.Walk a b)
    (marks : Finset (Fin Q.support.length)) (k : ℕ)
    (fits : (Q.support.toFinsetᶜ : Finset V).card+marks.card ≤ k+1)
    (high : ∀ w ∈ (Q.support.toFinsetᶜ : Finset V), k ≤ G.degree w)
    (contacts : ∀ w ∈ (Q.support.toFinsetᶜ : Finset V), ∀ i : Fin Q.support.length,
      G.Adj Q.support[i.val] w → i ∈ marks) :
    G.IsClique ((Q.support.toFinsetᶜ : Finset V) : Set V) := by
  classical
  let E := (Q.support.toFinsetᶜ : Finset V)
  let A := marks.image (fun i => Q.support[i.val])
  have small : A.card ≤ marks.card := card_image_le
  intro w hw v hv ne
  change w ∈ E at hw
  change v ∈ E at hv
  let candidates := E.erase w ∪ A
  have included : G.neighborFinset w ⊆ candidates := by
    intro x hx
    have edge := (G.mem_neighborFinset _ _).mp hx
    by_cases h : x ∈ E
    · exact mem_union_left _ (mem_erase.mpr ⟨edge.ne.symm,h⟩)
    have member : x ∈ Q.support := by simpa [E] using h
    obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp member
    let pos : Fin Q.support.length := ⟨i,hi⟩
    have marked := contacts w hw pos (by simpa [pos,value] using edge.symm)
    exact mem_union_right _ (mem_image.mpr ⟨pos,marked,value⟩)
  have cap := card_union_le (E.erase w) A
  have erased := card_erase_add_one hw
  have large := high w hw
  rw [←G.card_neighborFinset_eq_degree] at large
  change E.card+marks.card ≤ k+1 at fits
  have all : G.neighborFinset w = candidates :=
    eq_of_subset_of_card_le included (by change candidates.card ≤ _ at cap; omega)
  apply (G.mem_neighborFinset _ _).mp
  rw [all]
  exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,hv⟩)
variable [Nontrivial V]
theorem protected_uniform_clique (hc : G.Connected) (z : V)
    (cap : EvenBoundRight G)
    (nontrace : ¬ Traceable G)
    {x y : {v : V | v ≠ z}} (p : (G.induce {v : V | v ≠ z}).Walk x y) (hp : p.IsHamiltonian)
    (Q : G.Walk a b) (hQ : Q.IsPath) (t : Fin Q.support.length) (eq : Q.support[t.val]=z)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length)
    (pos : 3 ≤ G.degree z) (ratio : 3*G.degree z < G.secondSmallestDegree) :
    ∃ marks : Finset (Fin Q.support.length), marks.card = G.degree z ∧
      (∀ w ∈ (Q.support.toFinsetᶜ : Finset V), ∀ i : Fin Q.support.length,
        G.Adj Q.support[i.val] w ↔ i ∈ marks) ∧
      G.IsClique ((Q.support.toFinsetᶜ : Finset V) : Set V) := by
  classical
  let E := (Q.support.toFinsetᶜ : Finset V)
  let m := E.card
  let k := G.secondSmallestDegree
  let s := G.degree z
  obtain ⟨count,small,upper,rows⟩ := protected_saturation_data hc z cap nontrace p hp Q hQ t eq maximal pos ratio
  change m=k+1-s at count
  change s < m at small
  change 3 ≤ s at pos
  change 3*s < k at ratio
  have low : G.degree Q.support[t.val] < k := by rw [eq]; change s < k; omega
  have max' : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → Q.support[t.val] ∈ r.support → r.length ≤ Q.length :=
    fun r hr h => maximal r hr (eq ▸ h)
  have outside (w : V) (hw : w ∈ E) : w ∉ Q.support :=
    fun member => (mem_compl.mp hw) (List.mem_toFinset.mpr member)
  have routes := protected_exterior_hamilton_connected Q hQ t max' low cap (by change m+2 ≤ k; omega)
  obtain ⟨marks,card,links⟩ := uniform_contacts_of_order Q hQ t max' E outside (by change 1 < m; omega)
    routes s small upper rows
  refine ⟨marks,card,links,exterior_clique_of_common_contacts Q marks k ?_ ?_ (fun w hw i => (links w hw i).mp)⟩
  · change m+marks.card ≤ k+1
    omega
  · intro w hw
    have ne : w ≠ Q.support[t.val] := fun h => outside w hw (h ▸ List.getElem_mem _)
    exact (degree_pair (G:=G) w _ ne).resolve_right (Nat.not_le.mpr low)
end Graph189ExteriorGap
end

section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189DegreeTwoDeletion
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exterior_data {u v : V} (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (large : 7 ≤ G.secondSmallestDegree) (order : Fintype.card V ≤ 3*G.secondSmallestDegree+1)
    (size : (p.support.toFinsetᶜ : Finset V).card+1=G.secondSmallestDegree) :
    let E := (p.support.toFinsetᶜ : Finset V)
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
      ∃ M : Finset (Fin p.support.length), M.card=2 ∧
        ∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card+1=G.secondSmallestDegree at size
  have out (w : V) (hw : w∈E) : w∉p.support := by simpa [E] using hw
  have routes := extreme_two_routes p hp t mx low cap large order size
  refine ⟨routes,uniform_contacts_of_order p hp t mx E out (by omega) routes 2 (by omega) (by omega) ?_⟩
  intro w hw
  have high := (degree_pair (G:=G) w p.support[t.val] (fun e => out w hw (e ▸ List.getElem_mem _))).resolve_right (not_le.mpr low)
  have bound := Graph189DenseExteriorOrder.neighbors_on_path p E
    (fun _ _ x _ nx => by simpa [E] using nx) hw
  omega
theorem traceable (hc : G.Connected) (z : V) (degree : G.degree z=2)
    (cap : EvenBoundRight G) (large : 7 ≤ G.secondSmallestDegree)
    {a b : {v : V | v≠z}} (P : (G.induce {v : V | v≠z}).Walk a b) (hP : P.IsHamiltonian) :
    Traceable G := by
  classical
  by_contra nontrace
  let k := G.secondSmallestDegree
  change 7 ≤ k at large
  have order : Fintype.card V ≤ 3*k+1 := by
    have h := Graph189LayerCutoff.order_of_small_degree G hc z k cap (by rw [degree]; omega)
    rw [degree] at h
    omega
  obtain ⟨u,v,p,hp,t,eq,longest⟩ := exists_longest_through G z
  let E := (p.support.toFinsetᶜ : Finset V)
  have mx : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length :=
    fun q hq h => longest q hq (eq ▸ h)
  have low : G.degree p.support[t.val] < k := by rw [eq,degree]; omega
  have gap := protected_size_of_traceable_deletion z (by omega) P hP p hp longest
  rw [degree] at gap
  change 1+2+(2+1)*E.card ≤ Fintype.card V at gap
  have present : E.Nonempty := by
    by_contra empty
    apply nontrace
    refine ⟨u,v,p,hp.isHamiltonian_of_mem (fun w => ?_)⟩
    by_contra missing
    exact empty ⟨w,by simpa [E] using missing⟩
  have size : E.card+1=k := by
    by_contra fail
    have fit : E.card+3 ≤ k+1 := by omega
    have order' := protected_order_of_exterior_size p hp t mx low cap present (s:=3) (by decide)
      (by change 2*3 ≤ k; omega) fit
    change 4*(k-3+2) ≤ Fintype.card V+1 at order'
    omega
  obtain ⟨routes,M,sz,links⟩ := exterior_data p hp t mx low cap large order size
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have common {i j} (r : G.Walk i j) (hr : r.IsPath) (retained : p.support[t.val]∈r.support)
      (same : r.length=p.length) (w : V) (hw : w∈r.support) (x : V) (hx : x∉r.support)
      (y : V) (hy : y∉r.support) (wx : G.Adj w x) : G.Adj w y := by
    have count := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    obtain ⟨j,hj,atZ⟩ := List.mem_iff_getElem.mp (show z∈r.support from eq ▸ retained)
    let T : Fin r.support.length := ⟨j,hj⟩
    have lo : G.degree r.support[T.val] < k := by change G.degree r.support[j] < k; rw [atZ,degree]; omega
    have mx' : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → r.support[T.val]∈q.support → q.length ≤ r.length := by
      intro _ _ q hq ht
      rw [same]
      apply longest q hq
      simpa only [T,atZ] using ht
    obtain ⟨_,_,_,both⟩ := exterior_data r hr T mx' lo cap large order
      (by change (r.support.toFinsetᶜ : Finset V).card+1=k; omega)
    obtain ⟨l,hl,ev⟩ := List.mem_iff_getElem.mp hw
    rw [←ev] at wx ⊢
    exact (both y (by simpa using hy) ⟨l,hl⟩).mpr ((both x (by simpa using hx) ⟨l,hl⟩).mp wx)
  apply two_mark_exchange p hp t mx E (by omega) (fun {v} h => by simpa [E] using h)
    routes M sz links common (by omega)
  intro x _
  have h := cap x
  change G.distEven x ≤ k+1 at h
  omega
end Graph189DegreeTwoDeletion
end

section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem nontrivial_deletion_cycle_rounded {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V) {u v : {x : V | x ≠ w}}
    (p : (G.induce {x : V | x ≠ w}).Walk u v) (hp : p.IsPath)
    (longest : ∀ {i j}, ∀ q : (G.induce {x : V | x ≠ w}).Walk i j, q.IsPath → q.length ≤ p.length)
    (edge : ∃ a ∉ p.support, ∃ b ∉ p.support, (G.induce {x : V | x ≠ w}).Adj a b)
    {k D d : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (degree : ∀ v : {x : V | x ≠ w}, D+1 ≤ G.degree v.val)
    (two : 2 ≤ d) (room : k+2*d ≤ 2*D+1) :
    ∃ a, ∃ Q : ((G.induce {x : V | x ≠ w}).induce {v | v ∉ p.support.toFinset}).Walk a a,
      Q.IsCycle ∧ d+1 ≤ Q.length := by
  classical
  let H := G.induce {x : V | x ≠ w}
  let T := {t : {x : V | x ≠ w} | t ∉ p.support.toFinset}
  apply cycle_of_nonisolated_degree two
  · obtain ⟨a,ha,b,hb,adj⟩ := edge
    exact ⟨⟨a,fun h => ha (List.mem_toFinset.mp h)⟩,⟨b,fun h => hb (List.mem_toFinset.mp h)⟩,adj⟩
  · intro a b adj
    have da := deletion_exterior_local_degree w p hp longest
      (a:=a.val) (b:=b.val) (fun h => a.property (List.mem_toFinset.mpr h))
      (fun h => b.property (List.mem_toFinset.mpr h)) adj (cap a.val.val) (degree a.val) (degree b.val)
    rw [degree_induce_filter]
    have eq : (H.neighborFinset a.val).filter (fun u => u∈T) = H.neighborFinset a.val \ p.support.toFinset := by
      ext z
      simp [T]
    rw [eq]
    change 2*D ≤ k+2*(H.neighborFinset a.val \ p.support.toFinset).card at da
    omega
theorem minimum_deletion_half_cycle {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V) (minw : G.degree w=G.minDegree)
    {u v : {x : V | x ≠ w}} (p : (G.induce {x : V | x ≠ w}).Walk u v) (hp : p.IsPath)
    (longest : ∀ {i j}, ∀ q : (G.induce {x : V | x ≠ w}).Walk i j, q.IsPath → q.length ≤ p.length)
    (notTrace : ¬ Traceable G)
    (notH : ¬ ∃ a b, ∃ q : (G.induce {x : V | x ≠ w}).Walk a b, q.IsHamiltonian)
    (cap : EvenBoundRight G) (k5 : 5 ≤ G.secondSmallestDegree) :
    ∃ a, ∃ Q : ((G.induce {x : V | x ≠ w}).induce {v | v ∉ p.support.toFinset}).Walk a a,
      Q.IsCycle ∧ (G.secondSmallestDegree+1)/2 ≤ Q.length := by
  have edge := minimum_deletion_exterior_edge w minw p hp longest notTrace notH (by omega) cap
  have high (a : {x : V | x ≠ w}) : G.secondSmallestDegree-1+1 ≤ G.degree a.val := by
    rcases degree_pair (G:=G) a.val w a.property with h|h
    · omega
    · rw [minw] at h
      have := G.minDegree_le_degree a.val
      omega
  obtain ⟨a,Q,hQ,sz⟩ := nontrivial_deletion_cycle_rounded (D:=G.secondSmallestDegree-1)
    (d:=(G.secondSmallestDegree-1)/2) w p hp longest edge cap high (by omega) (by omega)
  exact ⟨a,Q,hQ,by omega⟩
end Graph189ExteriorDegreeCycle
end

section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Graph189UniversalCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem minimum_completion_half_cycle {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V) (minw : G.degree w=G.minDegree)
    {v : V} (C : (completeAt G w).Walk v v) (hc : C.IsCycle)
    (longest : ∀ a (R : (completeAt G w).Walk a a), R.IsCycle → R.length ≤ C.length)
    (notTrace : ¬ Traceable G)
    (notH : ¬ ∃ a b, ∃ p : (G.induce {x : V | x ≠ w}).Walk a b, p.IsHamiltonian)
    (cap : EvenBoundRight G) (k5 : 5 ≤ G.secondSmallestDegree) :
    ∃ a, ∃ Q : ((completeAt G w).induce {t : V | t ∉ C.support}).Walk a a,
      Q.IsCycle ∧ (G.secondSmallestDegree+1)/2 ≤ Q.length := by
  classical
  let H := G.induce {u : V | u ≠ w}
  obtain ⟨u,v,p,hp,_,support,maxp⟩ := longest_in_deletion G w C hc longest
  obtain ⟨a,Q,hQ,len⟩ := minimum_deletion_half_cycle w minw p hp (fun r => maxp _ _ r) notTrace notH cap k5
  let U := {t : {v : V | v ≠ w} | t ∉ p.support.toFinset}
  let W := {t : V | t ∉ C.support}
  let f : H.induce U →g (completeAt G w).induce W := {
    toFun := fun t => ⟨t.val.val,fun h => t.property (List.mem_toFinset.mpr ((support _).mpr h))⟩
    map_rel' := fun h => Or.inl h }
  have inj : Function.Injective f := by
    intro i j h
    have values : i.val.val=j.val.val := congrArg (fun z : W => z.val) h
    exact Subtype.ext (Subtype.ext values)
  exact ⟨f a,Q.map f,hQ.map inj,len.trans_eq (Walk.length_map f Q).symm⟩
end Graph189ExteriorDegreeCycle
end

section
open SimpleGraph Graph189UniversalCycle
namespace Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem minimum_bondy_order (w : V) (minw : G.degree w=G.minDegree)
    (notTrace : ¬ Traceable G)
    (notH : ¬ ∃ a b, ∃ p : (G.induce {x : V | x ≠ w}).Walk a b, p.IsHamiltonian)
    (cap : EvenBoundRight G)
    {l : ℕ} (three : 3 ≤ l) (conn : l ≤ (completeAt G w).vertexConnectivity)
    (enough : 4*l ≤ G.secondSmallestDegree+5) :
    (l+1)*(G.secondSmallestDegree-l+2)-1 ≤ Fintype.card V := by
  classical
  let K := completeAt G w
  have minimum := secondDegree_le_completeAt_minDegree (G:=G) w minw
  change G.secondSmallestDegree ≤ K.minDegree at minimum
  have two (v : V) : 2 ≤ K.degree v := by
    have := K.minDegree_le_degree v
    omega
  obtain ⟨z,C,hC,_⟩ := cycle_of_degree (G:=K) w (d:=2) (by decide) two
  obtain ⟨a,P,hP,maximal⟩ := exists_longest_cycle K ⟨z,C,hC⟩
  obtain ⟨b,Q,hQ,sz⟩ := minimum_completion_half_cycle w minw P hP maximal notTrace notH cap (by omega)
  have order := Graph189BondyExterior.order_of_long_exterior (G:=K) (k:=l) (by omega) conn
    (by omega) P hP maximal Q hQ (by omega) (by omega)
  have comparison := Nat.mul_le_mul_left (l+1)
    (show G.secondSmallestDegree-l+2 ≤ K.minDegree-l+2 by omega)
  omega
end Graph189ExteriorDegreeCycle
end

section
open SimpleGraph Finset
open Graph189ExteriorDegreeCycle Graph189UniversalCycle Graph189ExteriorCore
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ArbitraryHalfExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem deletion_core (w : V) {x y : {v : V | v ≠ w}}
    (p : (G.induce {v : V | v ≠ w}).Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : (G.induce {v : V | v ≠ w}).Walk u v, q.IsPath → q.length ≤ p.length)
    (missing : 3 ≤ (univ.filter (fun v => v ∉ p.support)).card)
    (k8 : 8 ≤ G.secondSmallestDegree)
    (enough : G.secondSmallestDegree+6 ≤ 2*G.minDegree)
    (cap : EvenBoundRight G) :
    Nonempty (Core ((G.induce {u : V | u ≠ w}).induce {v | v ∉ p.support.toFinset})
      ((G.secondSmallestDegree-3)/2)) := by
  classical
  let D := {v : V | v ≠ w}
  let H := G.induce D
  let U := {t : D | t ∉ p.support.toFinset}
  let E := H.induce U
  let k := G.secondSmallestDegree
  have inc (a b : U) (eq : a.val.val=b.val.val) : a=b := Subtype.ext (Subtype.ext eq)
  have out (a : U) : a.val ∉ p.support := fun h => a.property (List.mem_toFinset.mpr h)
  have internal (a : U) : E.degree a = (H.neighborFinset a.val \ p.support.toFinset).card := by
    rw [degree_induce_filter]
    congr 1
    ext v
    simp [U]
  have bound {q : ℕ} (a b : U) (e : E.Adj a b) (da : q+1 ≤ G.degree a.val.val)
      (db : q+1 ≤ G.degree b.val.val) : 2*q ≤ k+2*E.degree a := by
    rw [internal]
    exact deletion_exterior_local_degree w p hp longest (out a) (out b) e (cap _) da db
  have edge : ∃ a b : U, E.Adj a b := by
    by_contra! none
    have independent : ∀ a ∉ p.support, ∀ b ∉ p.support, ¬ H.Adj a b := by
      intro a ha b hb
      exact none ⟨a,fun h => ha (List.mem_toFinset.mp h)⟩ ⟨b,fun h => hb (List.mem_toFinset.mp h)⟩
    have := independent_omits_at_most_two w p hp longest independent (by omega) cap
    omega
  obtain ⟨x,y,xy⟩ := edge
  obtain ⟨low,high⟩ : ∃ low : U, ∀ b : U, b≠low → k ≤ G.degree b.val.val := by
    by_cases bad : ∃ a : U, G.degree a.val.val < k
    · obtain ⟨a,ha⟩ := bad
      refine ⟨a,fun b ne => ?_⟩
      rcases degree_pair (G:=G) b.val.val a.val.val (fun eq => ne (inc b a eq)) with h|h
      · exact h
      · exact (Nat.not_le_of_lt ha h).elim
    · exact ⟨x,fun b _ => le_of_not_gt (fun h => bad ⟨b,h⟩)⟩
  let F := E.induce {t : U | t ≠ low}
  have edgeF : ∃ a b, F.Adj a b := by
    obtain ⟨a,b,diff,e⟩ : ∃ a b : U, a≠low ∧ E.Adj a b := by
      by_cases h : x=low
      · exact ⟨y,x,fun h' => xy.ne (h.trans h'.symm),xy.symm⟩
      · exact ⟨x,y,h,xy⟩
    have minA := G.minDegree_le_degree a.val.val
    have minB := G.minDegree_le_degree b.val.val
    have cmp := bound (q:=G.minDegree-1) a b e (by omega) (by omega)
    have many : 1 < (E.neighborFinset a).card := by
      rw [E.card_neighborFinset_eq_degree]
      change 2*(G.minDegree-1) ≤ G.secondSmallestDegree+2*E.degree a at cmp
      omega
    obtain ⟨c,hc,ne⟩ := exists_mem_ne many low
    exact ⟨⟨a,diff⟩,⟨c,ne⟩,(E.mem_neighborFinset _ _).mp hc⟩
  obtain ⟨core⟩ := of_nonisolated (G:=F) (d:=(k-3)/2) edgeF (by
      intro a b edge
      have ha := high a.val a.property
      have hb := high b.val b.property
      have cmp := bound (q:=k-1) a.val b.val edge (by omega) (by omega)
      have loss := degree_le_deletion_add_one (G:=E) low a
      change E.degree a.val ≤ F.degree a+1 at loss
      omega)
  let emb := (Embedding.induce (G:=E) {t : U | t ≠ low}).toHom
  exact ⟨core.map_into emb Subtype.val_injective⟩
theorem completion_core (w : V) {a : V} (C : (completeAt G w).Walk a a) (hC : C.IsCycle)
    (longest : ∀ b (R : (completeAt G w).Walk b b), R.IsCycle → R.length ≤ C.length)
    (notTrace : ¬ Traceable G) (k8 : 8 ≤ G.secondSmallestDegree)
    (enough : G.secondSmallestDegree+6 ≤ 2*G.minDegree)
    (cap : EvenBoundRight G) :
    Nonempty (Core ((completeAt G w).induce {t : V | t ∉ C.support})
      ((G.secondSmallestDegree-3)/2)) := by
  classical
  let H := G.induce {u : V | u ≠ w}
  obtain ⟨u,v,p,hp,_,support,maxp⟩ := longest_in_deletion G w C hC longest
  have gap := high_min_all_paths_gap notTrace (by omega) cap (fun t => by
    have := G.minDegree_le_degree t
    omega)
  obtain ⟨core⟩ := deletion_core w p hp (fun r => maxp _ _ r)
    (deletion_gap w p hp gap) k8 enough cap
  let U := {t : {v : V | v ≠ w} | t ∉ p.support.toFinset}
  let W := {t : V | t ∉ C.support}
  let f : H.induce U →g (completeAt G w).induce W := {
    toFun := fun t => ⟨t.val.val,fun h => t.property (List.mem_toFinset.mpr ((support _).mpr h))⟩
    map_rel' := fun h => Or.inl h }
  have inj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : W => z.val) h))
  exact ⟨core.map_into f inj⟩
end Graph189ArbitraryHalfExterior
end

section
open SimpleGraph
open Graph189ExteriorDegreeCycle Graph189UniversalCycle
namespace Graph189ArbitraryHalfExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem critical_bondy_order
    (notTrace : ¬ Traceable G)
    (cap : EvenBoundRight G)
    (s2 : 2 ≤ G.vertexConnectivity)
    (large : 4*G.vertexConnectivity+1 ≤ G.secondSmallestDegree)
    (room : G.vertexConnectivity < Fintype.card V-1)
    (enough : G.secondSmallestDegree+2*G.vertexConnectivity+2 ≤ 2*G.minDegree) :
    (G.vertexConnectivity+2)*(G.minDegree-(G.vertexConnectivity+1)+2)-1 ≤ Fintype.card V := by
  classical
  obtain ⟨w,conn⟩ := Graph189CriticalConnectivity.exists_completion (G:=G) room (by omega)
  let K := completeAt G w
  have minK : G.minDegree ≤ K.minDegree := minDegree_le_completeAt w
  have two (v : V) : 2 ≤ K.degree v := by
    have := K.minDegree_le_degree v
    omega
  obtain ⟨b,R,hR,_⟩ := cycle_of_degree (G:=K) w (d:=2) (by decide) two
  obtain ⟨a,C,hC,longest⟩ := exists_longest_cycle K ⟨b,R,hR⟩
  obtain ⟨core⟩ := completion_core w C hC longest notTrace (by omega) (by omega) cap
  obtain ⟨v,Q,hQ,len⟩ := cycle_of_degree (G:=core.graph) (d:=(G.secondSmallestDegree-3)/2)
    core.root (by omega) core.degree
  let q := Q.map core.hom
  have hq := hQ.map core.injective
  have size : (G.secondSmallestDegree-3)/2+1 ≤ q.length :=
    len.trans_eq (Walk.length_map core.hom Q).symm
  have ord := Graph189BondyExterior.order_of_long_exterior (G:=K) (k:=G.vertexConnectivity+1)
    (by omega) conn (by omega) C hC longest q hq (by omega) (by omega)
  have step : G.minDegree-(G.vertexConnectivity+1)+2 ≤ K.minDegree-(G.vertexConnectivity+1)+2 := by omega
  have cmp := Nat.mul_le_mul_left (G.vertexConnectivity+2) step
  change (G.vertexConnectivity+2)*(K.minDegree-(G.vertexConnectivity+1)+2)-1 ≤ Fintype.card V at ord
  omega
end Graph189ArbitraryHalfExterior
end

section
namespace Graph189SixIndexOrder
theorem impossible {k n e w : ℤ} (small : 19 ≤ k) (large : k ≤ 25)
    (lower : 7*(k-4)-1 ≤ n) (ep : 0 ≤ e) (em : e ≤ 2*k)
    (width : 2*(n-2*k)+k*e ≤ (k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e)) : False := by
  let b := 7*(k-4)-1
  have bound : b ≤ n := lower
  have wp : 0 ≤ w := by
    by_contra! neg
    have bad := mul_neg_of_pos_of_neg (by omega : 0 < k+1) neg
    have plus := mul_nonneg (by omega : 0 ≤ k) ep
    omega
  have reduced := mul_le_mul_of_nonneg_left
    (by omega : b-2*k-e-2 ≤ n-2*k-e-2) wp
  have cap := reduced.trans budget
  have wit : 2*(b-2*k)+k*e ≤ (k+1)*w := by omega
  dsimp [b] at cap wit
  clear budget width reduced lower bound wp b n
  interval_cases k <;> norm_num at em cap wit <;> interval_cases e <;> omega
end Graph189SixIndexOrder
end

section
namespace Graph189HighThirdLayer
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable def highThird (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  univ.filter fun y => G.dist x y = 3 ∧ G.secondSmallestDegree ≤ G.degree y
theorem cover_of_high (hc : G.Connected)
    (cap : EvenBound G)
    (x : V) (hx : G.secondSmallestDegree ≤ G.degree x) :
    Fintype.card V ≤ G.degree x + G.secondSmallestDegree + 2 + (highThird G x).card := by
  classical
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (y : V) (hy : y ≠ z) : G.secondSmallestDegree ≤ G.degree y := by
    rcases degree_pair (G := G) y z hy with h | h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree y)
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm 1] using cap v
  let E := univ.filter (fun y => Even (G.dist x y))
  let A := G.neighborFinset x
  let C := highThird G x
  have cover : (univ : Finset V) ⊆ insert z (A ∪ E ∪ C) := by
    intro y _
    by_cases hz' : y = z
    · exact mem_insert.mpr (Or.inl hz')
    apply mem_insert.mpr
    right
    by_cases he : Even (G.dist x y)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩))
    by_cases hadj : G.Adj x y
    · exact mem_union_left _ (mem_union_left _ ((G.mem_neighborFinset x y).mpr hadj))
    have h5 := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := x) (v := y)).trans
      (diameter_le_five hc cap)
    have hne5 : G.dist x y ≠ 5 := by
      intro h
      rcases five_endpoints hc cap' x y h with h | h
      · exact (not_lt_of_ge hx) h
      · exact (not_lt_of_ge (high y hz')) h
    have hne1 : G.dist x y ≠ 1 := fun h => hadj (dist_eq_one_iff_adj.mp h)
    rw [Nat.even_iff] at he
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega, high y hz'⟩)
  have h1 := card_le_card cover
  have h2 := Finset.card_insert_le z (A ∪ E ∪ C)
  have h3 := Finset.card_union_le (A ∪ E) C
  have h4 := Finset.card_union_le A E
  have hE : E.card ≤ 1 + G.secondSmallestDegree := cap x
  have hA : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  change Fintype.card V ≤ (insert z (A ∪ E ∪ C)).card at h1
  change Fintype.card V ≤ G.degree x + G.secondSmallestDegree + 2 + C.card
  omega
theorem card_highThird_at_max (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (x : V) (hx : G.degree x = G.maxDegree) :
    Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2 ≤ (highThird G x).card := by
  classical
  have cap (v : V) : G.distEven v ≤ 1 + G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans hcap
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  have kd : G.secondSmallestDegree ≤ G.maxDegree := by
    rcases degree_pair (G := G) a b hab with h | h
    · exact h.trans (G.degree_le_maxDegree a)
    · exact h.trans (G.degree_le_maxDegree b)
  have h := cover_of_high hc cap x (hx ▸ kd)
  omega
end Graph189HighThirdLayer
end

section
open SimpleGraph Finset
namespace Graph189RetainedWidth
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem union_lower {a b c : V} (hab : G.Adj b a) (hbc : G.Adj b c)
    (hne : a ≠ c) (hac : ¬G.Adj a c) :
    G.degree a + G.degree c + 2 ≤
      (G.neighborFinset b ∪ (G.neighborFinset a ∪ G.neighborFinset c)).card +
      (G.neighborFinset a ∩ G.neighborFinset c).card := by
  classical
  let S := G.neighborFinset a ∪ G.neighborFinset c
  have ha : a ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp h)
    · exact hac ((G.mem_neighborFinset _ _).mp h).symm
  have hc : c ∉ S := by simp [S, G.mem_neighborFinset, hac]
  have ha' : a ∉ insert c S := by simp [hne, ha]
  have sub : insert a (insert c S) ⊆ G.neighborFinset b ∪ S := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hab)
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hbc)
    · exact mem_union_right _ hu
  have h := card_le_card sub
  rw [card_insert_of_notMem ha', card_insert_of_notMem hc] at h
  have hh := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset c)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hh
  change S.card + _ = _ at hh
  change _ ≤ (G.neighborFinset b ∪ S).card + _
  omega
theorem geodesic_degree_width (hc : G.Connected) {x i j y : V}
    (hxi : G.Adj x i) (hij : G.Adj i j) (hjy : G.Adj j y) (hxy : G.dist x y = 3)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) :
    2 * Fintype.card V + k*(G.degree x + G.degree y) ≤
      4*k + 2*k*k + (k+1)*((G.neighborFinset x ∩ G.neighborFinset j).card +
           (G.neighborFinset y ∩ G.neighborFinset i).card) := by
  have dx := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  have dy := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  rw [hxy, dist_eq_one_iff_adj.mpr hxi] at dx
  rw [hxy, dist_eq_one_iff_adj.mpr hjy] at dy
  have nxj : ¬G.Adj x j := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh] at dy
    omega
  have nyi : ¬G.Adj y i := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh.symm] at dx
    omega
  have hxj : x ≠ j := by rintro rfl; simp at dy
  have hyi : y ≠ i := by rintro rfl; simp at dx
  have w₁ := Graph189WedgeOrder.wedge_order hc hxi.symm hij nxj cap
  have w₂ := Graph189WedgeOrder.wedge_order hc hjy hij.symm nyi cap
  have u₁ := Nat.mul_le_mul_left (k+1) (union_lower hxi.symm hij hxj nxj)
  have u₂ := Nat.mul_le_mul_left (k+1) (union_lower hjy hij.symm hyi nyi)
  have e₁ := Nat.mul_le_mul_left k (cap i)
  have e₂ := Nat.mul_le_mul_left k (cap j)
  nlinarith only [w₁,w₂,u₁,u₂,e₁,e₂]
end Graph189RetainedWidth
end

section
open SimpleGraph Finset
namespace Graph189ColumnCancel
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
theorem switch (A B : Finset V) (r : V → V → Prop) [DecidableRel r] :
    (∑ a ∈ A, (B.filter (fun b => r a b)).card) =
      ∑ b ∈ B, (A.filter (fun a => r a b)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm
omit [Fintype V] [DecidableEq V] in
theorem cancel {G : SimpleGraph V} [DecidableRel G.Adj] (A B C : Finset V) (k w : ℕ)
    (row : ∀ a ∈ A, (C.filter (fun y => G.dist a y = 2)).card +
        (B.filter (fun b => G.dist a b ≤ 2)).card ≤ k)
    (col : ∀ b ∈ B, (C.filter (fun y => G.Adj b y)).card ≤
        (A.filter (fun a => G.dist a b ≤ 2)).card)
    (width : ∀ y ∈ C, w ≤ (A.filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card) :
    w * C.card ≤ k * A.card := by
  classical
  have h := sum_le_sum width
  have r := sum_le_sum row
  have c := sum_le_sum col
  rw [sum_add_distrib] at h r
  rw [←switch A C (fun a y => G.dist a y = 2), ←switch B C G.Adj] at h
  rw [←switch A B (fun a b => G.dist a b ≤ 2)] at c
  simpa [Nat.mul_comm] using (show C.card * w ≤ A.card * k by
    simp only [sum_const, smul_eq_mul] at h r
    omega)
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
theorem pair_cap (D E : Finset V) (hDE : Disjoint D E) {u : V} {k : ℕ}
    (hd : ∀ v ∈ D, G.dist u v = 2) (he : ∀ v ∈ E, G.dist u v = 2)
    (cap : G.distEven u ≤ k+1) : D.card + E.card ≤ k := by
  classical
  let pos := (univ.filter (fun v => Even (G.dist u v))).erase u
  have hpos : pos.card ≤ k := by
    change (univ.filter (fun v => Even (G.dist u v))).card ≤ k+1 at cap
    have hself : u ∈ univ.filter (fun v => Even (G.dist u v)) := by simp
    dsimp [pos]
    rw [card_erase_of_mem hself]
    omega
  have sub : D ∪ E ⊆ pos := by
    intro v hv
    have two : G.dist u v = 2 := (mem_union.mp hv).elim (hd v) (he v)
    have ne : v ≠ u := by rintro rfl; simp at two
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by rw [two]; decide⟩⟩
  have h := (card_le_card sub).trans hpos
  rwa [card_union_of_disjoint hDE] at h
theorem column (hc : G.Connected) (x b u : V) (C : Finset V) {k : ℕ}
    (root : k ≤ G.degree x) (pred₁ : G.Adj x u) (pred₂ : G.Adj u b)
    (layer : ∀ y ∈ C, G.dist x y = 3) (cap : G.distEven u ≤ k+1) :
    (C.filter (fun y => G.Adj b y)).card + (G.degree x-k) ≤
       ((G.neighborFinset x).filter (fun a => G.dist a b ≤ 2)).card := by
  classical
  let A := G.neighborFinset x
  let D := A.filter (fun a => G.dist u a = 2)
  let E := C.filter (fun y => G.Adj b y)
  have near (a : V) (ha : a ∈ A) : G.dist x a = 1 :=
    dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp ha)
  have one := dist_eq_one_iff_adj.mpr pred₁
  have ub := dist_eq_one_iff_adj.mpr pred₂
  have dd : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro v hv hy
    have h₁ := near _ (mem_filter.mp hv).1
    have h₂ := layer _ (mem_filter.mp hy).1
    omega
  have cp := pair_cap (G:=G) D E dd (fun _ h => (mem_filter.mp h).2) (by
    intro y hy
    obtain ⟨hy,hby⟩ := mem_filter.mp hy
    have hxy := layer _ hy
    have low := hc.dist_triangle (u:=x) (v:=u) (w:=y)
    have up := hc.dist_triangle (u:=u) (v:=b) (w:=y)
    rw [ub,dist_eq_one_iff_adj.mpr hby] at up
    omega) cap
  have sub : A.filter (fun a => ¬G.dist u a = 2) ⊆
      A.filter (fun a => G.dist a b ≤ 2) := by
    intro a ha
    obtain ⟨ha,hne⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,?_⟩
    have hux := dist_eq_one_iff_adj.mpr pred₁.symm
    have up := hc.dist_triangle (u:=u) (v:=x) (w:=a)
    have up' := hc.dist_triangle (u:=a) (v:=u) (w:=b)
    rw [show G.dist a u = G.dist u a from SimpleGraph.dist_comm] at up'
    have hxa := near a ha
    omega
  have part := A.card_filter_add_card_filter_not (fun a => G.dist u a = 2)
  have cardA : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  have bound := card_le_card sub
  change D.card + _ = _ at part
  change E.card + _ ≤ (A.filter _).card
  omega
theorem row_bound_with_deficit (hc : G.Connected) (x a : V) (B C : Finset V) {k : ℕ}
    (hxa : G.Adj x a) (maxd : G.degree a ≤ G.degree x)
    (hB : ∀ b ∈ B, G.dist x b = 2) (hC : ∀ y ∈ C, G.dist x y = 3)
    (cap : G.distEven a ≤ k+1) :
    (C.filter (fun y => G.dist a y = 2)).card +
      (B.filter (fun b => G.dist a b ≤ 2)).card + (G.degree x-G.degree a) ≤ k := by
  classical
  let A := G.neighborFinset x
  let D := A.filter (fun v => G.dist a v = 2)
  let N := A.filter (fun v => ¬G.dist a v = 2)
  let T := B.filter (fun v => G.dist a v ≤ 2)
  let P := T.filter (fun v => G.dist a v = 2)
  let Q := T.filter (fun v => ¬G.dist a v = 2)
  let Y := C.filter (fun v => G.dist a v = 2)
  have near (v : V) (h : v ∈ A) : G.dist x v = 1 :=
    dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp h)
  have hax := dist_eq_one_iff_adj.mpr hxa.symm
  have bd (v : V) (h : v ∈ Q) : G.dist x v = 2 :=
    hB _ (mem_filter.mp (mem_filter.mp h).1).1
  have ad (v : V) (h : v ∈ N.erase a) : G.dist x v = 1 :=
    near _ (mem_filter.mp (mem_erase.mp h).2).1
  have disj : Disjoint (N.erase a) Q := by
    rw [Finset.disjoint_left]
    intro v hv hq
    have := ad _ hv
    have := bd _ hq
    omega
  have nx : x ∉ N.erase a ∪ Q := by
    intro h
    rcases mem_union.mp h with h|h
    · simpa using ad _ h
    · simpa using bd _ h
  have sub : insert x (N.erase a ∪ Q) ⊆ G.neighborFinset a := by
    intro v hv
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_insert.mp hv with rfl|hv
    · exact hxa.symm
    apply dist_eq_one_iff_adj.mp
    rcases mem_union.mp hv with hv|hv
    · have h₂ := (mem_filter.mp (mem_erase.mp hv).2).2
      have h₃ := hc.dist_triangle (u:=a) (v:=x) (w:=v)
      have h₄ := ad _ hv
      have hz : G.dist a v ≠ 0 := fun eq => (mem_erase.mp hv).1 (hc.dist_eq_zero_iff.mp eq).symm
      omega
    · have h₂ := (mem_filter.mp hv).2
      have h₃ := (mem_filter.mp (mem_filter.mp hv).1).2
      have h₄ := bd _ hv
      have h₅ := dist_eq_one_iff_adj.mpr hxa
      have hz : G.dist a v ≠ 0 := by
        intro eq
        have id := hc.dist_eq_zero_iff.mp eq
        subst v
        omega
      omega
  have size := card_le_card sub
  rw [card_insert_of_notMem nx, card_union_of_disjoint disj, G.card_neighborFinset_eq_degree] at size
  have haN : a ∈ N := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxa, by simp⟩
  have erased := card_erase_add_one haN
  have partA : D.card + N.card = A.card := A.card_filter_add_card_filter_not _
  have cA : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  have qd : Q.card + (G.degree x-G.degree a) ≤ D.card := by omega
  have dp : Disjoint D P := by
    rw [Finset.disjoint_left]
    intro v hv hp
    have h₁ := near _ (mem_filter.mp hv).1
    have h₂ := hB _ (mem_filter.mp (mem_filter.mp hp).1).1
    omega
  have dy : Disjoint (D ∪ P) Y := by
    rw [Finset.disjoint_left]
    intro v hp hy
    have h₃ := hC _ (mem_filter.mp hy).1
    rcases mem_union.mp hp with hv|hv
    · have h₁ := near _ (mem_filter.mp hv).1
      omega
    · have h₂ := hB _ (mem_filter.mp (mem_filter.mp hv).1).1
      omega
  have three := pair_cap (G:=G) (D ∪ P) Y dy (by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact (mem_filter.mp hv).2
    · exact (mem_filter.mp hv).2) (fun _ hv => (mem_filter.mp hv).2) cap
  rw [card_union_of_disjoint dp] at three
  have partT : P.card + Q.card = T.card := T.card_filter_add_card_filter_not _
  change Y.card + T.card + (G.degree x-G.degree a) ≤ k
  omega
theorem row_bound (hc : G.Connected) (x a : V) (B C : Finset V) {k : ℕ}
    (hxa : G.Adj x a) (maxd : G.degree a ≤ G.degree x)
    (hB : ∀ b ∈ B, G.dist x b = 2) (hC : ∀ y ∈ C, G.dist x y = 3)
    (cap : G.distEven a ≤ k+1) :
    (C.filter (fun y => G.dist a y = 2)).card +
      (B.filter (fun b => G.dist a b ≤ 2)).card ≤ k := by
  have h := row_bound_with_deficit hc x a B C hxa maxd hB hC cap
  omega
theorem full_column_cancellation (hc : G.Connected) (x : V) (B C : Finset V) {k w : ℕ}
    (hmax : ∀ a, G.degree a ≤ G.degree x) (large : k ≤ G.degree x)
    (hB : ∀ b ∈ B, G.dist x b = 2)
    (pred : ∀ b ∈ B, ∃ u, G.Adj x u ∧ G.Adj u b)
    (hC : ∀ y ∈ C, G.dist x y = 3) (cap : ∀ a, G.distEven a ≤ k+1)
    (width : ∀ y ∈ C, w ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card) :
    w * C.card ≤ k * G.degree x := by
  rw [←G.card_neighborFinset_eq_degree]
  apply cancel _ _ _ _ _ _ _ width
  · intro a ha
    exact row_bound hc x a B C ((G.mem_neighborFinset _ _).mp ha) (hmax a) hB hC (cap a)
  · intro b hb
    obtain ⟨u,hu,hub⟩ := pred b hb
    have H := column hc x b u C large hu hub hC (cap u)
    omega
theorem geodesic_cost (hc : G.Connected) (x i j y : V) (B : Finset V)
    (allB : ∀ b, G.dist x b = 2 → b ∈ B)
    (hxi : G.Adj x i) (_hij : G.Adj i j) (hjy : G.Adj j y) (far : G.dist x y = 3) :
    (G.neighborFinset x ∩ G.neighborFinset j).card +
      (G.neighborFinset y ∩ G.neighborFinset i).card ≤
        ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
          (B.filter (fun b => G.Adj b y)).card := by
  apply Nat.add_le_add
  · apply card_le_card
    intro a ha
    obtain ⟨hxa,hja⟩ := mem_inter.mp ha
    refine mem_filter.mpr ⟨hxa,?_⟩
    have lower := hc.dist_triangle (u:=x) (v:=a) (w:=y)
    have upper := hc.dist_triangle (u:=a) (v:=j) (w:=y)
    have xa := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hxa)
    have aj := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hja).symm
    have jy := dist_eq_one_iff_adj.mpr hjy
    omega
  · apply card_le_card
    intro b hb
    obtain ⟨hyb,hib⟩ := mem_inter.mp hb
    have byedge := ((G.mem_neighborFinset _ _).mp hyb).symm
    refine mem_filter.mpr ⟨allB b ?_,byedge⟩
    have lower := hc.dist_triangle (u:=x) (v:=b) (w:=y)
    have upper := hc.dist_triangle (u:=x) (v:=i) (w:=b)
    have xi := dist_eq_one_iff_adj.mpr hxi
    have ib := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hib)
    have bdist := dist_eq_one_iff_adj.mpr byedge
    omega
end Graph189ColumnCancel
end

section
namespace Graph189RootWidth
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V}
theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
    ∃ a, G.dist x a = j ∧ G.Adj a z := by
  have hr : G.dist z x = j+1 := by rwa [dist_comm]
  have hp : G.Reachable z x := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hp.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons he tail =>
    rename_i a
    have ht : tail.length = j := by rw [Walk.length_cons,hr] at hlen; omega
    have hh : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := he.diff_dist_adj (u := x)
    exact ⟨a,by omega,he.symm⟩
def width (n k d : ℕ) : ℕ := (2*n+k*d-(4*k+k*k)+k)/(k+1)
theorem width_le {n k d t : ℕ}
    (h : 2*n+k*d ≤ 4*k+k*k+(k+1)*t) : width n k d ≤ t := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mpr
  have hsub : 2*n+k*d-(4*k+k*k) ≤ (k+1)*t := by omega
  rw [Nat.succ_mul t (k+1), Nat.mul_comm t (k+1)]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem root_width_bound (hc : G.Connected)
    (hcap : MaxEvenBound G) :
    width (Fintype.card V) G.secondSmallestDegree G.maxDegree *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.maxDegree := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  let B := univ.filter (fun b => G.dist x b = 2)
  let C := Graph189HighThirdLayer.highThird G x
  have hmax (a : V) : G.degree a ≤ G.degree x := hx ▸ G.degree_le_maxDegree a
  obtain ⟨p,q,hpq⟩ := exists_pair_ne V
  have large : k ≤ G.degree x := by
    rcases degree_pair (G := G) p q hpq with hp | hq
    · exact hp.trans (hmax p)
    · exact hq.trans (hmax q)
  have cap (a : V) : G.distEven a ≤ k+1 := by
    have hh := (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ a))).trans hcap
    simpa [k,Nat.add_comm] using hh
  have hB (b : V) (hb : b ∈ B) : G.dist x b = 2 := (mem_filter.mp hb).2
  have pred (b : V) (hb : b ∈ B) : ∃ i, G.Adj x i ∧ G.Adj i b := by
    obtain ⟨i,hi,hb'⟩ := predecessor (j := 1) (hB b hb)
    exact ⟨i, dist_eq_one_iff_adj.mp hi, hb'⟩
  have hC (y : V) (hy : y ∈ C) : G.dist x y = 3 := (mem_filter.mp hy).2.1
  have w (y : V) (hy : y ∈ C) :
      width n k (G.degree x) ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card := by
    obtain ⟨j,hj,hjy⟩ := predecessor (j := 2) (hC y hy)
    obtain ⟨i,hi,hij⟩ := predecessor (j := 1) hj
    have hxi := dist_eq_one_iff_adj.mp hi
    have hw := Graph189RetainedWidth.geodesic_degree_width hc hxi hij hjy (hC y hy) cap
    have hky : k ≤ G.degree y := (mem_filter.mp hy).2.2
    have hdeg := Nat.mul_le_mul_left k hky
    apply le_trans _ (Graph189ColumnCancel.geodesic_cost hc x i j y B
      (fun b hb => mem_filter.mpr ⟨mem_univ b,hb⟩) hxi hij hjy (hC y hy))
    apply width_le
    dsimp only [n]
    nlinarith only [hw,hdeg]
  have pay := Graph189ColumnCancel.full_column_cancellation hc x B C hmax large hB pred hC cap w
  have layer := Graph189HighThirdLayer.card_highThird_at_max hc hcap x hx.symm
  change n - G.maxDegree - k - 2 ≤ C.card at layer
  rw [hx] at layer ⊢
  exact (Nat.mul_le_mul_left (width n k (G.degree x)) layer).trans pay
end Graph189RootWidth
end

section
namespace Graph189RootedOreCount
open SimpleGraph Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem bad_wedge_of_successors (u : V) (W : Finset V) (succ : V → V)
    (hn : W.Nonempty) (inj : Set.InjOn succ (↑W : Set V))
    (touch : ∀ w ∈ W, G.Adj u w)
    (miss : ∀ w ∈ W, succ w ≠ u ∧ ¬G.Adj u (succ w))
    (indep : ∀ a ∈ W, ∀ b ∈ W, ¬G.Adj (succ a) (succ b))
    (common : ∀ w ∈ W, ∀ v, G.Adj u v → G.Adj (succ w) v → v ∈ W) :
    ∃ w ∈ W, G.degree u + G.degree (succ w) <
      (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset (succ w)).card := by
  classical
  let U := W.image succ
  by_contra! hall
  have row (w : V) (hw : w ∈ W) :
      ((U.filter fun v => G.Adj w v)).card + 1 ≤ ((W.filter fun v => G.Adj v (succ w))).card := by
    let A := G.neighborFinset u
    let B := G.neighborFinset (succ w)
    let C := G.neighborFinset w
    let D := C \ (A ∪ B)
    have hu : D ∪ (A ∪ B) = (A ∪ C) ∪ B := by ext a; simp [D]; tauto
    have dis : Disjoint D (A ∪ B) := by
      rw [Finset.disjoint_left]
      exact fun _ h => (Finset.mem_sdiff.mp h).2
    have join := Finset.card_union_of_disjoint dis
    rw [hu] at join
    have oi := Finset.card_union_add_card_inter A B
    have ah : A.card = G.degree u := G.card_neighborFinset_eq_degree u
    have bh : B.card = G.degree (succ w) := G.card_neighborFinset_eq_degree _
    have localbound := hall w hw
    change ((A ∪ C) ∪ B).card ≤ G.degree u + G.degree (succ w) at localbound
    have bound : D.card ≤ (A ∩ B).card := by omega
    have hsub : insert u ((U.filter fun v => G.Adj w v)) ⊆ D := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · apply Finset.mem_sdiff.mpr
        refine ⟨(G.mem_neighborFinset _ _).mpr (touch w hw).symm,?_⟩
        intro hum
        rcases Finset.mem_union.mp hum with ha | hb
        · exact ((G.mem_neighborFinset _ _).mp ha).ne rfl
        · exact (miss _ hw).2 ((G.mem_neighborFinset _ _).mp hb).symm
      · obtain ⟨hvU,hvA⟩ := Finset.mem_filter.mp hv
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hvU
        apply Finset.mem_sdiff.mpr
        refine ⟨(G.mem_neighborFinset _ _).mpr hvA,?_⟩
        intro h
        rcases Finset.mem_union.mp h with ha | hB
        · exact (miss _ hb).2 ((G.mem_neighborFinset _ _).mp ha)
        · exact (indep _ hw _ hb) ((G.mem_neighborFinset _ _).mp hB)
    have hout : u ∉ (U.filter fun v => G.Adj w v) := by
      intro hu
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
      exact (miss _ hb).1 he
    have small := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hout] at small
    have other : A ∩ B ⊆ (W.filter fun v => G.Adj v (succ w)) := by
      intro v hv
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv
      have e₁ := (G.mem_neighborFinset _ _).mp h₁
      have e₂ := (G.mem_neighborFinset _ _).mp h₂
      exact Finset.mem_filter.mpr ⟨common _ hw v e₁ e₂,e₂.symm⟩
    exact small.trans (bound.trans (Finset.card_le_card other))
  have rows := Finset.sum_le_sum row
  have dbl : (∑ w ∈ W, (U.filter fun v => G.Adj w v).card) =
      ∑ v ∈ U, (W.filter fun w => G.Adj w v).card := by
    classical
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have im : (∑ v ∈ U, ((W.filter fun w => G.Adj w v)).card) =
      ∑ w ∈ W, ((W.filter fun v => G.Adj v (succ w))).card := Finset.sum_image inj
  rw [im] at dbl
  rw [Finset.sum_add_distrib] at rows
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at rows
  have pos := hn.card_pos
  omega
end Graph189RootedOreCount
end

section
namespace Graph189WedgeOrder
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem local_ore_of_order (hc : G.Connected) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : ¬G.Adj y z)
    {k r : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (hdeg : G.degree x + G.distEven x ≤ G.degree y + G.degree z + r + 1)
    (hn : (3+r)*k+1 < Fintype.card V) :
    (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card ≤ G.degree y + G.degree z := by
  have h := wedge_order hc hxy hxz hyz cap
  let U := (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card
  change U ≤ G.degree y + G.degree z
  change Fintype.card V + (k+1)*U ≤ _ at h
  by_contra! bad
  have hm := Nat.mul_le_mul_left k (show G.degree y+G.degree z+1 ≤ U by omega)
  have hd := Nat.mul_le_mul_left k hdeg
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add k (G.degree x) (G.distEven x)] at h
  rw [Nat.add_mul, Nat.mul_comm r k] at hn
  simp only [Nat.mul_add, Nat.mul_one] at hm hd
  omega
end Graph189WedgeOrder
end

section
namespace Graph189RootedTrace
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem rooted_local_ore (hc : G.Connected) (z : V)
    (ore : ∀ {u w v : V}, u ≠ z → v ≠ z → G.Adj u w → G.Adj w v → ¬G.Adj u v →
      (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset v).card ≤
        G.degree u + G.degree v) :
    ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  obtain ⟨v,P,hp,longest⟩ := Graph189RootedPath.exists_rooted_longest G z
  refine ⟨v,P,hp.isHamiltonian_iff.mpr ?_⟩
  intro x
  by_contra hx
  obtain ⟨u,hu,hcP⟩ := Graph189RootedPath.exists_exterior_contact P hc ⟨x,hx⟩
  obtain ⟨W,succ,hn,hi,ht,hm,ha,hc',hs,huz⟩ :=
    Graph189RootedPath.successors_of_rooted_longest P hp longest hu hcP
  obtain ⟨w,hw,hbad⟩ := Graph189RootedOreCount.bad_wedge_of_successors u W succ hn hi ht hm ha hc'
  exact (not_lt_of_ge (ore huz (hs _ hw).2 (ht _ hw) (hs _ hw).1 (hm _ hw).2)) hbad
theorem of_order [Nontrivial V] (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (large : (3+(G.maxDegree-G.secondSmallestDegree))*G.secondSmallestDegree+1 < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  classical
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (u : V) (hu : u ≠ z) : G.secondSmallestDegree ≤ G.degree u := by
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G := G) u z hu with h|h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree u)
  have cap (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have hb := (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ v))).trans hcap
    omega
  refine ⟨z,hz.symm,rooted_local_ore hc z ?_⟩
  intro u w v hu hv eu ev huv
  have hmax := G.degree_le_maxDegree w
  have highu := high u hu
  have highv := high v hv
  have hm := G.degree_le_maxDegree u
  have e := cap w
  have hbound : G.degree w + G.distEven w ≤
      G.degree u + G.degree v + (G.maxDegree-G.secondSmallestDegree) + 1 := by omega
  have loc := Graph189WedgeOrder.local_ore_of_order hc eu.symm ev huv cap hbound large
  simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using loc
end Graph189RootedTrace
end

section
namespace Graph189DegreeCeiling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
    ∃ a, G.dist x a = j ∧ G.Adj a z := by
  have hr : G.dist z x = j+1 := by rwa [dist_comm]
  have hp : G.Reachable z x := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hp.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons he tail =>
    rename_i a
    have ht : tail.length = j := by rw [Walk.length_cons,hr] at hlen; omega
    have hh : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := he.diff_dist_adj (u := x)
    exact ⟨a,by omega,he.symm⟩
theorem degree_le_three_mul_of_distance_two_cap (hc : G.Connected) {k : ℕ}
    (limited : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ k) {z : V} (hz : G.degree z ≤ k) (x : V) :
    G.degree x ≤ 3*k := by
  classical
  let D (v : V) := univ.filter (fun w => G.dist v w = 2)
  have two {v a w : V} (hva : G.Adj v a) (haw : G.Adj a w)
      (hne : v ≠ w) (hn : ¬G.Adj v w) : w ∈ D v := by
    have upper := hc.dist_triangle (u := v) (v := a) (w := w)
    rw [dist_eq_one_iff_adj.mpr hva,dist_eq_one_iff_adj.mpr haw] at upper
    have h0 : G.dist v w ≠ 0 := fun e => hne (hc.dist_eq_zero_iff.mp e)
    have h1 : G.dist v w ≠ 1 := fun e => hn (dist_eq_one_iff_adj.mp e)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  let N := G.neighborFinset x
  have degreeN : N.card = G.degree x := G.card_neighborFinset_eq_degree x
  have bound {A B C : Finset V} (sub : N ⊆ (A ∪ B) ∪ C)
      (a : A.card ≤ k) (b : B.card ≤ k) (c : C.card ≤ k) : G.degree x ≤ 3*k := by
    have h := card_le_card sub
    have h1 := card_union_le A B
    have h2 := card_union_le (A ∪ B) C
    omega
  have hnz : (G.neighborFinset z).card ≤ k := (G.card_neighborFinset_eq_degree z).le.trans hz
  by_cases eq : x = z
  · subst x
    omega
  by_cases adj : G.Adj x z
  · have one : 1 ≤ k := by
      have hsub : {x} ⊆ G.neighborFinset z := singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr adj.symm)
      have h := card_le_card hsub
      simp only [card_singleton] at h
      omega
    apply bound (A := D z) (B := G.neighborFinset z) (C := {z}) _ (limited z) hnz (by simpa using one)
    intro w hw
    have hxw := (G.mem_neighborFinset _ _).mp hw
    by_cases same : z = w
    · exact mem_union_right _ (mem_singleton.mpr same.symm)
    by_cases hzw : G.Adj z w
    · exact mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset _ _).mpr hzw))
    exact mem_union_left _ (mem_union_left _ (two adj.symm hxw same hzw))
  by_cases h2 : G.dist x z = 2
  · obtain ⟨u,hu,huz⟩ := predecessor (j := 1) h2
    have hxu := dist_eq_one_iff_adj.mp hu
    apply bound (A := D u) (B := D z) (C := G.neighborFinset z) _ (limited u) (limited z) hnz
    intro w hw
    have hxw := (G.mem_neighborFinset _ _).mp hw
    by_cases hzw : G.Adj z w
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hzw)
    by_cases huw : G.Adj u w
    · exact mem_union_left _ (mem_union_right _ (two huz.symm huw (fun e => by subst w; exact adj hxw) hzw))
    exact mem_union_left _ (mem_union_left _ (two hxu.symm hxw (fun e => by subst w; exact hzw huz.symm) huw))
  have d0 : G.dist x z ≠ 0 := fun e => eq (hc.dist_eq_zero_iff.mp e)
  have d1 : G.dist x z ≠ 1 := fun e => adj (dist_eq_one_iff_adj.mp e)
  have reach (gap : ℕ) (t : V) (dt : G.dist x t = 3+gap) : ∃ w, G.dist x w = 3 := by
    induction gap generalizing t with
    | zero => exact ⟨t,by omega⟩
    | succ j ih =>
      obtain ⟨a,ha,_⟩ := predecessor (j := 3+j) (z := t) (by omega)
      exact ih a ha
  obtain ⟨t,ht⟩ := reach (G.dist x z-3) z (by omega)
  obtain ⟨v,hv,hvt⟩ := predecessor (j := 2) ht
  obtain ⟨u,hu,huv⟩ := predecessor (j := 1) hv
  have hxu := dist_eq_one_iff_adj.mp hu
  apply bound (A := D u) (B := D v) (C := D t) _ (limited u) (limited v) (limited t)
  intro w hw
  have hxw := (G.mem_neighborFinset _ _).mp hw
  have dxw := dist_eq_one_iff_adj.mpr hxw
  have hwt : ¬G.Adj t w := by
    intro htw
    have hh := hc.dist_triangle (u := x) (v := w) (w := t)
    rw [dxw,dist_eq_one_iff_adj.mpr htw.symm] at hh
    omega
  by_cases hvw : G.Adj v w
  · exact mem_union_right _ (two hvt.symm hvw (fun e => by subst w; omega) hwt)
  by_cases huw : G.Adj u w
  · exact mem_union_left _ (mem_union_right _ (two huv.symm huw (fun e => by subst w; omega) hvw))
  exact mem_union_left _ (mem_union_left _ (two hxu.symm hxw (fun e => by subst w; exact hvw huv.symm) huw))
end Graph189DegreeCeiling
end

section
namespace Graph189DegreeCeiling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem degree_le_three_mul (hc : G.Connected) {k : ℕ}
    (cap : ∀ v, G.distEven v ≤ k+1) {z : V} (hz : G.degree z ≤ k) (x : V) :
    G.degree x ≤ 3*k := by
  classical
  let D (v : V) := univ.filter (fun w => G.dist v w = 2)
  have limited (v : V) : (D v).card ≤ k := by
    have sub : insert v (D v) ⊆ univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
      · have h2 := (mem_filter.mp h).2
        exact mem_filter.mpr ⟨mem_univ _,by simp [h2]⟩
    have notmem : v ∉ D v := by simp [D]
    have h := card_le_card sub
    rw [card_insert_of_notMem notmem] at h
    change _ ≤ G.distEven v at h
    have := cap v
    omega
  exact degree_le_three_mul_of_distance_two_cap hc limited hz x
theorem maxDegree_le_three_mul_secondSmallestDegree [Nontrivial V] (hc : G.Connected)
    (cap : EvenBound G) :
    G.maxDegree ≤ 3 * G.secondSmallestDegree := by
  classical
  let ds := G.degreeSequence
  have len : 1 < ds.length := by
    simpa [ds, degreeSequence] using Fintype.one_lt_card (α := V)
  have mem : G.secondSmallestDegree ∈ ds := by
    change ds.getD 1 0 ∈ ds
    cases he : ds with
    | nil => simp [he] at len
    | cons a tail =>
      cases he2 : tail with
      | nil => simp [he, he2] at len
      | cons b rest => simp
  have hm : G.secondSmallestDegree ∈ Finset.univ.val.map (fun v : V => G.degree v) := by
    simpa [ds, degreeSequence] using mem
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
  exact G.maxDegree_le_of_forall_degree_le _
    (degree_le_three_mul hc (fun v => by simpa [Nat.add_comm] using cap v) hz.le)
end Graph189DegreeCeiling
end

section
namespace Graph189ActualScalarWidth
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem bounds (hc : G.Connected)
    (cap : MaxEvenBound G)
    (hn : ¬Traceable G)
    (har : 4*G.secondSmallestDegree+2 ≤ Fintype.card V) :
    let k : ℤ := G.secondSmallestDegree
    let n : ℤ := Fintype.card V
    let e : ℤ := (G.maxDegree-G.secondSmallestDegree : ℕ)
    let w : ℤ := Graph189RootWidth.width (Fintype.card V) G.secondSmallestDegree G.maxDegree
    0 ≤ e ∧ e≤2*k ∧ n≤3*k+1+k*e ∧
      2*(n-2*k)+k*e≤(k+1)*w ∧ w*(n-2*k-e-2) ≤ k*(k+e) := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  let Δ := G.maxDegree
  let e := Δ-k
  let w := Graph189RootWidth.width n k Δ
  let l := n-Δ-k-2
  have cap' (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have dmax : Δ≤3*k := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc cap'
  have dmin : k ≤ Δ := by
    obtain ⟨a,b,ne⟩ := exists_pair_ne V
    rcases degree_pair (G:=G) a b ne with h|h
    · exact h.trans (G.degree_le_maxDegree a)
    · exact h.trans (G.degree_le_maxDegree b)
  have ore : n≤(3+e)*k+1 := by
    by_contra! h
    obtain ⟨z,_,v,path,hp⟩ := Graph189RootedTrace.of_order hc cap h
    exact hn ⟨z,v,path,hp⟩
  change 4*k+2 ≤ n at har
  have de : k+e=Δ := by dsimp [e]; omega
  have dl : l+Δ+k+2=n := by dsimp [l]; omega
  have root := Graph189RootWidth.root_width_bound hc cap
  change w*l ≤ k*Δ at root
  let a := 2*n+k*Δ-(4*k+k*k)
  have hr := Nat.div_add_mod (a+k) (k+1)
  have hm := Nat.mod_lt (a+k) (by omega : 0 < k+1)
  change (k+1)*w+(a+k) % (k+1)=a+k at hr
  have kh := Nat.mul_le_mul_left k dmin
  have big : 4*k+k*k≤2*n+k*Δ := by omega
  have round : 2*n+k*Δ≤(k+1)*w+4*k+k*k := by dsimp [a] at hr hm; omega
  rw [← de] at round root dl
  have roundZ : 2*(n:ℤ)+(k:ℤ)*(k+e)≤(k+1:ℤ)*w+4*(k:ℤ)+k*k := by exact_mod_cast round
  have rootZ : (w:ℤ)*l≤(k:ℤ)*(k+e) := by exact_mod_cast root
  have oreZ : (n:ℤ)≤(3+(e:ℤ))*(k:ℤ)+1 := by exact_mod_cast ore
  have lz : (l:ℤ)+(k+e:ℤ)+k+2=n := by exact_mod_cast dl
  have left : (n:ℤ)-2*k-e-2=l := by omega
  change 0≤(e:ℤ) ∧ (e:ℤ)≤2*k ∧ (n:ℤ)≤3*k+1+k*e ∧
    2*((n:ℤ)-2*k)+k*e≤(k+1:ℤ)*w ∧ (w:ℤ)*((n:ℤ)-2*k-e-2) ≤ k*(k+e)
  refine ⟨by positivity,?_,by nlinarith only [oreZ],by nlinarith only [roundZ],?_⟩
  · exact_mod_cast (show e≤2*k by omega)
  · rwa [left]
end Graph189ActualScalarWidth
end

section
open SimpleGraph Finset Graph189ExteriorDegreeCycle Graph189UniversalCycle
namespace Graph189HighConnectivityQuarter
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem order_at_index (cap : MaxEvenBound G)
    (nontrace : ¬ Traceable G)
    {l : ℕ} (three : 3 ≤ l) (enough : l ≤ G.vertexConnectivity)
    (range : 4*l ≤ G.secondSmallestDegree+5) :
    (l+1)*(G.secondSmallestDegree-l+2) ≤ Fintype.card V+1 := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  change 4*l ≤ k+5 at range
  have point (v : V) : G.distEven v ≤ k+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    change _ ≤ 1+k at h
    omega
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have minz : G.degree z=G.minDegree := hz.symm
  by_cases H : ∃ x y, ∃ p : (G.induce {v : V | v≠z}).Walk x y, p.IsHamiltonian
  · obtain ⟨x,y,p,hp⟩ := H
    have low := low_of_traceable_minimum_deletion (by omega) point nontrace z minz p hp
    exact Graph189ExteriorGap.order_of_traceable_low_deletion z low point nontrace p hp three
        (by change 2*l ≤ k; omega) (enough.trans (Graph189CutSides.connectivity_le_degree z))
  · have order := minimum_bondy_order z minz nontrace H point three
        (enough.trans (completeAt_connectivity z)) range
    change (l+1)*(k-l+2)-1 ≤ n at order
    change (l+1)*(k-l+2) ≤ n+1
    omega
theorem traceable_six (hc : G.Connected)
    (cap : MaxEvenBound G)
    (small : 19 ≤ G.secondSmallestDegree) (large : G.secondSmallestDegree ≤ 25)
    (enough : 6 ≤ G.vertexConnectivity) :
    Traceable G := by
  classical
  by_contra nontrace
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  change 19 ≤ k at small
  change k ≤ 25 at large
  have lower := order_at_index cap nontrace (l := 6) (by decide) enough
    (by change 4*6 ≤ k+5; omega)
  change (6+1)*(k-6+2) ≤ n+1 at lower
  have lowerZ : 7*((k:ℤ)-4)-1 ≤ (n:ℤ) := by omega
  have width := Graph189ActualScalarWidth.bounds hc cap nontrace
    (by change 4*k+2 ≤ n; omega)
  exact Graph189SixIndexOrder.impossible (by exact_mod_cast small) (by exact_mod_cast large)
    lowerZ width.1 width.2.1 width.2.2.2.1 width.2.2.2.2
end Graph189HighConnectivityQuarter
end

section
open SimpleGraph Finset Graph189UniversalCycle Graph189ExteriorDegreeCycle
namespace Graph189DegreeTwoOriginal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (conn : 2 ≤ G.vertexConnectivity) (z : V) (degree : G.degree z=2) (large : 7 ≤ G.secondSmallestDegree) :
    Traceable G := by
  classical
  have upper (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using upper v
  by_cases H : ∃ a b, ∃ p : (G.induce {v : V | v≠z}).Walk a b, p.IsHamiltonian
  · obtain ⟨a,b,p,hp⟩ := H
    exact Graph189DegreeTwoDeletion.traceable hc z degree point large p hp
  by_contra nontrace
  obtain ⟨w,hw⟩ := G.exists_minimal_degree_vertex
  have lm := Graph189CutSides.connectivity_le_degree (G:=G) w
  have zm := G.minDegree_le_degree z
  have zc := Graph189CutSides.connectivity_le_degree (G:=G) z
  have minimum : G.degree z=G.minDegree := by omega
  have maxk := (secondDegree_le_completeAt_minDegree (G:=G) z minimum).trans
    ((completeAt G z).minDegree_le_degree z)
  rw [completeAt_degree_self] at maxk
  have room : G.vertexConnectivity < Fintype.card V-1 := by omega
  have free (T : Finset V) (size : T.card=G.vertexConnectivity) (inside : z∈T) :
      (G.induce {v : V | v∉T}).Connected := by
    by_contra bad
    have survives : ∃ v, v∉T := by
      by_contra! full
      have eq := eq_univ_iff_forall.mpr full
      rw [eq,card_univ] at size
      omega
    obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected T survives bad
    have bound := sides.anchor_degree (fun U h => Graph189CutSides.connected_after_smaller_deletion
      (G:=G) U (h.trans_eq size)) upper inside
    omega
  have lift := completeAt_connectivity_add_one z room free
  have lower := minimum_bondy_order z minimum nontrace H point (l:=3) (by decide) (by omega) (by omega)
  change 4*(G.secondSmallestDegree-3+2)-1 ≤ Fintype.card V at lower
  have bound := Graph189LayerCutoff.order_of_small_degree G hc z G.secondSmallestDegree point
    (by rw [degree]; omega)
  rw [degree] at bound
  omega
end Graph189DegreeTwoOriginal
end

section
open SimpleGraph Finset
namespace Graph189ParentConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem two_of_deletions (hc : G.Connected) (order : 3 ≤ Fintype.card V)
    (deletion : ∀ z : V, (G.induce {v : V | v≠z}).Connected) : 2 ≤ G.vertexConnectivity := by
  classical
  let M : Set ℕ := {j | ∃ S : Finset V, S.card=j ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card=Fintype.card V-1)}
  have h : G.vertexConnectivity=sInf M := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬Fintype.card V≤1)]
  obtain ⟨z⟩ := hc.nonempty
  have ex : M.Nonempty := ⟨_,univ.erase z,rfl,Or.inr (by simp)⟩
  rw [h]
  obtain ⟨T,sz,bad|full⟩ := Nat.sInf_mem ex
  · by_contra! small
    apply bad
    change (G.induce {v : V | v∉T}).Connected
    by_cases empty : T=∅
    · subst T
      rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
      exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show T.card=1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      omega)
    rw [show {w : V | w∉({v} : Finset V)}={w : V | w≠v} by ext; simp]
    exact deletion v
  · omega
end Graph189ParentConnectivity
end
