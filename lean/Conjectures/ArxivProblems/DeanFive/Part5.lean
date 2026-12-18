import Conjectures.ArxivProblems.DeanFive.Part4

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M5
namespace DeanK5
open SimpleGraph
def Cross {X : Type} (G : SimpleGraph X) (S T : Finset X) : Prop :=
  ∀ a∈S,∀ b∈T,G.Adj a b
def Missing {X : Type} (G : SimpleGraph X) (S T : Finset X) (x y : X) : Prop :=
  x∈S∧y∈T∧∀ a∈S,∀ b∈T,G.Adj a b↔a≠x∨b≠y
theorem Cross.flip {X : Type} {G : SimpleGraph X} {S T : Finset X}
    (h : Cross G S T) : Cross G T S :=
  fun b hb a ha=>(h a ha b hb).symm
theorem Missing.flip {X : Type} {G : SimpleGraph X} {S T : Finset X} {x y : X}
    (h : Missing G S T x y) : Missing G T S y x :=
  ⟨h.2.1,h.1,fun b hb a ha=>(G.adj_comm b a).trans ((h.2.2 a ha b hb).trans or_comm)⟩
def Route {X : Type} [DecidableEq X] (G : SimpleGraph X) (F : Finset X)
    (a b : X) (n : ℕ) : Prop :=
  ∃ p : G.Walk a b,p.IsPath∧p.length=n∧∀ v∈p.support,v∈F
section Routes
variable {X : Type} [DecidableEq X] {G : SimpleGraph X} {F S T : Finset X}
theorem Route.mono {K : Finset X} {a b : X} {n : ℕ}
    (h : Route G F a b n) (hK : F⊆K) : Route G K a b n:=by
  obtain ⟨p,hp,hl,hs⟩:=h
  exact ⟨p,hp,hl,fun v hv=>hK (hs v hv)⟩
theorem Route.rev {a b : X} {n : ℕ} (h : Route G F a b n) : Route G F b a n:=by
  obtain ⟨p,hp,hl,hs⟩:=h
  exact ⟨p.reverse,hp.reverse,by simpa using hl,fun v hv=>hs v (by simpa using hv)⟩
theorem Route.edge {a b : X} (ha : a∈F) (hb : b∈F) (e : G.Adj a b) :
    Route G F a b 1 :=
  ⟨e.toWalk,(Adj.isPath_toWalk e),rfl,by simp [Adj.toWalk,ha,hb]⟩
theorem Route.prepend {a b c : X} {n : ℕ} (e : G.Adj a b) (ha : a∉F)
    (h : Route G F b c n) : Route G (insert a F) a c (n+1):=by
  obtain ⟨p,hp,rfl,hs⟩:=h
  refine ⟨Walk.cons e p,(qf0 e hp (fun hv=>ha (hs _ hv))).1,rfl,?_⟩
  intro v hv
  simp only [Walk.support_cons,List.mem_cons] at hv
  exact Finset.mem_insert.mpr (hv.imp_right (hs v))
theorem qal3 {a t u b : X} {n : ℕ} (hd : Disjoint S T)
    (ha : a∈S) (ht : t∈T) (e : G.Adj a t) (f : G.Adj t u)
    (h : Route G (S.erase a∪T.erase t) u b n) : Route G (S∪T) a b (n+2):=by
  have htS : t∉S:=fun hm=>Finset.disjoint_left.mp hd hm ht
  have haT : a∉T:=fun hm=>Finset.disjoint_left.mp hd ha hm
  have hta : a≠t:=fun e=>haT (e ▸ ht)
  have h':=(h.prepend f (by simp [htS])).prepend e (by simp [hta,haT])
  exact h'.mono (by simp [ha,ht,Finset.insert_subset_iff,Finset.union_subset_iff,
    (Finset.erase_subset a S).trans Finset.subset_union_left,
    (Finset.erase_subset t T).trans Finset.subset_union_right])
theorem ql0 (i : ℕ) {a b : X} (hd : Disjoint S T) (hc : Cross G S T)
    (ha : a∈S) (hb : b∈T) (hs : i+1≤ S.card) (ht : i+1≤ T.card) :
    Route G (S∪T) a b (2*i+1):=by
  induction i generalizing S T a b with
  | zero=>exact Route.edge (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) (hc a ha b hb)
  | succ i ih =>
    obtain ⟨u,hu,hua⟩:=Finset.exists_mem_ne (by omega : 1 < S.card) a
    obtain ⟨t,ht',htb⟩:=Finset.exists_mem_ne (by omega : 1 < T.card) b
    have h:=ih (hd.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      (fun v hv w hw=>hc v (Finset.mem_of_mem_erase hv) w (Finset.mem_of_mem_erase hw))
      (Finset.mem_erase.mpr ⟨hua,hu⟩) (Finset.mem_erase.mpr ⟨Ne.symm htb,hb⟩)
      (by rw [Finset.card_erase_of_mem ha];omega) (by rw [Finset.card_erase_of_mem ht'];omega)
    convert qal3 hd ha ht' (hc a ha t ht') (hc u hu t ht').symm h using 1
theorem qq7 (i : ℕ) {a b : X} (hd : Disjoint S T) (hc : Cross G S T)
    (ha : a∈S) (hb : b∈S) (hab : a≠b) (hs : i+2≤ S.card) (ht : i+1≤ T.card) :
    Route G (S∪T) a b (2*i+2):=by
  obtain ⟨t,ht'⟩:=Finset.card_pos.mp (by omega : 0 < T.card)
  have h:=ql0 i (hd.mono_left (Finset.erase_subset a S))
    (fun v hv w hw=>hc v (Finset.mem_of_mem_erase hv) w hw)
    (Finset.mem_erase.mpr ⟨hab.symm,hb⟩) ht' (by rw [Finset.card_erase_of_mem ha];omega) ht
  have h':=h.rev.prepend (hc a ha t ht') (by simp [fun hv=>Finset.disjoint_left.mp hd ha hv])
  exact h'.mono (by simp [ha,Finset.insert_subset_iff,Finset.union_subset_iff,
    (Finset.erase_subset a S).trans Finset.subset_union_left])
theorem qz2 (i : ℕ) {a b y : X} (hd : Disjoint S T)
    (hm : Missing G S T a y) (hb : b∈T)
    (hs : i+2≤ S.card) (ht : i+2≤ T.card) (ht3 : 3≤ T.card) :
    Route G (S∪T) a b (2*(i+1)+1):=by
  obtain ⟨ha,hy,hc⟩:=hm
  obtain ⟨t,hte,hty⟩:=Finset.exists_mem_ne
    (by rw [Finset.card_erase_of_mem hb];omega : 1 < (T.erase b).card) y
  obtain ⟨htb,ht'⟩:=Finset.mem_erase.mp hte
  obtain ⟨u,hu,hua⟩:=Finset.exists_mem_ne (by omega : 1 < S.card) a
  have h:=ql0 i (hd.mono (Finset.erase_subset a S) (Finset.erase_subset t T))
    (fun v hv w hw=>(hc v (Finset.mem_of_mem_erase hv) w (Finset.mem_of_mem_erase hw)).mpr
      (Or.inl (Finset.ne_of_mem_erase hv))) (Finset.mem_erase.mpr ⟨hua,hu⟩)
    (Finset.mem_erase.mpr ⟨htb.symm,hb⟩)
    (by rw [Finset.card_erase_of_mem ha];omega) (by rw [Finset.card_erase_of_mem ht'];omega)
  convert qal3 hd ha ht' ((hc a ha t ht').mpr (Or.inr hty))
    ((hc u hu t ht').mpr (Or.inl hua)).symm h using 1
theorem qaf3 (i : ℕ) {a b x y : X} (hd : Disjoint S T)
    (hm : Missing G S T x y) (ha : a∈S) (hb : b∈T) (e : G.Adj a b)
    (hs : i+1≤ S.card) (ht : i+1≤ T.card) (hs3 : 3≤ S.card) (ht3 : 3≤ T.card) :
    Route G (S∪T) a b (2*i+1):=by
  cases i with
  | zero=>exact Route.edge (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) e
  | succ i =>
    by_cases hax : a=x
    · subst x
      exact qz2 i hd hm hb hs ht ht3
    by_cases hby : b=y
    · subst y
      have h:=qz2 i hd.symm hm.flip ha ht hs hs3
      simpa only [Finset.union_comm T S] using h.rev
    obtain ⟨hx,hy,hc⟩:=hm
    cases i with
    | zero =>
      have h:=ql0 1 (hd.mono_left (Finset.erase_subset x S))
        (fun v hv w hw=>(hc v (Finset.mem_of_mem_erase hv) w hw).mpr
          (Or.inl (Finset.ne_of_mem_erase hv))) (Finset.mem_erase.mpr ⟨hax,ha⟩) hb
        (by rw [Finset.card_erase_of_mem hx];omega) ht
      exact h.mono (Finset.union_subset_union (Finset.erase_subset _ _) Finset.Subset.rfl)
    | succ j =>
      let L:=S.erase a
      let R:=(T.erase b).erase y
      have hLS : L⊆S:=Finset.erase_subset _ _
      have hRT : R⊆T:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨u,hu,hux⟩:=Finset.exists_mem_ne
        (by dsimp [L];rw [Finset.card_erase_of_mem ha];omega : 1 < L.card) x
      have hxL : x∈L:=Finset.mem_erase.mpr ⟨Ne.symm hax,hx⟩
      have h:=qq7 j (hd.mono hLS hRT)
        (fun v hv w hw=>(hc v (hLS hv) w (hRT hw)).mpr (Or.inr (Finset.ne_of_mem_erase hw)))
        hu hxL hux (by dsimp [L];rw [Finset.card_erase_of_mem ha];omega)
        (by dsimp [R];rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hby,hy⟩),
          Finset.card_erase_of_mem hb];omega)
      have hyL : y∉L:=fun hv=>Finset.disjoint_left.mp hd (hLS hv) hy
      have haT : a∉T:=fun hv=>Finset.disjoint_left.mp hd ha hv
      have hbS : b∉S:=fun hv=>Finset.disjoint_left.mp hd hv hb
      have hay : a≠y:=fun he=>haT (he ▸ hy)
      have h':=(h.prepend ((hc u (hLS hu) y hy).mpr (Or.inl hux)).symm
        (by simp [hyL,R])).prepend ((hc a ha y hy).mpr (Or.inl hax))
        (by have hn : a∉R:=fun hv=>haT (hRT hv);simp [hay,L,hn])
      have h'':=h'.rev.prepend ((hc x hx b hb).mpr (Or.inr hby)).symm
        (by have hn : b∉L:=fun hv=>hbS (hLS hv)
            simp [hby,Ne.symm (show a≠b from fun he=>haT (he ▸ hb)),hn,R])
      convert h''.rev.mono (K:=S∪T) ?_ using 1
      simp [Finset.insert_subset_iff,Finset.union_subset_iff,ha,hb,hy,
        hLS.trans Finset.subset_union_left,hRT.trans Finset.subset_union_right]
end Routes
section Cores
variable {X : Type} [DecidableEq X] {G : SimpleGraph X} {S T : Finset X}
def HasK (G : SimpleGraph X) (s t : ℕ) : Prop :=
  ∃ S T : Finset X,S.card=s∧T.card=t∧Disjoint S T∧Cross G S T
def qae2 (G : SimpleGraph X) (r : ℕ) : Prop :=
  ∃ S T : Finset X,S.card=r∧T.card=r∧Disjoint S T ∧
    ∃ x y,Missing G S T x y
theorem qag3 (h3 : 3∉G.cycleLengths) {a b c : X}
    (e : G.Adj a b) (f : G.Adj b c) (g : G.Adj c a) : False:=by
  have h:=(Route.edge (F:={c,b}) (by simp) (by simp) f.symm).prepend g.symm
    (by simp [e.ne,g.ne.symm])
  obtain ⟨p,hp,hl,-⟩:=h
  exact h3 (by simpa [hl] using (qn1 hp (Adj.isPath_toWalk e)
    (fun v _ hv=>by simpa [Adj.toWalk] using hv) (by simp [hl,Adj.toWalk])).2)
theorem qae5 (h4 : 4∈G.cycleLengths) : HasK G 2 2:=by
  obtain ⟨a,p,hp,hl⟩:=h4
  cases p with
  | nil=>simp at hl
  | @cons _ b _ e p =>
    have hp':=(Walk.cons_isCycle_iff p e).mp hp |>.1
    cases p with
    | nil=>simp at hl
    | @cons _ c _ f p =>
      cases p with
      | nil=>simp at hl
      | @cons _ d _ g p =>
        cases p with
        | nil=>simp at hl
        | @cons _ z _ k p =>
          have hnil : p.Nil:=Walk.length_eq_zero_iff.mp (by simp only [Walk.length_cons] at hl;omega)
          cases hnil
          have hn:=hp'.support_nodup
          simp only [Walk.support_cons,Walk.support_nil,List.nodup_cons,List.mem_cons,
            List.not_mem_nil,or_false,not_false_eq_true,
            List.nodup_nil,and_true] at hn
          obtain ⟨hb,hc,hd⟩:=hn
          have hac : a≠c:=fun h=>hc (Or.inr h.symm)
          have hbd : b≠d:=fun h=>hb (Or.inr (Or.inl h))
          refine ⟨{a,c},{b,d},by simp [hac],by simp [hbd],?_,?_⟩
          · simp [Finset.disjoint_left,e.ne,k.ne.symm,f.ne.symm,g.ne]
          · intro u hu v hv
            simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
            rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
            exacts [e,k.symm,f.symm,g]
theorem qw5 (hG : Nf0 G) {a b : X} (e : G.Adj a b)
    (h : Route G (S∪T) a b 9) : False:=by
  obtain ⟨p,hp,hl,-⟩:=h
  apply qc4 hG hp (Adj.isPath_toWalk e)
    (fun v _ hv=>by simpa [Adj.toWalk] using hv) (by simp [hl,Adj.toWalk])
  simp [hl,Adj.toWalk]
theorem qah7 (hG : Nf0 G) {s : ℕ} (h : HasK G s s) : s≤ 4:=by
  by_contra! hlt
  obtain ⟨S,T,hs,ht,hd,hc⟩:=h
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb⟩:=Finset.card_pos.mp (by omega : 0 < T.card)
  exact qw5 hG (hc a ha b hb) (ql0 4 hd hc ha hb (by omega) (by omega))
theorem qai6 (hG : Nf0 G) {r : ℕ} (h : qae2 G r) : r≤ 4:=by
  by_contra! hlt
  obtain ⟨S,T,hs,ht,hd,x,y,hm⟩:=h
  obtain ⟨b,hb,hby⟩:=Finset.exists_mem_ne (by omega : 1 < T.card) y
  have e:=(hm.2.2 x hm.1 b hb).mpr (Or.inr hby)
  exact qw5 hG e
    (qaf3 4 hd hm hm.1 hb e (by omega) (by omega) (by omega) (by omega))
variable [DecidableRel G.Adj]
structure SquareCore (G : SimpleGraph X) [DecidableRel G.Adj]
    (r : ℕ) (S T : Finset X) : Prop where
  lower : 2≤ r
  upper : r≤ 4
  left_card : r≤ S.card
  right_card : r≤ T.card
  disj : Disjoint S T
  shape : (Cross G S T∧(S.card=r∨T.card=r)) ∨
    ∃ x y,Missing G S T x y∧S.card=r∧T.card=r∧3≤ r
  exterior : ∀ v∉S∪T,((S∪T).filter (G.Adj v)).card≤ r - 1
theorem SquareCore.flip {r : ℕ} (h : SquareCore G r S T) : SquareCore G r T S where
  lower:=h.lower
  upper:=h.upper
  left_card:=h.right_card
  right_card:=h.left_card
  disj:=h.disj.symm
  shape:=h.shape.elim (fun ⟨hc,hs⟩=>Or.inl ⟨hc.flip,hs.symm⟩)
    (fun ⟨x,y,hm,hs,ht,hr⟩=>Or.inr ⟨y,x,hm.flip,ht,hs,hr⟩)
  exterior:=by simpa only [Finset.union_comm T S] using h.exterior
omit [DecidableEq X] in
theorem qam5 (v : X) (h : S.card≤ (S.filter (G.Adj v)).card) :
    ∀ a∈S,G.Adj v a:=by
  have he:=Finset.eq_of_subset_of_card_le (Finset.filter_subset (G.Adj v) S) h
  intro a ha
  exact (Finset.mem_filter.mp (he.symm ▸ ha)).2
theorem qab8 (h3 : 3∉G.cycleLengths) {r : ℕ} {x y v : X}
    (hs : S.card=r) (ht : T.card=r) (hr : 3≤ r) (hd : Disjoint S T)
    (hm : Missing G S T x y) (hv : v∉S∪T) (hmax : ¬ HasK G r r) :
    ((S∪T).filter (G.Adj v)).card≤ r - 1:=by
  classical
  obtain ⟨hx,hy,hc⟩:=hm
  have hvS : v∉S:=fun h=>hv (Finset.mem_union_left _ h)
  have hvT : v∉T:=fun h=>hv (Finset.mem_union_right _ h)
  have hleft : (S.filter (G.Adj v)).card < r:=by
    by_contra! hl
    have hAll:=qam5 v (hs ▸ hl)
    apply hmax
    refine ⟨S,insert v (T.erase y),hs,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun h=>hvT (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hy,ht]
      omega
    · exact Finset.disjoint_insert_right.mpr ⟨hvS,hd.mono_right (Finset.erase_subset _ _)⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (hAll a ha).symm
      · exact (hc a ha b (Finset.mem_of_mem_erase hb)).mpr (Or.inr (Finset.ne_of_mem_erase hb))
  have hright : (T.filter (G.Adj v)).card < r:=by
    by_contra! hl
    have hAll:=qam5 v (ht ▸ hl)
    apply hmax
    refine ⟨insert v (S.erase x),T,?_,ht,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun h=>hvS (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx,hs]
      omega
    · exact Finset.disjoint_insert_left.mpr ⟨hvT,hd.mono_left (Finset.erase_subset _ _)⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hAll b hb
      · exact (hc a (Finset.mem_of_mem_erase ha) b hb).mpr (Or.inl (Finset.ne_of_mem_erase ha))
  by_cases hL : (S.filter (G.Adj v)).Nonempty
  · by_cases hR : (T.filter (G.Adj v)).Nonempty
    · obtain ⟨a,ha⟩:=hL
      obtain ⟨b,hb⟩:=hR
      obtain ⟨ha,hva⟩:=Finset.mem_filter.mp ha
      obtain ⟨hb,hvb⟩:=Finset.mem_filter.mp hb
      have hsub : (S∪T).filter (G.Adj v)⊆{x,y}:=by
        intro w hw
        obtain ⟨hw,hvw⟩:=Finset.mem_filter.mp hw
        rcases Finset.mem_union.mp hw with hws|hwt
        · by_cases h : w=x
          · simp [h]
          · exact (qag3 h3 hvw ((hc w hws b hb).mpr (Or.inl h)) hvb.symm).elim
        · by_cases h : w=y
          · simp [h]
          · exact (qag3 h3 hva ((hc a ha w hwt).mpr (Or.inr h)) hvw.symm).elim
      have:=(Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    · rw [Finset.filter_union,Finset.not_nonempty_iff_eq_empty.mp hR,Finset.union_empty]
      omega
  · rw [Finset.filter_union,Finset.not_nonempty_iff_eq_empty.mp hL,Finset.empty_union]
    omega
theorem qaa8 (h3 : 3∉G.cycleLengths) {s t : ℕ} {v : X}
    (hs : S.card=s) (ht : T.card=t) (hst : s≤ t)
    (hd : Disjoint S T) (hc : Cross G S T) (hv : v∉S∪T)
    (hmax : ∀ n,HasK G s n→ n≤ t) (hnext : ¬ HasK G (s+1) (s+1))
    (hmiss : ¬ qae2 G (s+1)) : ((S∪T).filter (G.Adj v)).card≤ s - 1:=by
  classical
  have hvS : v∉S:=fun h=>hv (Finset.mem_union_left _ h)
  have hvT : v∉T:=fun h=>hv (Finset.mem_union_right _ h)
  have hleft : (S.filter (G.Adj v)).card < s:=by
    by_contra! hl
    have he:=qam5 v (hs ▸ hl)
    have hK : HasK G s (t+1):=⟨S,insert v T,hs,by
      rw [Finset.card_insert_of_notMem hvT,ht],Finset.disjoint_insert_right.mpr ⟨hvS,hd⟩,
      fun a ha b hb=>(Finset.mem_insert.mp hb).elim (fun h=>h ▸ (he a ha).symm)
        (hc a ha b)⟩
    have:=hmax _ hK
    omega
  have hright : (T.filter (G.Adj v)).card < s:=by
    by_contra! hl
    by_cases heq : t=s
    · have he:=qam5 v (by omega : T.card≤ (T.filter (G.Adj v)).card)
      have hK : HasK G s (t+1):=⟨T,insert v S,ht.trans heq,by
        rw [Finset.card_insert_of_notMem hvS,hs,heq],Finset.disjoint_insert_right.mpr
        ⟨hvT,hd.symm⟩,fun a ha b hb=>(Finset.mem_insert.mp hb).elim
          (fun h=>h ▸ (he a ha).symm) (hc.flip a ha b)⟩
      have:=hmax _ hK
      omega
    · obtain ⟨R,hR,hRc⟩:=Finset.exists_subset_card_eq hl
      have hRT:=hR.trans (Finset.filter_subset (G.Adj v) T)
      obtain ⟨y,hy,hyR⟩:=Finset.exists_mem_notMem_of_card_lt_card
        (by omega : R.card < T.card)
      have hsub : insert y R⊆T:=Finset.insert_subset hy hRT
      have hd':=Finset.disjoint_insert_left.mpr ⟨fun h=>hvT (hsub h),hd.mono_right hsub⟩
      have hSc : (insert v S).card=s+1:=by rw [Finset.card_insert_of_notMem hvS,hs]
      have hTc : (insert y R).card=s+1:=by rw [Finset.card_insert_of_notMem hyR,hRc]
      have hAdj : ∀ a∈insert v S,∀ b∈insert y R,a≠v∨b≠y→ G.Adj a b:=by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl|ha
        · have hbR:=(Finset.mem_insert.mp hb).resolve_left (hab.resolve_left (by simp))
          exact (Finset.mem_filter.mp (hR hbR)).2
        · exact hc a ha b (hsub hb)
      by_cases hvy : G.Adj v y
      · apply hnext
        refine ⟨_,_,hSc,hTc,hd',fun a ha b hb=>?_⟩
        by_cases hab : a≠v∨b≠y
        · exact hAdj a ha b hb hab
        · push Not at hab
          simpa [hab.1,hab.2] using hvy
      · apply hmiss
        refine ⟨_,_,hSc,hTc,hd',v,y,by simp,by simp,fun a ha b hb=>⟨?_,hAdj a ha b hb⟩⟩
        intro e
        by_contra hab
        push Not at hab
        exact hvy (by simpa [hab.1,hab.2] using e)
  by_cases hL : (S.filter (G.Adj v)).Nonempty
  · obtain ⟨a,ha⟩:=hL
    obtain ⟨ha,hva⟩:=Finset.mem_filter.mp ha
    have hR : T.filter (G.Adj v)=∅:=Finset.eq_empty_of_forall_notMem fun b hb=>by
      obtain ⟨hb,hvb⟩:=Finset.mem_filter.mp hb
      exact qag3 h3 hva (hc a ha b hb) hvb.symm
    rw [Finset.filter_union,hR,Finset.union_empty]
    omega
  · rw [Finset.filter_union,Finset.not_nonempty_iff_eq_empty.mp hL,Finset.empty_union]
    omega
theorem qam8 [Fintype X] (hG : Nf0 G) (h3 : 3∉G.cycleLengths)
    (h4 : 4∈G.cycleLengths) : ∃ r S T,SquareCore G r S T:=by
  classical
  let s:=Nat.findGreatest (fun n=>HasK G n n) 4
  have h22:=qae5 h4
  have hs2 : 2≤ s:=Nat.le_findGreatest (by decide) h22
  have hs4 : s≤ 4:=Nat.findGreatest_le _
  have hss : HasK G s s:=Nat.findGreatest_spec (P:=fun n=>HasK G n n) (by decide : 2≤ 4) h22
  have hnext : ¬ HasK G (s+1) (s+1):=fun hk=>by
    have : s+1≤ s:=Nat.le_findGreatest (qah7 hG hk) hk
    omega
  by_cases hm : qae2 G (s+1)
  · have h4':=qai6 hG hm
    obtain ⟨S,T,hs,ht,hd,x,y,hxy⟩:=hm
    exact ⟨s+1,S,T,by
      refine ⟨by omega,h4',by omega,by omega,hd,Or.inr ⟨x,y,hxy,hs,ht,by omega⟩,?_⟩
      exact fun v hv=>qab8 h3 hs ht (by omega) hd hxy hv hnext⟩
  · let t:=Nat.findGreatest (HasK G s) (Fintype.card X)
    have hb : ∀ n,HasK G s n→ n≤ Fintype.card X:=by
      rintro n ⟨_,T,-,rfl,-,-⟩
      exact Finset.card_le_univ T
    have hst : s≤ t:=Nat.le_findGreatest (hb s hss) hss
    have hmax : ∀ n,HasK G s n→ n≤ t:=fun n hk=>Nat.le_findGreatest (hb n hk) hk
    have hstK : HasK G s t:=Nat.findGreatest_spec (hb s hss) hss
    obtain ⟨S,T,hs,ht,hd,hc⟩:=hstK
    exact ⟨s,S,T,by
      refine ⟨hs2,hs4,by omega,by omega,hd,Or.inl ⟨hc,Or.inl hs⟩,?_⟩
      exact fun v hv=>qaa8 h3 hs ht hst hd hc hv hmax hnext hm⟩
end Cores
section Components
variable {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X} [DecidableRel G.Adj]
variable {S T F Q : Finset X}
omit [Fintype X] [DecidableRel G.Adj] in
theorem ql1 (h3 : 3∉G.cycleLengths) (hc : Cross G S T)
    (ht : T.Nonempty) {a b : X} (ha : a∈S) (hb : b∈S) : ¬ G.Adj a b:=by
  obtain ⟨t,ht⟩:=ht
  exact fun e=>qag3 h3 e (hc b hb t ht) (hc a ha t ht).symm
theorem qz7 (hspan : ∀ v,v∈S∪T) {b : X}
    (hS : ∀ a∈S,G.Adj b a) (hT : ∀ a∈T,¬ G.Adj b a) : G.degree b=S.card:=by
  rw [qb5]
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h=>(Finset.mem_union.mp (hspan a)).resolve_right (fun ha=>hT a ha h),hS a⟩
theorem ql9 (h3 : 3∉G.cycleLengths)
    {D : Finset X} (hD : ∀ v,v∈D↔G.degree v=4) (hDc : D.card≤ 4)
    (hdeg : ∀ v,4≤ G.degree v) (hc : Cross G S T) (hd : Disjoint S T)
    (hs : 2≤ S.card) (ht : S.card≤ T.card) (hs4 : S.card≤ 4) :
    ∃ v,v∉S∪T:=by
  by_contra! hspan
  have hnS:=Finset.card_pos.mp (by omega : 0 < S.card)
  have hnT:=Finset.card_pos.mp (by omega : 0 < T.card)
  have heT : ∀ b∈T,G.degree b=S.card:=fun b hb=>qz7 hspan
    (fun a ha=>(hc a ha b hb).symm) (fun a ha=>ql1 h3 hc.flip hnS hb ha)
  obtain ⟨b,hb⟩:=hnT
  have hs4' : S.card=4:=by have:=hdeg b;have:=heT b hb;omega
  have htD : T⊆D:=fun v hv=>(hD v).mpr ((heT v hv).trans hs4')
  have:=Finset.card_le_card htD
  have ht4 : T.card=4:=by omega
  have hsD : S⊆D:=fun v hv=>(hD v).mpr
    ((qz7 (S:=T) (T:=S) (by simpa only [Finset.union_comm T S] using hspan)
      (hc v hv) (fun a ha=>ql1 h3 hc ⟨b,hb⟩ hv ha)).trans ht4)
  have hcd:=Finset.card_le_card (Finset.union_subset hsD htD)
  rw [Finset.card_union_of_disjoint hd] at hcd
  omega
theorem qad1 (h3 : 3∉G.cycleLengths) {r : ℕ} (h : SquareCore G r S T)
    {D : Finset X} (hD : ∀ v,v∈D↔G.degree v=4) (hDc : D.card≤ 4)
    (hdeg : ∀ v,4≤ G.degree v) : ∃ v,v∉S∪T:=by
  classical
  rcases h.shape with ⟨hc,hs|ht⟩|⟨x,y,hm,hs,ht,hr⟩
  · exact ql9 h3 hD hDc hdeg hc h.disj (hs ▸ h.lower)
      (hs ▸ h.right_card) (hs ▸ h.upper)
  · simpa only [Finset.union_comm T S] using
      ql9 h3 hD hDc hdeg hc.flip h.disj.symm (ht ▸ h.lower)
        (ht ▸ h.left_card) (ht ▸ h.upper)
  · by_contra! hspan
    obtain ⟨hx,hy,hc⟩:=hm
    have hpart : Cross G S (T.erase y):=fun a ha b hb =>
      (hc a ha b (Finset.mem_of_mem_erase hb)).mpr (Or.inr (Finset.ne_of_mem_erase hb))
    have hne:=Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hy,ht];omega : 0 < (T.erase y).card)
    have he : G.degree x=(T.erase y).card:=by
      rw [qb5]
      congr 1
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
      refine ⟨fun e=>?_,fun ⟨hne',ha⟩=>(hc x hx a ha).mpr (Or.inr hne')⟩
      obtain ha|ha:=Finset.mem_union.mp (hspan a)
      · exact (ql1 h3 hpart hne hx ha e).elim
      · exact ⟨((hc x hx a ha).mp e).resolve_left (by simp),ha⟩
    rw [Finset.card_erase_of_mem hy,ht] at he
    have:=h.upper
    have:=hdeg x
    omega
structure Exterior (G : SimpleGraph X) (F Q : Finset X) : Prop where
  disj : Disjoint Q F
  linked : Lk0 G Q
  closed : ∀ v∈Q,∀ w,G.Adj v w→ w∈Q∨w∈F
  card : 2≤ Q.card
theorem qs6 {v : X} (hv : v∈Q) (hd : Disjoint Q F)
    (hc : ∀ v∈Q,∀ w,G.Adj v w→ w∈Q∨w∈F) :
    G.degree v=(Q.filter (G.Adj v)).card+(F.filter (G.Adj v)).card:=by
  rw [qb5,← Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset (G.Adj v) Q) (Finset.filter_subset (G.Adj v) F))]
  congr 1
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  exact ⟨fun e=>(hc v hv w e).imp (fun h=>⟨h,e⟩) (fun h=>⟨h,e⟩),
    fun h=>h.elim And.right And.right⟩
theorem qai5 {r : ℕ} (h : SquareCore G r S T) (hdeg : ∀ v,4≤ G.degree v)
    (he : ∃ v,v∉S∪T) : ∃ Q,Exterior G (S∪T) Q:=by
  classical
  obtain ⟨u,hu⟩:=he
  obtain ⟨Q,hQ,hreach,hl,hc⟩ :=
    qi7 (B:=G) ((S∪T)ᶜ) (u:=u) (Finset.mem_compl.mpr hu)
  have huQ:=(hreach u).mpr (Rc0.refl (Finset.mem_compl.mpr hu))
  have hd : Disjoint Q (S∪T):=Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.mem_compl.mp (hQ ha) hb
  have hcl : ∀ v∈Q,∀ w,G.Adj v w→ w∈Q∨w∈S∪T:=by
    intro v hv w e
    by_cases hw : w∈S∪T
    · exact Or.inr hw
    · exact Or.inl (hc v hv w (Finset.mem_compl.mpr hw) e)
  refine ⟨Q,hd,hl,hcl,?_⟩
  have:=qs6 huQ hd hcl
  have:=qc3 (B:=G) huQ
  have:=hdeg u
  have:=h.exterior u hu
  have:=h.upper
  omega
def qm1 (G : SimpleGraph X) [DecidableRel G.Adj] (F Q : Finset X) : Finset X :=
  F.filter fun a=>∃ v∈Q,G.Adj v a
theorem qt3 (hG : Kc0 G 4) (h : Exterior G F Q) (hF : 4≤ F.card) :
    4≤ (qm1 G F Q).card:=by
  by_contra! hsmall
  let R:=qm1 G F Q
  change R.card < 4 at hsmall
  have hRF : R⊆F:=Finset.filter_subset _ _
  obtain ⟨a,ha,haR⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (show R.card < F.card by omega)
  obtain ⟨v,hv⟩:=Finset.card_pos.mp (by have:=h.card;omega : 0 < Q.card)
  obtain ⟨w,hw,z,hz,hzQ,e⟩:=qf9 ((kConn_iff_linked.mp hG).2 R hsmall)
    (fun _ hb=>Finset.mem_compl.mpr fun hr=>Finset.disjoint_left.mp h.disj hb (hRF hr))
    hv (Finset.mem_compl.mpr haR) (fun haQ=>Finset.disjoint_left.mp h.disj haQ ha)
  have hzF:=(h.closed w hw z e).resolve_left hzQ
  exact Finset.mem_compl.mp hz (Finset.mem_filter.mpr ⟨hzF,w,hw,e⟩)
end Components
section BoundaryLift
variable {X W V : Type} {I : SimpleGraph W} {B : SimpleGraph V}
theorem qaa0 (f : I →g B) (hf : Function.Injective f)
    {K : Set V} (hfK : ∀ w,f w∉K) {A₁ A₂ : Finset W}
    {j : X→ V} {P : X→ X→ Prop}
    (chooseEnds : ∀ u∈A₁,∀ v∈A₂,∃ a b,P a b ∧
      j a∈K∧j b∈K∧j a≠j b∧B.Adj (j a) (f u)∧B.Adj (f v) (j b))
    {p : (bg0 I A₁ A₂).Walk (Sum.inl 0) (Sum.inl 1)} (hp : p.IsPath) :
    ∃ a b,P a b∧∃ q : B.Walk (j a) (j b),q.IsPath∧q.length=p.length ∧
      ∀ z∈q.support,z∈K→ z=j a∨z=j b:=by
  obtain ⟨u,hu,v,hv,m,hm,hl,-⟩:=qe2 hp
  obtain ⟨a,b,habP,haK,hbK,hab,ea,eb⟩:=chooseEnds u hu v hv
  let n:=m.map f
  have hn:=qb8 f hf hm
  have houtside : ∀ z∈n.support,z∉K:=by
    intro z hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨w,-,rfl⟩:=hz
    exact hfK w
  have hbn : j b∉n.support:=fun hz=>houtside (j b) hz hbK
  have han : j a∉(n.concat eb).support:=by
    simp only [Walk.support_concat,List.mem_append,List.mem_singleton,not_or]
    exact ⟨fun hz=>houtside (j a) hz haK,hab⟩
  refine ⟨a,b,habP,Walk.cons ea (n.concat eb),
    (qf0 ea (hn.concat hbn eb) han).1,?_,?_⟩
  · simp [n,hl]
  · intro z hz hzK
    simp only [Walk.support_cons,List.mem_cons,Walk.support_concat,List.mem_append,
      List.not_mem_nil,or_false] at hz
    exact hz.elim Or.inl fun hz=>hz.elim (fun hn=>(houtside z hn hzK).elim) Or.inr
def qf6 (o : Option (Fin 2 ⊕ W)) : Fin 2 ⊕ Option W :=
  match o with
  | none=>Sum.inr none
  | some (Sum.inl i)=>Sum.inl i
  | some (Sum.inr w)=>Sum.inr (some w)
theorem qp3 : Function.Injective (qf6 (W:=W)):=by
  rintro (_|a|a) (_|b|b) <;> simp [qf6]
def qd4 : W ↪ Fin 2 ⊕ W:=⟨Sum.inr,Sum.inr_injective⟩
def qk0 : W ↪ Option W:=⟨some,Option.some_injective W⟩
def qab7 (I : SimpleGraph W) (A₁ A₂ Z : Finset W) :
    av0 (bg0 I A₁ A₂) (Z.map qd4) →g
      bg0 (av0 I Z) (A₁.map qk0) (A₂.map qk0) :=
  ⟨qf6,by
    rintro (_|i|u) (_|j|v) h
    · exact h
    · simp [qd4] at h
    · simpa [qf6,qd4] using h
    · simp [qd4] at h
    · exact h
    · rcases qa8 i with rfl|rfl <;> simpa [qf6,qk0] using h
    · simpa [qf6,qd4] using h
    · rcases qa8 j with rfl|rfl <;> simpa [qf6,qk0] using h
    · exact h⟩
end BoundaryLift
section Boundary
variable {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X} [DecidableRel G.Adj]
variable {F Q O : Finset X}
omit [DecidableRel G.Adj] in
theorem qae6 (hG : Kc0 G 4) (h : Exterior G F Q) (hOF : O⊆F)
    (hO : O.card≤ 1) (hF : 4≤ F.card) {A₁ A₂ : Finset (Q : Set X)}
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hrep : ∀ v : (Q : Set X),∀ a∈F,a∉O→ G.Adj v.val a→ v∈A₁∨v∈A₂) :
    Rt0 (bg0 (G.induce (Q : Set X)) A₁ A₂) (Sum.inl 0) (Sum.inl 1):=by
  classical
  refine qab3 (qd1 ⟨(hA₁.choose).val,(hA₁.choose).property⟩
    h.linked) hA₁ hA₂ ?_
  intro w C hC hne hcl
  let C':=C.image Subtype.val
  have hC' : C'⊆(insert w.val O)ᶜ:=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    refine Finset.mem_compl.mpr (fun hs=>?_)
    rcases Finset.mem_insert.mp hs with he|hO'
    · exact Finset.ne_of_mem_erase (hC ha) (Subtype.ext he)
    · exact Finset.disjoint_left.mp h.disj a.property (hOF hO')
  obtain ⟨a,ha,haO⟩:=Finset.exists_mem_notMem_of_card_lt_card (by omega : O.card < F.card)
  have ha' : a∈(insert w.val O)ᶜ:=Finset.mem_compl.mpr (by
    simp [haO,show a≠w.val from fun he =>
      Finset.disjoint_left.mp h.disj w.property (he ▸ ha)])
  have haC : a∉C':=by
    intro ha'
    obtain ⟨u,-,rfl⟩:=Finset.mem_image.mp ha'
    exact Finset.disjoint_left.mp h.disj u.property ha
  have hsmall : (insert w.val O).card < 4:=by
    have:=Finset.card_insert_le w.val O
    omega
  obtain ⟨b,hb⟩:=hne
  have hb' : b.val∈C':=Finset.mem_image_of_mem _ hb
  obtain ⟨u,hu,v,hv,hvC,e⟩ :=
    qf9 ((kConn_iff_linked.mp hG).2 _ hsmall) hC' hb' ha' haC
  obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hu
  rcases h.closed c.val c.property v e with hvQ|hvF
  · let d : (Q : Set X):=⟨v,hvQ⟩
    have hdw : d≠w:=fun he=>Finset.mem_compl.mp hv (Finset.mem_insert.mpr
      (Or.inl (congrArg Subtype.val he)))
    exact (hvC (Finset.mem_image_of_mem _ (hcl c hc d (by simp [hdw]) e))).elim
  · exact ⟨c,hc,hrep c v hvF (fun ho=>Finset.mem_compl.mp hv (Finset.mem_insert_of_mem ho)) e⟩
omit [Fintype X] in
theorem qae7 {A₁ A₂ : Finset (Q : Set X)}
    [DecidableRel (bg0 (G.induce (Q : Set X)) A₁ A₂).Adj] (v : (Q : Set X)) :
    (bg0 (G.induce (Q : Set X)) A₁ A₂).degree (Sum.inr v) =
      (Q.filter (G.Adj v.val)).card+((if v∈A₁ then 1 else 0)+(if v∈A₂ then 1 else 0)):=by
  let I:=G.induce (Q : Set X)
  let R:=Finset.univ.filter fun i : Fin 2=>v∈qm8 A₁ A₂ i
  have he : (bg0 I A₁ A₂).neighborFinset (Sum.inr v) =
      R.disjSum (I.neighborFinset v):=by
    ext z
    rcases z with i|w <;> simp [R]
  rw [← card_neighborFinset_eq_degree,he,Finset.card_disjSum,card_neighborFinset_eq_degree,
    qa5]
  simp only [R,Finset.card_filter,Fin.sum_univ_two,rootSet_zero,rootSet_one]
  ac_rfl
end Boundary
section Host
variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
variable (h : H40 B)
abbrev U:=(h.U : Set V)
abbrev J:=B.induce (h.U : Set V)
def qaa1 (F : Finset (U h)) (P : (U h)→ (U h)→ Prop) (q : ℕ) : Prop :=
  ∃ m d : ℕ,2≤ m∧(d=1∨d=2)∧∀ i : Fin q,
    ∃ a b,P a b∧∃ p : B.Walk a.val b.val,p.IsPath∧p.length=m+i.val*d ∧
      ∀ z∈p.support,z∈Subtype.val '' (F : Set (U h))→ z=a.val∨z=b.val
theorem qs5 (coy : COY4) {F Q O : Finset (U h)}
    (c : Exterior (J h) F Q) (hOF : O⊆F) (hO : O.card≤ 1) (hF : 4≤ F.card)
    {A₁ A₂ : Finset (Q : Set (U h))} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (rep : ∀ v : (Q : Set (U h)),∀ a∈F,a∉O→ (J h).Adj v.val a→ v∈A₁∨v∈A₂)
    {q : ℕ} (hq₁ : 1≤ q) (hq₄ : q≤ 4)
    (loss : ∀ v : (Q : Set (U h)),(F.filter ((J h).Adj v.val)).card+q ≤
      4+((if v∈A₁ then 1 else 0)+(if v∈A₂ then 1 else 0)))
    {P : (U h)→ (U h)→ Prop}
    (ends : ∀ u∈A₁,∀ v∈A₂,∃ a b,P a b∧a∈F∧b∈F ∧
      a≠b∧(J h).Adj a u.val∧(J h).Adj v.val b) :
    qaa1 h F P q:=by
  classical
  let W:=(Q : Set (U h))
  let I:=(J h).induce (Q : Set (U h))
  let H:=bg0 I A₁ A₂
  let Z₀ : Finset W:=Finset.univ.filter fun v=>v.val∈h.D
  let Z:=Z₀.map qd4
  have hZ (v : W) : Sum.inr v∈Z↔v.val∈h.D:=by simp [Z,Z₀,qd4]
  have hI (v : W) : ∀ z∈(F : Set (U h)),v.val.val≠z.val:=by
    intro z hz he
    exact Finset.disjoint_left.mp c.disj v.property ((Subtype.ext he).symm ▸ hz)
  let K : Set V:=Subtype.val '' (F : Set (U h))
  have hIK (v : W) : v.val.val∉K:=by rintro ⟨z,hz,he⟩;exact hI v z hz he.symm
  have aux (v : W) : (J h).degree v.val+q≤ 4+H.degree (Sum.inr v):=by
    have:=loss v
    have hJ:=qs6 v.property c.disj c.closed
    have hH:=qae7 (G:=(J h)) (A₁:=A₁) (A₂:=A₂) v
    change H.degree (Sum.inr v)=_ at hH
    omega
  have hW : 4≤ Fintype.card (Fin 2 ⊕ W):=by
    simpa [W,Fintype.card_sum] using Nat.add_le_add_left c.card 2
  have hr : Rt0 H (Sum.inl 0) (Sum.inl 1):=qae6 h.hconn4 c hOF hO hF h₁ h₂ rep
  obtain ⟨direct,extra⟩:=qak1 coy hr hW hq₁ hq₄ (Z:=Z)
    (by simp [Z,qd4]) (by simp [Z,qd4])
    (by
      rintro (i|v) hv₀ hv₁
      · rcases qa8 i with rfl|rfl <;> contradiction
      · have:=aux v
        have hd : 4≤ (J h).degree v.val:=h.hdeg4 v.val
        omega)
    (by
      rintro (i|v) hv₀ hv₁ hvZ
      · rcases qa8 i with rfl|rfl <;> contradiction
      · have:=aux v
        have hd : 5≤ (J h).degree v.val:=h.hdeg5_off_D v.val (fun hv=>hvZ ((hZ v).mpr hv))
        omega)
  have choose (u : W) (hu : u∈A₁) (v : W) (hv : v∈A₂) :
      ∃ a b : (U h),P a b∧a.val∈K∧b.val∈K ∧
        a.val≠b.val∧B.Adj a.val u.val.val∧B.Adj v.val.val b.val:=by
    obtain ⟨a,b,hp,ha,hb,hab,ea,eb⟩:=ends u hu v hv
    exact ⟨a,b,hp,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,fun he=>hab (Subtype.ext he),ea,eb⟩
  by_cases hz : 2≤ Z.card
  · obtain ⟨w,hw⟩ : Z₀.Nonempty:=by
      apply Finset.card_pos.mp
      have hz₀ : 2≤ Z₀.card:=by simpa [Z] using hz
      omega
    obtain ⟨cv,hcv,-⟩:=h.hD_adj w.val (Finset.mem_filter.mp hw).2
    have hcvU:=h.hc_not_mem cv hcv
    have hcvK : cv∉K:=fun ⟨a,_,he⟩=>hcvU (he ▸ a.property)
    have hcZ : ∀ v∈Z₀,B.Adj cv v.val.val:=by
      intro v hv
      obtain ⟨cv',hcv',e⟩:=h.hD_adj v.val (Finset.mem_filter.mp hv).2
      exact (Option.some_injective _ (hcv'.symm.trans hcv)) ▸ e
    let f : av0 I Z₀ →g B:=⟨fun o=>o.elim cv fun v=>v.val.val,by
      rintro (_|u) (_|v) e
      exacts [e.elim,hcZ v e,(hcZ u e).symm,e]⟩
    have hf : Function.Injective f:=by
      rintro (_|u) (_|v) e
      · rfl
      · exact (hcvU (show cv∈h.U from (show cv=v.val.val from e).symm ▸ v.val.property)).elim
      · exact (hcvU (show cv∈h.U from (show u.val.val=cv from e) ▸ u.val.property)).elim
      · exact congrArg some (Subtype.ext (Subtype.ext e))
    have hfK : ∀ w,f w∉K:=by
      rintro (_|w)
      · exact hcvK
      · exact hIK w
    obtain ⟨m,d,hm,hd,hs⟩:=extra hz
    refine ⟨m,d,hm,hd,fun i=>?_⟩
    obtain ⟨p,hp,hl⟩:=hs i
    let e:=qab7 I A₁ A₂ Z₀
    have hpm : (p.map e).IsPath:=qb8 e qp3 hp
    obtain ⟨a,b,hab,t,ht,htlen,hts⟩:=qaa0 f hf hfK (j:=Subtype.val)
      (P:=P) (fun u hu v hv=>by
        obtain ⟨u',hu',rfl⟩:=Finset.mem_map.mp hu
        obtain ⟨v',hv',rfl⟩:=Finset.mem_map.mp hv
        exact choose u' hu' v' hv') hpm
    exact ⟨a,b,hab,t,ht,htlen.trans ((Walk.length_map _ _).trans hl),hts⟩
  · let f : I →g B:=(Embedding.induce (h.U : Set V)).toHom.comp
      (Embedding.induce (Q : Set (U h))).toHom
    have hf : Function.Injective f:=fun _ _ e=>Subtype.ext (Subtype.ext e)
    obtain ⟨m,d,hm,hd,hs⟩:=direct (by omega)
    refine ⟨m,d,hm,hd,fun i=>?_⟩
    obtain ⟨p,hp,hl⟩:=hs i
    obtain ⟨a,b,hab,t,ht,htlen,hts⟩:=qaa0 f hf hIK (j:=Subtype.val) choose hp
    exact ⟨a,b,hab,t,ht,htlen.trans hl,hts⟩
theorem qx3 (hB : Nf0 B) {F : Finset (U h)} {P : (U h)→ (U h)→ Prop}
    {p q n : ℕ} (hp : 1≤ p) (hq : 1≤ q) (hs : 6≤ p+q) (hn : 1≤ n)
    (family : qaa1 h F P q)
    (core : ∀ a b,P a b→ ∀ i : Fin p,Route (J h) F a b (n+i.val*2)) : False:=by
  obtain ⟨m,d,hm,hd,hf⟩:=family
  obtain ⟨j,i,hdiv⟩:=qi3 hq hp (by omega) hd (Or.inr rfl) m n 0
  obtain ⟨a,b,hab,t,ht,htl,hts⟩:=hf j
  obtain ⟨s,hsp,hsl,hss⟩:=core a b hab i
  let e : J h →g B:=(Embedding.induce (h.U : Set V)).toHom
  have hmap:=Walk.length_map e s
  have hint : ∀ z,z∈t.support→ z∈(s.map e).support→ z=a.val∨z=b.val:=by
    intro z hz hz'
    apply hts z hz
    rw [Walk.support_map,List.mem_map] at hz'
    obtain ⟨w,hw,rfl⟩:=hz'
    exact ⟨w,hss w hw,rfl⟩
  have hlen : 3≤ t.length+(s.map e).length:=by
    rw [htl,hmap,hsl]
    omega
  have hdiv' : 5∣t.length+(s.map e).length:=by
    rw [htl,hmap,hsl]
    simpa using hdiv
  exact qc4 hB ht (qb8 e Subtype.val_injective hsp) hint hlen hdiv'
def qai1 (Q S : Finset (U h)) : Prop :=
  ∃ v∈Q,∃ a∈S,(J h).Adj v a
theorem qae1 (coy : COY4) (hB : Nf0 B) {r : ℕ}
    {S T Q O : Finset (U h)} (c : SquareCore (J h) r S T)
    (e : Exterior (J h) (S∪T) Q) (hOT : O⊆T) (hO : O.card≤ 1)
    (hOr : O.card≤ r - 2) (hc : Cross (J h) S (T\O))
    (hS : qai1 h Q S) (hT : qai1 h Q (T\O)) : False:=by
  classical
  let A₁ : Finset (Q : Set (U h)) :=
    Finset.univ.filter fun v=>∃ a∈S,(J h).Adj v.val a
  let A₂ : Finset (Q : Set (U h)) :=
    Finset.univ.filter fun v=>∃ b∈T\O,(J h).Adj v.val b
  have mem₁ (v : (Q : Set (U h))) :
      v∈A₁↔∃ a∈S,(J h).Adj v.val a:=by simp [A₁]
  have mem₂ (v : (Q : Set (U h))) :
      v∈A₂↔∃ b∈T\O,(J h).Adj v.val b:=by simp [A₂]
  have ne₁ : A₁.Nonempty:=by
    obtain ⟨u,hu,a,ha,e⟩:=hS
    exact ⟨⟨u,hu⟩,(mem₁ _).mpr ⟨a,ha,e⟩⟩
  have ne₂ : A₂.Nonempty:=by
    obtain ⟨v,hv,b,hb,e⟩:=hT
    exact ⟨⟨v,hv⟩,(mem₂ _).mpr ⟨b,hb,e⟩⟩
  have rep : ∀ v : (Q : Set (U h)),∀ a∈S∪T,a∉O →
      (J h).Adj v.val a→ v∈A₁∨v∈A₂:=by
    intro v a ha haO ea
    rcases Finset.mem_union.mp ha with ha|ha
    · exact Or.inl ((mem₁ v).mpr ⟨a,ha,ea⟩)
    · exact Or.inr ((mem₂ v).mpr ⟨a,Finset.mem_sdiff.mpr ⟨ha,haO⟩,ea⟩)
  have hr₂:=c.lower
  have hr₄:=c.upper
  have hF : 4≤ (S∪T).card:=by
    rw [Finset.card_union_of_disjoint c.disj]
    have:=c.left_card
    have:=c.right_card
    omega
  refine qx3 h hB (F:=S∪T)
    (P:=fun a b=>a∈S∧b∈T∧(J h).Adj a b) (p:=r) (q:=6 - r) (n:=1)
    (by omega) (by omega) (by omega) (by simp) ?_ ?_
  · refine qs5 h coy e (hOT.trans Finset.subset_union_right) hO hF ne₁ ne₂ rep
      (by omega) (by omega) ?_ (P:=fun a b=>a∈S∧b∈T∧(J h).Adj a b) ?_
    · intro v
      have hbound:=c.exterior v.val (fun hv=>Finset.disjoint_left.mp e.disj v.property hv)
      by_cases hv₁ : v∈A₁
      · simp only [hv₁,if_true]
        omega
      by_cases hv₂ : v∈A₂
      · simp only [hv₁,hv₂,if_false,if_true]
        omega
      have hsub : (S∪T).filter ((J h).Adj v.val)⊆O:=by
        intro a ha
        obtain ⟨ha,ea⟩:=Finset.mem_filter.mp ha
        by_contra hn
        exact (rep v a ha hn ea).elim hv₁ hv₂
      have:=Finset.card_le_card hsub
      simp only [hv₁,hv₂,if_false]
      omega
    · intro u hu v hv
      obtain ⟨a,ha,ea⟩:=(mem₁ u).mp hu
      obtain ⟨b,hb,eb⟩:=(mem₂ v).mp hv
      have hbT:=(Finset.mem_sdiff.mp hb).1
      exact ⟨a,b,⟨ha,hbT,hc a ha b hb⟩,Finset.mem_union_left _ ha,
        Finset.mem_union_right _ hbT,fun he=>Finset.disjoint_left.mp c.disj ha (he ▸ hbT),
        ea.symm,eb⟩
  · intro a b hab i
    obtain ⟨ha,hb,eab⟩:=hab
    have hi₁ : i.val+1≤ S.card:=i.isLt.trans_le c.left_card
    have hi₂ : i.val+1≤ T.card:=i.isLt.trans_le c.right_card
    rcases c.shape with ⟨hc',-⟩|⟨x,y,hm,hs,ht,hr⟩
    · simpa [Nat.add_comm,Nat.mul_comm] using ql0 i.val c.disj hc' ha hb hi₁ hi₂
    · simpa [Nat.add_comm,Nat.mul_comm] using
        qaf3 i.val c.disj hm ha hb eab hi₁ hi₂ (by omega) (by omega)
theorem qx8 (coy : COY4) (hB : Nf0 B) {r : ℕ} {S T Q : Finset (U h)}
    {x y : U h} (c : SquareCore (J h) r S T) (e : Exterior (J h) (S∪T) Q)
    (hm : Missing (J h) S T x y) (hr : 3≤ r)
    (hS : qai1 h Q S) (hT : qai1 h Q (T.erase y)) : False:=by
  apply qae1 h coy hB c e (O:={y}) (by simpa using hm.2.1) (by simp) (by simp only [Finset.card_singleton];omega)
  · intro a ha b hb
    exact (hm.2.2 a ha b (Finset.mem_sdiff.mp hb).1).mpr
      (Or.inr (by simpa using (Finset.mem_sdiff.mp hb).2))
  · exact hS
  · simpa only [Finset.sdiff_singleton_eq_erase] using hT
theorem qao8 (coy : COY4) (hB : Nf0 B) {r : ℕ} {S T Q : Finset (U h)}
    (c : SquareCore (J h) r S T) (e : Exterior (J h) (S∪T) Q)
    (hT : ¬ qai1 h Q T) : False:=by
  classical
  have hr₂:=c.lower
  have hr₄:=c.upper
  have hF : 4≤ (S∪T).card:=by
    rw [Finset.card_union_of_disjoint c.disj]
    have:=c.left_card
    have:=c.right_card
    omega
  have left (v : (Q : Set (U h))) {a : U h} (ha : a∈S∪T)
      (ea : (J h).Adj v.val a) : a∈S :=
    (Finset.mem_union.mp ha).resolve_right (fun haT=>hT ⟨v.val,v.property,a,haT,ea⟩)
  let R:=qm1 (J h) (S∪T) Q
  have hR : 4≤ R.card:=qt3 h.hconn4 e hF
  have hRS : R⊆S:=by
    intro a ha
    obtain ⟨ha,v,hv,ev⟩:=Finset.mem_filter.mp ha
    exact left ⟨v,hv⟩ ha ev
  have hS : 4≤ S.card:=hR.trans (Finset.card_le_card hRS)
  obtain ⟨a₀,ha₀⟩:=Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨b₀,hb₀,hba⟩:=Finset.exists_mem_ne (by omega : 1 < R.card) a₀
  obtain ⟨-,u,hu,eu⟩:=Finset.mem_filter.mp ha₀
  obtain ⟨-,v,hv,ev⟩:=Finset.mem_filter.mp hb₀
  let N (w : (Q : Set (U h))):=S.filter ((J h).Adj w.val)
  have memN (w : (Q : Set (U h))) (a : U h) :
      a∈N w↔a∈S∧(J h).Adj w.val a:=Finset.mem_filter
  have eqN (w : (Q : Set (U h))) :
      (S∪T).filter ((J h).Adj w.val)=N w:=by
    ext a
    simp only [Finset.mem_filter,memN]
    exact ⟨fun h=>⟨left w h.1 h.2,h.2⟩,fun h=>⟨Finset.mem_union_left _ h.1,h.2⟩⟩
  let A₁:=Finset.univ.filter fun w=>2≤ (N w).card∨a₀∈N w
  let A₂:=Finset.univ.filter fun w=>((N w).erase a₀).Nonempty
  have mem₁ (w : (Q : Set (U h))) : w∈A₁↔2≤ (N w).card∨a₀∈N w:=by
    simp [A₁]
  have mem₂ (w : (Q : Set (U h))) : w∈A₂↔((N w).erase a₀).Nonempty:=by simp [A₂]
  have ne₁ : A₁.Nonempty:=⟨⟨u,hu⟩,(mem₁ _).mpr (Or.inr ((memN _ _).mpr ⟨hRS ha₀,eu⟩))⟩
  have ne₂ : A₂.Nonempty :=
    ⟨⟨v,hv⟩,(mem₂ _).mpr ⟨b₀,Finset.mem_erase.mpr ⟨hba,(memN _ _).mpr ⟨hRS hb₀,ev⟩⟩⟩⟩
  have repN (w : (Q : Set (U h))) (a : U h) (ha : a∈N w) : w∈A₁∨w∈A₂:=by
    by_cases h : a=a₀
    · exact Or.inl ((mem₁ _).mpr (Or.inr (h ▸ ha)))
    · exact Or.inr ((mem₂ _).mpr ⟨a,Finset.mem_erase.mpr ⟨h,ha⟩⟩)
  let q:=if r=2 then 4 else 3
  let p:=6 - q
  have hq : q=4∨q=3:=by dsimp [q];split_ifs <;> simp
  refine qx3 h hB (F:=S∪T)
    (P:=fun a b=>a∈S∧b∈S∧a≠b) (p:=p) (q:=q) (n:=2)
    (by dsimp [p];omega) (by omega) (by dsimp [p];omega) (by simp) ?_ ?_
  · refine qs5 h coy e (O:=∅) (by simp) (by simp) hF ne₁ ne₂
      (fun w a ha _ ea=>repN w a ((memN _ _).mpr ⟨left w ha ea,ea⟩))
      (by omega) (by omega) ?_ (P:=fun a b=>a∈S∧b∈S∧a≠b) ?_
    · intro w
      rw [eqN]
      have hc:=c.exterior w.val (fun hw=>Finset.disjoint_left.mp e.disj w.property hw)
      rw [eqN] at hc
      by_cases big : 2≤ (N w).card
      · obtain ⟨a,ha,hne⟩:=Finset.exists_mem_ne (by omega : 1 < (N w).card) a₀
        have h₁:=(mem₁ w).mpr (Or.inl big)
        have h₂:=(mem₂ w).mpr ⟨a,Finset.mem_erase.mpr ⟨hne,ha⟩⟩
        have hq₃ : q=3:=by
          have : r≠2:=by omega
          simp [q,this]
        simp only [h₁,h₂,if_true,hq₃]
        omega
      · by_cases hz : (N w).card=0
        · omega
        · obtain ⟨a,ha⟩:=Finset.card_pos.mp (by omega : 0 < (N w).card)
          rcases repN w a ha with hh|hh <;> simp only [hh,if_true] <;> omega
    · intro w hw w' hw'
      obtain ⟨b,hb⟩:=(mem₂ w').mp hw'
      obtain ⟨hb₁,hb₂⟩:=Finset.mem_erase.mp hb
      obtain ⟨a,ha,hab⟩ : ∃ a∈N w,a≠b:=((mem₁ w).mp hw).elim
        (fun hh=>Finset.exists_mem_ne (by omega) b) (fun hh=>⟨a₀,hh,hb₁.symm⟩)
      obtain ⟨haS,ea⟩:=(memN _ _).mp ha
      obtain ⟨hbS,eb⟩:=(memN _ _).mp hb₂
      exact ⟨a,b,⟨haS,hbS,hab⟩,Finset.mem_union_left _ haS,
        Finset.mem_union_left _ hbS,hab,ea.symm,eb⟩
  · intro a b hab i
    obtain ⟨ha,hb,hab⟩:=hab
    have hi:=i.isLt
    have hi₃ : i.val < 3:=by dsimp [p] at hi;omega
    have hiT : i.val+1≤ T.card:=by
      have ht:=c.right_card
      by_cases he : r=2
      · simp [p,q,he] at hi
        omega
      · omega
    rcases c.shape with ⟨hc,-⟩|⟨x,y,hm,hs,ht,hr⟩
    · simpa [Nat.add_comm,Nat.mul_comm] using
        qq7 i.val c.disj hc ha hb hab (by omega) hiT
    · have h':=qq7 i.val (c.disj.mono_right (Finset.erase_subset y T))
        (fun u hu v hv=>(hm.2.2 u hu v (Finset.mem_of_mem_erase hv)).mpr
          (Or.inr (Finset.ne_of_mem_erase hv))) ha hb hab (by omega)
        (by rw [Finset.card_erase_of_mem hm.2.1];omega)
      simpa [Nat.add_comm,Nat.mul_comm] using
        h'.mono (Finset.union_subset_union Finset.Subset.rfl (Finset.erase_subset y T))
end Host
theorem qaq2 (coy : COY4) {V : Type} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] (hB : Nf0 B) (h : H40 B)
    (h3 : 3∉(B.induce (h.U : Set V)).cycleLengths) :
    4∉(B.induce (h.U : Set V)).cycleLengths:=by
  classical
  intro h4
  obtain ⟨r,S,T,c⟩:=qam8 (qk1 (h.U : Set V) hB) h3 h4
  obtain ⟨Q,e⟩:=qai5 c h.hdeg4 (qad1 h3 c h.hD_def h.hD_card h.hdeg4)
  have e' : Exterior (J h) (T∪S) Q:=by simpa only [Finset.union_comm T S] using e
  by_cases hS : qai1 h Q S
  · by_cases hT : qai1 h Q T
    · rcases c.shape with ⟨hc,-⟩|⟨x,y,hm,hs,ht,hr⟩
      · exact qae1 h coy hB c e (O:=∅) (by simp) (by simp) (by simp)
          (by simpa using hc) hS (by simpa using hT)
      · by_cases hT' : qai1 h Q (T.erase y)
        · exact qx8 h coy hB c e hm hr hS hT'
        · have hS' : qai1 h Q (S.erase x):=by
            by_contra hn
            have hF : 4≤ (S∪T).card:=by rw [Finset.card_union_of_disjoint c.disj];omega
            have hc : 4≤ (qm1 (J h) (S∪T) Q).card :=
              qt3 h.hconn4 e hF
            have hsub : qm1 (J h) (S∪T) Q⊆{x,y}:=by
              intro a ha
              obtain ⟨ha,v,hv,ev⟩:=Finset.mem_filter.mp ha
              rcases Finset.mem_union.mp ha with ha|ha
              · by_cases he : a=x
                · simp [he]
                · exact (hn ⟨v,hv,a,Finset.mem_erase.mpr ⟨he,ha⟩,ev⟩).elim
              · by_cases he : a=y
                · simp [he]
                · exact (hT' ⟨v,hv,a,Finset.mem_erase.mpr ⟨he,ha⟩,ev⟩).elim
            have:=(Finset.card_le_card hsub).trans Finset.card_le_two
            omega
          exact qx8 h coy hB c.flip e' hm.flip hr hT hS'
    · exact qao8 h coy hB c e hT
  · exact qao8 h coy hB c.flip e' hS
end DeanK5
end M5
