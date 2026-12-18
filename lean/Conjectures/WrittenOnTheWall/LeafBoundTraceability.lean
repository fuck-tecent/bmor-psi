import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open SimpleGraph Finset

/- Connected sets and spanning trees. Enlarge a connected centre without decreasing its
boundary until it dominates. Give each remaining vertex a single attachment to the centre. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def fringe (G : SimpleGraph V) (s : Finset V) : Finset V := by
  classical
  exact univ.filter (fun v => v ∉ s ∧ ∃ u ∈ s, G.Adj u v)

@[simp] lemma mem_fringe {s : Finset V} {v : V} :
    v ∈ fringe G s ↔ v ∉ s ∧ ∃ u ∈ s, G.Adj u v := by
  classical
  simp [fringe]

omit [Fintype V] [DecidableEq V] in
lemma along {s : Finset V}
    (hc : ∀ a ∈ s, ∀ b, G.Adj a b → b ∈ s) {x y : V}
    (p : G.Walk x y) : x ∈ s → y ∈ s := by
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (hc _ hx _ h)

lemma add_point {s : Finset V} (hs : (G.induce (s : Set V)).Connected)
    {a : V} (ha : a ∈ fringe G s) :
    (G.induce ((insert a s : Finset V) : Set V)).Connected := by
  obtain ⟨_, u, hu, e⟩ := mem_fringe.mp ha
  have h₁ : (G.induce ({a} : Set V)).Preconnected := Preconnected.of_subsingleton
  have ee : ((insert a s : Finset V) : Set V) = (s : Set V) ∪ {a} := by
    ext x
    simp
  rw [ee]
  exact connected_induce_union hs.preconnected h₁ hu (Set.mem_singleton a) e

lemma step_fringe {s : Finset V} {a b : V} (ha : a ∈ fringe G s)
    (e : G.Adj a b) (hb : b ∉ s ∪ fringe G s) :
    (fringe G s).card ≤ (fringe G (insert a s)).card := by
  have hn := not_or.mp (mt Finset.mem_union.mpr hb)
  have sub : insert b ((fringe G s).erase a) ⊆ fringe G (insert a s) := by
    intro x hx
    rcases mem_insert.mp hx with he | he
    · subst x
      exact mem_fringe.mpr ⟨by simp [e.ne.symm, hn.1], a, mem_insert_self .., e⟩
    obtain ⟨hxa,hx'⟩ := mem_erase.mp he
    obtain ⟨out,u,hu,adj⟩ := mem_fringe.mp hx'
    exact mem_fringe.mpr ⟨by simp [hxa,out], u, mem_insert_of_mem hu, adj⟩
  have h := card_le_card sub
  have hb' : b ∉ (fringe G s).erase a := fun h' => hn.2 (mem_of_mem_erase h')
  rwa [card_insert_of_notMem hb', card_erase_add_one ha] at h

theorem enlarge (hg : G.Connected) {s : Finset V}
    (hs : (G.induce (s : Set V)).Connected) :
    ∃ t : Finset V, (G.induce (t : Set V)).Connected ∧
      (fringe G s).card ≤ (fringe G t).card ∧ ∀ x, x ∉ t → x ∈ fringe G t := by
  classical
  let F := univ.filter fun t : Finset V =>
    (G.induce (t : Set V)).Connected ∧ (fringe G s).card ≤ (fringe G t).card
  have he : s ∈ F := mem_filter.mpr ⟨mem_univ _, hs, le_rfl⟩
  obtain ⟨t,ht,hm⟩ := F.exists_max_image Finset.card ⟨s,he⟩
  obtain ⟨_,htc,htl⟩ := mem_filter.mp ht
  refine ⟨t,htc,htl,?_⟩
  have cl : ∀ a ∈ t ∪ fringe G t, ∀ b, G.Adj a b → b ∈ t ∪ fringe G t := by
    intro a ha b e
    rcases mem_union.mp ha with ai | af
    · by_cases hb : b ∈ t
      · exact mem_union_left _ hb
      exact mem_union_right _ (mem_fringe.mpr ⟨hb,a,ai,e⟩)
    by_contra hb
    have good : insert a t ∈ F := mem_filter.mpr ⟨mem_univ _,add_point htc af,
      htl.trans (step_fringe af e hb)⟩
    have h := hm _ good
    rw [card_insert_of_notMem (mem_fringe.mp af).1] at h
    omega
  intro x hx
  obtain ⟨⟨z,hz⟩⟩ := htc.nonempty
  obtain ⟨p⟩ := hg.preconnected z x
  exact (mem_union.mp (along cl p (mem_union_left _ hz))).resolve_left hx

theorem tree_of_cover [Nontrivial V] {s : Finset V}
    (hs : (G.induce (s : Set V)).Connected)
    (hd : ∀ x, x ∉ s → x ∈ fringe G s) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ v ∈ fringe G s, ∃! u, T.Adj v u := by
  classical
  have chooseOne : ∀ x : V, ∃ y, y ∈ s ∧ (x ∉ s → G.Adj x y) ∧ (x ∈ s → x = y) := by
    intro x
    by_cases hx : x ∈ s
    · exact ⟨x,hx,fun h => (h hx).elim,fun _ => rfl⟩
    obtain ⟨_,z,hz,ez⟩ := mem_fringe.mp (hd x hx)
    exact ⟨z,hz,fun _ => ez.symm,fun h => (hx h).elim⟩
  choose f hf using chooseOne
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (x ∉ s → y = f x) ∧ (y ∉ s → x = f y)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  let lift : G.induce (s : Set V) →g H := {
    toFun := Subtype.val
    map_rel' := by
      intro a b h
      exact ⟨induce_adj.mp h,fun hn => (hn a.property).elim,fun hn => (hn b.property).elim⟩ }
  have toC (a : V) : H.Reachable a (f a) := by
    by_cases ha : a ∈ s
    · exact (hf a).2.2 ha ▸ (Reachable.refl (G := H) a)
    have h : H.Adj a (f a) := ⟨(hf a).2.1 ha,fun _ => rfl,fun hn => (hn (hf a).1).elim⟩
    exact h.reachable
  have con : H.Connected := by
    constructor
    intro a b
    have p : H.Reachable (f a) (f b) :=
      (hs.preconnected ⟨f a,(hf a).1⟩ ⟨f b,(hf b).1⟩).map lift
    exact (toC a).trans (p.trans (toC b).symm)
  obtain ⟨T,leH,ist⟩ := con.exists_isTree_le
  refine ⟨T,fun _ _ e => (leH e).1,ist,?_⟩
  intro v hv
  have ho := (mem_fringe.mp hv).1
  obtain ⟨u,eu⟩ := ist.connected.preconnected.exists_adj_of_nontrivial v
  exact ⟨u,eu,fun w ew => ((leH ew).2.1 ho).trans ((leH eu).2.1 ho).symm⟩

theorem boundary_to_tree [Nontrivial V] (hg : G.Connected) {s : Finset V}
    (hs : (G.induce (s : Set V)).Connected) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
      (fringe G s).card ≤ (univ.filter (fun v : V => T.degree v = 1)).card := by
  classical
  obtain ⟨t,ht,hl,hd⟩ := enlarge hg hs
  obtain ⟨T,hT,htr,hv⟩ := tree_of_cover ht hd
  refine ⟨T,inferInstance,hT,htr,hl.trans (card_le_card ?_)⟩
  intro v h
  exact mem_filter.mpr ⟨mem_univ _,degree_eq_one_iff_existsUnique_adj.mpr (hv v h)⟩

variable [Nontrivial V] [DecidableRel G.Adj]

/-- This is the exact spanning-tree assumption from the task. -/
def LeafHyp (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (T : SimpleGraph V) [DecidableRel T.Adj], T ≤ G → T.IsTree →
    ∀ u v : V, u ≠ v →
      (univ.filter (fun x : V => T.degree x = 1)).card + 1 ≤
        2 * max (G.degree u) (G.degree v)

theorem boundary_bound (hg : G.Connected) (h : LeafHyp G) {s : Finset V}
    (hs : (G.induce (s : Set V)).Connected) (u v : V) (hne : u ≠ v) :
    (fringe G s).card + 1 ≤ 2 * max (G.degree u) (G.degree v) := by
  obtain ⟨T,dec,hT,htr,hl⟩ := boundary_to_tree hg hs
  exact (Nat.add_le_add_right hl 1).trans (@h T dec hT htr u v hne)

end Wow190

/- Equality in the boundary bound. Adding one boundary vertex with a neighbour beyond the
boundary replaces exactly one point. Different distant vertices use disjoint portions of the
boundary. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {s : Finset V} {k : ℕ}

/-- A connected centre that attains the uniform boundary bound. -/
structure Peak (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop where
  con : (G.induce (s : Set V)).Connected
  size : (fringe G s).card = k
  bound : ∀ r : Finset V, (G.induce (r : Set V)).Connected → (fringe G r).card ≤ k

lemma Peak.step (h : Peak G s k) {a b : V} (ha : a ∈ fringe G s)
    (ab : G.Adj a b) (hb : b ∉ s ∪ fringe G s) :
    Peak G (insert a s) k ∧
    fringe G (insert a s) = insert b ((fringe G s).erase a) := by
  have hc := add_point h.con ha
  have hh := h.bound _ hc
  have hl := step_fringe ha ab hb
  rw [h.size] at hl
  have hn := not_or.mp (mt Finset.mem_union.mpr hb)
  refine ⟨⟨hc,le_antisymm hh hl,h.bound⟩,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    rcases mem_insert.mp hx with he | he
    · subst x
      exact mem_fringe.mpr ⟨by simp [ab.ne.symm,hn.1],a,mem_insert_self ..,ab⟩
    obtain ⟨hne,hx'⟩ := mem_erase.mp he
    obtain ⟨out,u,hu,e⟩ := mem_fringe.mp hx'
    exact mem_fringe.mpr ⟨by simp [hne,out],u,mem_insert_of_mem hu,e⟩
  · have hb' : b ∉ (fringe G s).erase a := fun h' => hn.2 (mem_of_mem_erase h')
    rwa [card_insert_of_notMem hb',card_erase_add_one ha,h.size]

lemma Peak.unique (h : Peak G s k) {a b c : V} (ha : a ∈ fringe G s)
    (hb : b ∉ s ∪ fringe G s) (hc : c ∉ s ∪ fringe G s)
    (ab : G.Adj a b) (ac : G.Adj a c) : b = c := by
  have eq := (h.step ha ab hb).2
  have hco := not_or.mp (mt Finset.mem_union.mpr hc)
  have hcm : c ∈ fringe G (insert a s) :=
    mem_fringe.mpr ⟨by simp [ac.ne.symm,hco.1],a,mem_insert_self ..,ac⟩
  rw [eq] at hcm
  exact ((mem_insert.mp hcm).resolve_right (fun h' => hco.2 (mem_of_mem_erase h'))).symm

lemma cross (hg : G.Connected) (h : Peak G s k) {x : V} (hx : x ∉ s ∪ fringe G s) :
    ∃ a ∈ fringe G s, ∃ b, G.Adj a b ∧ b ∉ s ∪ fringe G s := by
  by_contra! hn
  have cl : ∀ a ∈ s ∪ fringe G s, ∀ b, G.Adj a b → b ∈ s ∪ fringe G s := by
    intro a ha b ab
    rcases mem_union.mp ha with ai | af
    · by_cases hb : b ∈ s
      · exact mem_union_left _ hb
      exact mem_union_right _ (mem_fringe.mpr ⟨hb,a,ai,ab⟩)
    exact hn a af b ab
  obtain ⟨⟨z,hz⟩⟩ := h.con.nonempty
  obtain ⟨p⟩ := hg.preconnected z x
  exact hx (along cl p (mem_union_left _ hz))

variable [DecidableRel G.Adj]

lemma Peak.near (h : Peak G s k) {x a : V} (hx : x ∉ s ∪ fringe G s)
    (ha : a ∈ fringe G s) (ax : G.Adj a x) :
    G.degree x ≤ (G.neighborFinset x ∩ fringe G s).card + 1 := by
  have h' := h.step ha ax hx
  have small : (G.neighborFinset x \ fringe G s).card ≤ 1 := by
    rw [card_le_one]
    have aux : ∀ b ∈ G.neighborFinset x \ fringe G s,
        G.Adj x b ∧ b ∉ insert a s ∪ fringe G (insert a s) := by
      intro b hb
      obtain ⟨nb,bf⟩ := mem_sdiff.mp hb
      have xb := (G.mem_neighborFinset _ _).mp nb
      have bs : b ∉ s := fun hi => hx (mem_union_right _
        (mem_fringe.mpr ⟨fun hi' => hx (mem_union_left _ hi'), b, hi, xb.symm⟩))
      refine ⟨xb,?_⟩
      rw [h'.2]
      simp [show b ≠ a from fun e => bf (e.symm ▸ ha),bs,xb.ne.symm,bf]
    intro b hb c hc
    have xm : x ∈ fringe G (insert a s) := h'.2.symm ▸ mem_insert_self ..
    exact h'.1.unique xm (aux b hb).2 (aux c hc).2 (aux b hb).1 (aux c hc).1
  have e := card_sdiff_add_card_inter (G.neighborFinset x) (fringe G s)
  rw [card_neighborFinset_eq_degree] at e
  omega

/-- A high-degree point beyond a saturated boundary sees at least
degree minus one points of that boundary. -/
theorem Peak.many (h : Peak G s k) (hg : G.Connected) {x : V}
    (hx : x ∉ s ∪ fringe G s) (hd : 3 ≤ G.degree x) :
    G.degree x ≤ (G.neighborFinset x ∩ fringe G s).card + 1 := by
  classical
  by_cases yes : ∃ a ∈ fringe G s, G.Adj a x
  · obtain ⟨a,ha,ax⟩ := yes
    exact h.near hx ha ax
  by_contra _
  let F := univ.filter fun r : Finset V =>
    Peak G r k ∧ x ∉ r ∪ fringe G r ∧ ¬ ∃ a ∈ fringe G r, G.Adj a x
  have se : s ∈ F := mem_filter.mpr ⟨mem_univ _,h,hx,yes⟩
  obtain ⟨r,hr,hm⟩ := F.exists_max_image Finset.card ⟨s,se⟩
  obtain ⟨_,peak,ox,nx⟩ := mem_filter.mp hr
  obtain ⟨a,ha,b,ab,hb⟩ := cross hg peak ox
  obtain ⟨pek,eq⟩ := peak.step ha ab hb
  have ne : x ≠ b := fun e => nx ⟨a,ha,e.symm ▸ ab⟩
  have xa : x ∉ insert a r ∪ fringe G (insert a r) := by
    rw [eq]
    have out := not_or.mp (mt Finset.mem_union.mpr ox)
    simp [ne,out.1,out.2,show x ≠ a from fun e => out.2 (e.symm ▸ ha)]
  have only : ∀ z ∈ fringe G (insert a r), G.Adj z x → z = b := by
    intro z hz zx
    rw [eq] at hz
    exact (mem_insert.mp hz).resolve_right fun he => nx ⟨z,mem_of_mem_erase he,zx⟩
  by_cases adj : G.Adj b x
  · have bm : b ∈ fringe G (insert a r) := by rw [eq]; exact mem_insert_self ..
    have one : (G.neighborFinset x ∩ fringe G (insert a r)).card ≤ 1 := by
      rw [card_le_one]
      intro y hy z hz
      obtain ⟨ny,fy⟩ := mem_inter.mp hy
      obtain ⟨nz,fz⟩ := mem_inter.mp hz
      exact (only y fy ((G.mem_neighborFinset _ _).mp ny).symm).trans
        (only z fz ((G.mem_neighborFinset _ _).mp nz).symm).symm
    have le := pek.near xa bm adj
    omega
  · have bigger : insert a r ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,pek,xa,?_⟩
      rintro ⟨z,hz,zx⟩
      exact adj ((only z hz zx) ▸ zx)
    have hh := hm _ bigger
    rw [card_insert_of_notMem (mem_fringe.mp ha).1] at hh
    omega

lemma Peak.separate (h : Peak G s k) {a b : V}
    (ha : a ∉ s ∪ fringe G s) (hb : b ∉ s ∪ fringe G s) (ab : a ≠ b) :
    Disjoint (G.neighborFinset a ∩ fringe G s) (G.neighborFinset b ∩ fringe G s) := by
  refine disjoint_left.mpr ?_
  intro z za zb
  obtain ⟨az,zf⟩ := mem_inter.mp za
  have bz := (mem_inter.mp zb).1
  exact ab (h.unique zf ha hb ((G.mem_neighborFinset _ _).mp az).symm
    ((G.mem_neighborFinset _ _).mp bz).symm)

theorem Peak.at_most_two {d : ℕ} (h : Peak G s (2*d-1)) (hg : G.Connected)
    (hd : 3 ≤ d) (w : V) (hw : ∀ x : V, x ≠ w → d ≤ G.degree x) :
    (univ.filter fun x : V => x ≠ w ∧ x ∉ s ∪ fringe G s).card ≤ 2 := by
  by_contra! hh
  obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := two_lt_card.mp hh
  obtain ⟨_,aw,ao⟩ := mem_filter.mp ma
  obtain ⟨_,bw,bo⟩ := mem_filter.mp mb
  obtain ⟨_,cw,co⟩ := mem_filter.mp mc
  let A := G.neighborFinset a ∩ fringe G s
  let B := G.neighborFinset b ∩ fringe G s
  let C := G.neighborFinset c ∩ fringe G s
  have ha : d ≤ A.card + 1 := (hw a aw).trans (h.many hg ao (hd.trans (hw a aw)))
  have hb : d ≤ B.card + 1 := (hw b bw).trans (h.many hg bo (hd.trans (hw b bw)))
  have hc : d ≤ C.card + 1 := (hw c cw).trans (h.many hg co (hd.trans (hw c cw)))
  have dab : Disjoint A B := h.separate ao bo ab
  have dabc : Disjoint (A ∪ B) C :=
    disjoint_union_left.mpr ⟨h.separate ao co ac,h.separate bo co bc⟩
  have sub : (A ∪ B) ∪ C ⊆ fringe G s := by
    intro z hz
    rcases mem_union.mp hz with z' | z'
    · rcases mem_union.mp z' with h' | h' <;> exact (mem_inter.mp h').2
    · exact (mem_inter.mp z').2
  have count := card_le_card sub
  rw [card_union_of_disjoint dabc,card_union_of_disjoint dab,h.size] at count
  omega

end Wow190

/- A longest simple path through w. Indices run from zero through n, so n is the number of
edges. Only positions in this closed interval matter. -/
namespace Wow190
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ}

def On (p : ℕ → V) (n : ℕ) (v : V) : Prop := ∃ i, i ≤ n ∧ p i = v
def Touch (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (v : V) : Prop :=
  ∃ i, i ≤ n ∧ G.Adj v (p i)

structure Line (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  inj : ∀ ⦃i j⦄, i ≤ n → j ≤ n → p i = p j → i = j
  adj : ∀ i, i < n → G.Adj (p i) (p (i+1))

structure Long (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) : Prop extends Line G p n where
  root : On p n w
  longest : ∀ {q m}, Line G q m → On q m w → m ≤ n

lemma Line.simple (l : Line G p n) :
    (List.ofFn fun i : Fin (n+1) => p i.val).Nodup := by
  apply List.nodup_ofFn.mpr
  exact fun a b e => Fin.ext (l.inj (Nat.le_of_lt_succ a.2) (Nat.le_of_lt_succ b.2) e)

lemma Long.exists_path [Fintype V] (G : SimpleGraph V) (w : V) :
    ∃ p n, Long G w p n := by
  classical
  let P := fun n => ∃ p, Line G p n ∧ On p n w
  have h0 : P 0 := ⟨fun _ => w,⟨by intros; omega,by intros; omega⟩,0,le_rfl,rfl⟩
  obtain ⟨p,h,r⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
  refine ⟨p,_,h,r,?_⟩
  intro q m a b
  have c := a.simple.length_le_card
  rw [List.length_ofFn] at c
  exact Nat.le_findGreatest (by omega) (show P m from ⟨q,a,b⟩)

lemma Line.ham [DecidableEq V] (l : Line G p n) (all : ∀ v, On p n v) :
    ∃ u v : V, ∃ a : G.Walk u v, a.IsHamiltonian := by
  let t := List.ofFn fun i : Fin (n+1) => p i.val
  have ne : t ≠ [] := by simp [t]
  have c : t.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [t,List.length_ofFn] at hi
    simp only [t,List.getElem_ofFn]
    exact l.adj i (by omega)
  refine ⟨_,_,Walk.ofSupport t ne c,?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support,Walk.isPath_def,Walk.support_ofSupport]
  refine ⟨l.simple,fun v => ?_⟩
  obtain ⟨i,h,e⟩ := all v
  exact List.mem_ofFn.mpr ⟨⟨i,by omega⟩,e⟩

lemma Long.mem (_l : Long G w p n) (h : i ≤ n) : On p n (p i) := ⟨_,h,rfl⟩

lemma Long.ne (l : Long G w p n) (a : i ≤ n) (b : j ≤ n) (h : i ≠ j) : p i ≠ p j :=
  fun e => h (l.inj a b e)

lemma Long.again (l : Long G w p n) (a : Line G q n) (h : On q n w) : Long G w q n :=
  ⟨a,h,l.longest⟩

def rev (p : ℕ → V) (n i : ℕ) := p (n-i)

lemma rev_on : On (rev p n) n v ↔ On p n v := by
  constructor
  · rintro ⟨i,h,e⟩
    exact ⟨n-i,by omega,e⟩
  · rintro ⟨i,h,e⟩
    exact ⟨n-i,by omega,by simpa [rev,Nat.sub_sub_self h] using e⟩

lemma Long.flip (l : Long G w p n) : Long G w (rev p n) n := by
  refine l.again ⟨?_,?_⟩ (rev_on.mpr l.root)
  · intro i j a b e
    have := l.inj (Nat.sub_le n i) (Nat.sub_le n j) e
    omega
  intro i hi
  unfold rev
  rw [show n-i = n-(i+1)+1 by omega]
  exact (l.adj _ (by omega)).symm

lemma Long.head (l : Long G w p n) (o : ¬On p n v) : ¬G.Adj v (p 0) := by
  intro e
  let q := fun k => if k=0 then v else p (k-1)
  have a : Line G q (n+1) := by
    constructor
    · intro i j hi hj eq
      simp only [q] at eq
      split_ifs at eq
      · omega
      · exact (o ⟨_,by omega,eq.symm⟩).elim
      · exact (o ⟨_,by omega,eq⟩).elim
      · have := l.inj (by omega) (by omega) eq
        omega
    intro i hi
    by_cases h : i=0
    · simpa [q,h] using e
    simp only [q,ite_eq_right h,ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using l.adj (i-1) (by omega)
  obtain ⟨i,hi,eq⟩ := l.root
  have := l.longest a ⟨i+1,by omega,by simp [q,eq]⟩
  omega

lemma Long.tail (l : Long G w p n) (o : ¬On p n v) : ¬G.Adj v (p n) := by
  simpa [rev] using l.flip.head (mt rev_on.mp o)

lemma Long.head_on (l : Long G w p n) (e : G.Adj (p 0) v) : On p n v :=
  by_contra fun h => l.head h e.symm

lemma Long.tail_on (l : Long G w p n) (e : G.Adj (p n) v) : On p n v :=
  by_contra fun h => l.tail h e.symm

def turn (p : ℕ → V) (j k : ℕ) := if k < j then p (j-1-k) else p k

lemma turn_on (h : j ≤ n) : On (turn p j) n v ↔ On p n v := by
  constructor
  · rintro ⟨i,a,e⟩
    unfold turn at e
    split at e <;> exact ⟨_,by omega,e⟩
  · rintro ⟨i,a,e⟩
    by_cases b : i < j
    · exact ⟨j-1-i,by omega,by rw [turn,ite_eq_left (by omega),show j-1-(j-1-i)=i by omega,e]⟩
    exact ⟨i,a,by rw [turn,ite_eq_right b,e]⟩

lemma Long.rotate (l : Long G w p n) (h : j ≤ n) (e : G.Adj (p 0) (p j)) :
    Long G w (turn p j) n := by
  refine l.again ⟨?_,?_⟩ ((turn_on h).mpr l.root)
  · intro i k hi hk eq
    unfold turn at eq
    split_ifs at eq <;> have := l.inj (by omega) (by omega) eq <;> omega
  intro i hi
  simp only [turn]
  split_ifs
  · rw [show j-1-i = j-1-(i+1)+1 by omega]
    exact (l.adj _ (by omega)).symm
  · rw [show j-1-i = 0 by omega,show i+1=j by omega]
    exact e
  · omega
  exact l.adj _ hi

lemma Long.roll (l : Long G w p n) (h : j ≤ n) (e : G.Adj (p n) (p j)) :
    ∃ q, Long G w q n ∧ (∀ z, On q n z ↔ On p n z) ∧ q 0 = p 0 ∧ q n = p (j+1) := by
  have lt : j < n := lt_of_le_of_ne h fun eq => e.ne (congrArg p eq.symm)
  have a : G.Adj (rev p n 0) (rev p n (n-j)) := by simpa [rev,Nat.sub_sub_self h] using e
  refine ⟨_,(l.flip.rotate (by omega) a).flip,fun z => rev_on.trans
    ((turn_on (by omega)).trans rev_on),?_,?_⟩
  · simp [rev,turn]
  · simp only [rev,Nat.sub_self,turn,ite_eq_left (show 0 < n-j by omega)]
    rw [show n-(n-j-1-0) = j+1 by omega]

end Wow190

/- Path operations. The splice reverses the segment after the skipped interval. The safety
hypothesis keeps the distinguished vertex w on the new path. -/
namespace Wow190
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ}

lemma Long.ends (l : Long G w p n) (o : ¬On p n v) (t : Touch G p n v) :
    ¬G.Adj (p 0) (p n) := by
  intro e
  obtain ⟨i,hi,vi⟩ := t
  have lt : i < n := lt_of_le_of_ne hi fun h => l.tail o (h ▸ vi)
  let q := fun k => if k < n-i then p (i+1+k) else p (k-(n-i))
  have eq : ∀ z, On q n z ↔ On p n z := by
    intro z
    constructor
    · rintro ⟨k,a,b⟩
      simp only [q] at b
      split at b <;> exact ⟨_,by omega,b⟩
    rintro ⟨k,a,b⟩
    by_cases h : i < k
    · exact ⟨k-(i+1),by omega,by simp only [q,ite_eq_left (show k-(i+1)<n-i by omega)]; rw [show i+1+(k-(i+1))=k by omega,b]⟩
    exact ⟨n-i+k,by omega,by simp [q,b]⟩
  have h : Long G w q n := by
    refine l.again ⟨?_,?_⟩ ((eq w).mpr l.root)
    · intro k j a b same
      simp only [q] at same
      split_ifs at same <;> have := l.inj (by omega) (by omega) same <;> omega
    intro k hk
    simp only [q]
    split_ifs
    · rw [← Nat.add_assoc]
      exact l.adj _ (by omega)
    · rw [show i+1+k=n by omega,show k+1-(n-i)=0 by omega]
      exact e.symm
    · omega
    rw [show k+1-(n-i)=k-(n-i)+1 by omega]
    exact l.adj _ (by omega)
  apply h.tail (mt (eq v).mp o)
  simpa [q,Nat.sub_sub_self hi, Nat.not_lt.mpr (Nat.sub_le n i)] using vi

def swap (p : ℕ → V) (i : ℕ) (v : V) (k : ℕ) := if k=i then v else p k

lemma Long.swap_at (l : Long G w p n) (o : ¬On p n v) (a : i ≤ n) (b : p i ≠ w)
    (left : ∀ j, j+1=i → G.Adj v (p j)) (right : i<n → G.Adj v (p (i+1))) :
    Long G w (swap p i v) n ∧ ¬On (swap p i v) n (p i) := by
  constructor
  · apply l.again
    · constructor
      · intro j k hj hk eq
        unfold swap at eq
        split_ifs at eq
        · omega
        · exact (o ⟨_,hk,eq.symm⟩).elim
        · exact (o ⟨_,hj,eq⟩).elim
        exact l.inj hj hk eq
      intro j hj
      simp only [swap]
      split_ifs with h k
      · omega
      · subst j
        exact right hj
      · exact (left j (by omega)).symm
      exact l.adj _ hj
    obtain ⟨j,hj,eq⟩ := l.root
    have ji : j ≠ i := by rintro rfl; contradiction
    exact ⟨j,hj,by simp [swap,ji,eq]⟩
  rintro ⟨j,hj,eq⟩
  unfold swap at eq
  split at eq
  · exact o ⟨_,a,eq.symm⟩
  exact ‹j ≠ i› (l.inj hj a eq)

lemma Long.drop (l : Long G w p n) (o : ¬On p n v) (ou : ¬On p n u)
    (e : G.Adj v u) (yw : p 0 ≠ w) (h : G.Adj v (p 1)) : False := by
  have h' := (l.swap_at o (Nat.zero_le n) yw (by intros; omega) (fun _ => h)).1
  have no : ¬On (swap p 0 v) n u := by
    rintro ⟨j,hj,eq⟩
    unfold swap at eq
    split at eq
    · exact e.ne eq
    exact ou ⟨_,hj,eq⟩
  exact h'.head no (by simpa [swap] using e.symm)

set_option maxHeartbeats 1600000 in
lemma Long.splice {r : ℕ} (l : Long G w p n) (a : Line G q m)
    (o : ∀ k, k ≤ m → ¬ On p n (q k))
    (ir : i ≤ r) (rj : r < j) (jn : j < n)
    (left : G.Adj (q 0) (p i)) (right : G.Adj (q m) (p j))
    (link : G.Adj (p (r+1)) (p (j+1)))
    (safe : ∀ k, i < k → k ≤ r → p k ≠ w) : i+m+1 ≤ r := by
  let z := i+m+1
  let f := fun k => if k ≤ i then p k else if k ≤ z then q (k-i-1)
    else if k ≤ z+(j-r) then p (j+z+1-k) else p (k-z+r)
  have line : Line G f (z+(n-r)) := by
    constructor
    · intro k t hk ht eq
      simp only [f] at eq
      split_ifs at eq <;> first
        | (have := l.inj (by omega) (by omega) eq; omega)
        | (have := a.inj (by omega) (by omega) eq; omega)
        | exact (o _ (by omega) ⟨_,by omega,eq⟩).elim
        | exact (o _ (by omega) ⟨_,by omega,eq.symm⟩).elim
    intro k hk
    simp only [f]
    split_ifs <;> try omega
    · exact l.adj _ (by omega)
    · rw [show k+1-i-1=0 by omega,show k=i by omega]
      exact left.symm
    · rw [show k+1-i-1=k-i-1+1 by omega]
      exact a.adj _ (by omega)
    · rw [show k-i-1=m by omega,show j+z+1-(k+1)=j by omega]
      exact right
    · rw [show j+z+1-k=j+z+1-(k+1)+1 by omega]
      exact (l.adj _ (by omega)).symm
    · rw [show j+z+1-k=r+1 by omega,show k+1-z+r=j+1 by omega]
      exact link
    rw [show k+1-z+r=k-z+r+1 by omega]
    exact l.adj _ (by omega)
  have rt : On f (z+(n-r)) w := by
    obtain ⟨k,hk,e⟩ := l.root
    by_cases ki : k ≤ i
    · exact ⟨k,by omega,by simp [f,ki,e]⟩
    have kr : r < k := by_contra fun hn => safe k (by omega) (by omega) e
    by_cases kj : k ≤ j
    · refine ⟨j+z+1-k,by omega,?_⟩
      simp only [f]
      split_ifs <;> try omega
      rw [show j+z+1-(j+z+1-k)=k by omega,e]
    refine ⟨z+(k-r),by omega,?_⟩
    simp only [f]
    split_ifs <;> try omega
    rw [show z+(k-r)-z+r=k by omega,e]
  have := l.longest line rt
  omega

end Wow190

/- Choose w of minimum degree and d of second smallest degree, with ties repeated. Every other
vertex has degree at least d. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : V) : Prop where
  con : G.Connected
  pos : 1 ≤ d
  deg : ∀ x, x ≠ w → d ≤ G.degree x
  cap : ∀ s : Finset V, (G.induce (s : Set V)).Connected → (fringe G s).card + 1 ≤ 2*d

lemma get_data [Nontrivial V] (c : G.Connected) (a : LeafHyp G) : ∃ d w, Data G d w := by
  obtain ⟨w,_,low⟩ := univ.exists_min_image (fun x => G.degree x) univ_nonempty
  obtain ⟨x,hx⟩ := exists_ne w
  obtain ⟨u,h,small⟩ := (univ.erase w).exists_min_image (fun x => G.degree x)
    ⟨x,mem_erase.mpr ⟨hx,mem_univ _⟩⟩
  refine ⟨G.degree u,w,c,(G.degree_pos_iff_exists_adj u).mpr
    (c.preconnected.exists_adj_of_nontrivial u),fun z hz => small z
      (mem_erase.mpr ⟨hz,mem_univ _⟩),?_⟩
  intro t ht
  have hh := boundary_bound c a ht w u (mem_erase.mp h).1.symm
  rwa [max_eq_right (show G.degree w ≤ G.degree u from low u (mem_univ _))] at hh

lemma Data.sat (g : Data G d w) (c : (G.induce (s : Set V)).Connected)
    (h : 2*d ≤ (fringe G s).card + 1) : Peak G s (2*d-1) := by
  refine ⟨c,by have := g.cap _ c; omega,fun t ht => ?_⟩
  have := g.cap _ ht
  omega

omit [DecidableRel G.Adj] in
lemma fr (o : x ∉ s) (h : y ∈ s) (e : G.Adj y x) : x ∈ fringe G s :=
  mem_fringe.mpr ⟨o,_,h,e⟩

omit [DecidableRel G.Adj] in
lemma no_edge (o : x ∉ s ∪ fringe G s) (h : y ∈ s) : ¬G.Adj x y :=
  fun e => o (mem_union_right _ (fr (fun a => o (mem_union_left _ a)) h e.symm))

omit [Fintype V] [DecidableEq V] in
lemma one_con (G : SimpleGraph V) (x : V) : (G.induce (({x} : Finset V) : Set V)).Connected := by
  rw [coe_singleton]
  exact Connected.of_subsingleton

omit [DecidableRel G.Adj] in
lemma join {a : V} (c : (G.induce (s : Set V)).Connected)
    (h : x ∈ s) (e : G.Adj a x) :
    (G.induce ((insert a s : Finset V) : Set V)).Connected := by
  by_cases ha : a ∈ s
  · rwa [insert_eq_of_mem ha]
  exact add_point c (fr ha h e.symm)

def block (p : ℕ → V) (b i : ℕ) := (Icc b i).image p

omit [Fintype V] in
lemma block_mem (a : b ≤ k) (h : k ≤ i) : p k ∈ block p b i :=
  mem_image.mpr ⟨_,mem_Icc.mpr ⟨a,h⟩,rfl⟩

omit [Fintype V] in
lemma block_on (h : i ≤ n) (a : v ∈ block p b i) : On p n v := by
  obtain ⟨k,hk,e⟩ := mem_image.mp a
  exact ⟨_,(mem_Icc.mp hk).2.trans h,e⟩

omit [DecidableRel G.Adj] [Fintype V] in
lemma Long.block_iff (l : Long G w p n) (a : i ≤ n) (h : k ≤ n) :
    p k ∈ block p b i ↔ b ≤ k ∧ k ≤ i := by
  refine ⟨?_,fun e => block_mem e.1 e.2⟩
  intro e
  obtain ⟨j,t,f⟩ := mem_image.mp e
  have e' := mem_Icc.mp t
  rwa [l.inj (e'.2.trans a) h f] at e'

omit [DecidableRel G.Adj] in
lemma Long.block_con (l : Long G w p n) (a : b ≤ i) (h : i ≤ n) :
    (G.induce (block p b i : Set V)).Connected := by
  induction i, a using Nat.le_induction with
  | base =>
    have e : Icc b b = {b} := by ext x; simp only [mem_Icc,mem_singleton]; omega
    rw [block,e,image_singleton]
    exact one_con G (p b)
  | succ k bk ih =>
    have eq : block p b (k+1) = insert (p (k+1)) (block p b k) := by
      have iv : Icc b (k+1) = insert (k+1) (Icc b k) := by
        ext z
        simp only [mem_Icc,mem_insert]
        omega
      rw [block,iv,image_insert,block]
    rw [eq]
    exact join (ih (by omega)) (block_mem bk le_rfl) (l.adj k h).symm

omit [DecidableRel G.Adj] [Fintype V] in
lemma Long.get_touch (_l : Long G w p n) (c : G.Connected) (o : ¬On p n x) :
    ∃ v, ¬On p n v ∧ Touch G p n v := by
  by_contra! no
  obtain ⟨a⟩ := c.preconnected (p 0) x
  have cl : ∀ z ∈ block p 0 n, ∀ u, G.Adj z u → u ∈ block p 0 n := by
    intro z hz u e
    obtain ⟨i,hi,rfl⟩ := block_on le_rfl hz
    have uon : On p n u := by_contra fun h => no u h ⟨i,hi,e.symm⟩
    obtain ⟨k,hk,rfl⟩ := uon
    exact block_mem (by omega) hk
  exact o (block_on le_rfl (along cl a (block_mem le_rfl (Nat.zero_le n))))

omit [Fintype V] in
lemma pair_count {A B F : Finset V} (a : A ⊆ F) (b : B ⊆ F) (h : Disjoint A B) :
    A.card + B.card ≤ F.card := by
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset a b)

omit [Fintype V] in
lemma triple {A B C F : Finset V} (a : A ⊆ F) (b : B ⊆ F) (c : C ⊆ F)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    A.card + B.card + C.card ≤ F.card := by
  rw [← card_union_of_disjoint ab]
  exact pair_count (union_subset a b) c (disjoint_union_left.mpr ⟨ac,bc⟩)

omit [DecidableEq V] in
lemma nb (e : G.Adj x y) : y ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr e
omit [DecidableEq V] in
lemma edge (a : y ∈ G.neighborFinset x) : G.Adj x y := (G.mem_neighborFinset _ _).mp a

lemma Data.subdeg (g : Data G d w) (a : x ≠ w) {t : Finset V}
    (h : ∀ y, G.Adj x y → y ∈ t) : d ≤ t.card :=
  (g.deg x a).trans (by rw [← card_neighborFinset_eq_degree]; exact card_le_card (show G.neighborFinset x ⊆ t from fun z hz => h z (edge hz)))

end Wow190

/- A scene consists of a longest path through w and a vertex v outside it with a neighbour on
it. The cases d at most two use a short connected interval. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

structure Scene (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) (v : V) : Prop
    extends Long G w p n where
  off : ¬ On p n v
  touch : Touch G p n v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.vw (a : Scene G w p n v) : v ≠ w := by
  rintro rfl
  exact a.off a.root

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.diff (a : Scene G w p n v) (h : i ≤ n) : p i ≠ v :=
  fun e => a.off ⟨_,h,e⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.inner (a : Scene G w p n v) (h : i ≤ n) (e : G.Adj v (p i)) :
    0 < i ∧ i < n := by
  have h0 := a.head a.off
  have hn := a.tail a.off
  exact ⟨Nat.pos_of_ne_zero (by rintro rfl; contradiction),
    lt_of_le_of_ne h (by rintro rfl; contradiction)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.len (a : Scene G w p n v) : 2 ≤ n := by
  obtain ⟨k,h,e⟩ := a.touch
  have := a.inner h e
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.ends_ne (a : Scene G w p n v) : ¬G.Adj (p 0) (p n) :=
  a.ends a.off a.touch

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.back (a : Scene G w p n v) : Scene G w (rev p n) n v := by
  obtain ⟨i,h,e⟩ := a.touch
  exact ⟨a.flip,mt rev_on.mp a.off,n-i,by omega,by simpa [rev,Nat.sub_sub_self h] using e⟩

lemma Data.small (g : Data G d w) (a : Scene G w p n v) (yw : p 0 ≠ w) (dd : d ≤ 2) :
    False := by
  obtain ⟨i,hi,vi⟩ := a.touch
  obtain ⟨ip,lt⟩ := a.inner hi vi
  have two : 2 ≤ d := by
    have c := g.cap _ (one_con G (p i))
    have h : 1 < (fringe G {p i}).card := one_lt_card.mpr
      ⟨v,fr (by simp [vi.ne]) (mem_singleton_self _) vi.symm,
       p (i+1),fr (by simp [(a.adj i lt).ne.symm]) (mem_singleton_self _) (a.adj i lt),
       (a.diff lt).symm⟩
    omega
  obtain ⟨j,hj,yj,big⟩ : ∃ j, j ≤ n ∧ G.Adj (p 0) (p j) ∧ 2 ≤ j := by
    by_contra! hn
    have h := g.subdeg yw (t := {p 1}) (by
      intro z e
      obtain ⟨j,hj,rfl⟩ := a.head_on e
      have jp : j ≠ 0 := by rintro rfl; exact e.ne rfl
      have := hn j hj e
      rw [mem_singleton,show j=1 by omega])
    rw [card_singleton] at h
    omega
  have jl : j < n := lt_of_le_of_ne hj (by rintro rfl; exact a.ends_ne yj)
  have lone : ∀ k, k ≤ n → G.Adj v (p k) → k=1 := by
    intro k hk vk
    obtain ⟨kp,kl⟩ := a.inner hk vk
    by_contra kn
    let r := max j k
    have rn : r < n := max_lt jl kl
    let S := block p 2 r
    have h := g.cap _ (a.block_con (b:=2) (i:=r) (by omega) rn.le)
    have vf : v ∈ fringe G S := fr (fun t => a.off (block_on rn.le t))
      (block_mem (by omega) (le_max_right j k)) vk.symm
    have zf : p 0 ∈ fringe G S := fr
      (fun t => by have := (a.block_iff rn.le (Nat.zero_le n)).mp t; omega)
      (block_mem big (le_max_left j k)) yj.symm
    have uf : p 1 ∈ fringe G S := fr
      (fun t => by have := (a.block_iff rn.le (show 1≤n by omega)).mp t; omega)
      (block_mem le_rfl (by omega)) (a.adj 1 (by omega)).symm
    have tf : p (r+1) ∈ fringe G S := fr
      (fun t => by have := (a.block_iff rn.le rn).mp t; omega)
      (block_mem (by omega) le_rfl) (a.adj _ rn)
    have sub : {p 0,p 1,p (r+1),v} ⊆ fringe G S := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨zf,uf,tf,vf⟩
    have count := card_le_card sub
    rw [card_insert_of_notMem (by simp [a.ne (Nat.zero_le n) (show 1≤n by omega) (by omega),
      a.ne (Nat.zero_le n) rn (by omega),a.diff (Nat.zero_le n)]),
      card_insert_of_notMem (by simp [a.ne (show 1≤n by omega) rn (by omega),
        a.diff (show 1≤n by omega)]),
      card_insert_of_notMem (by simp [a.diff rn]),card_singleton] at count
    change _ ≤ (fringe G S).card at count
    change (fringe G S).card + 1 ≤ _ at h
    omega
  rw [lone _ hi vi] at vi
  have h := g.subdeg a.vw (t := {p 1}) (by
    intro z e
    by_cases t : On p n z
    · obtain ⟨k,hk,rfl⟩ := t
      rw [mem_singleton,lone _ hk e]
    exact (a.drop a.off t e yw vi).elim)
  rw [card_singleton] at h
  omega
end Wow190

/- Ports are positions adjacent to v or to one of its neighbours outside the path. Short paths
through v give spacing and nonadjacency by splicing. -/
namespace Wow190
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ}

def Hub (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (v u : V) : Prop :=
  ¬On p n u ∧ (u=v ∨ G.Adj v u)

def Port (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (v : V) (i : ℕ) : Prop :=
  i ≤ n ∧ ∃ u, Hub G p n v u ∧ G.Adj u (p i)

lemma Scene.selfHub (a : Scene G w p n v) : Hub G p n v v := ⟨a.off,Or.inl rfl⟩
lemma Scene.port (a : Scene G w p n v) (h : i ≤ n) (e : G.Adj v (p i)) :
    Port G p n v i := ⟨h,v,a.selfHub,e⟩

lemma Port.lt (h : Port G p n v i) (l : Long G w p n) : i < n := by
  obtain ⟨hi,u,o,e⟩ := h
  exact lt_of_le_of_ne hi (by rintro rfl; exact l.tail o.1 e)

lemma Port.pos (h : Port G p n v i) (l : Long G w p n) : 0 < i := by
  obtain ⟨hi,u,o,e⟩ := h
  exact Nat.pos_of_ne_zero (by rintro rfl; exact l.head o.1 e)

lemma Long.prev (l : Long G w p n) (o : ¬ On p n u)
    (h : i < n) (e : G.Adj u (p i)) : ¬ G.Adj (p 0) (p (i+1)) := by
  intro adj
  apply (l.rotate h adj).head (mt (turn_on h).mp o)
  simpa [turn] using e

lemma Port.noY (h : Port G p n v i) (l : Long G w p n) :
    ¬ G.Adj (p 0) (p (i+1)) := by
  obtain ⟨u,o,e⟩ := h.2
  exact l.prev o.1 (h.lt l) e

lemma Scene.bridge (a : Scene G w p n v) (xv : Hub G p n v x) (yv : Hub G p n v y) :
    ∃ q m, Line G q m ∧ (∀ k, k ≤ m → ¬On p n (q k)) ∧ q 0=x ∧ q m=y := by
  by_cases xy : x=y
  · exact ⟨fun _ => x,0,⟨by intros; omega,by intros; omega⟩,fun _ _ => xv.1,rfl,xy⟩
  by_cases e : G.Adj x y
  · let q := fun i : ℕ => if i=0 then x else y
    refine ⟨q,1,⟨?_,?_⟩,?_,rfl,rfl⟩
    · intro i j hi hj eq
      simp only [q] at eq
      split_ifs at eq <;> first | omega | contradiction | exact (xy eq.symm).elim
    · intro i hi
      rw [show i=0 by omega]
      exact e
    intro i _
    simp only [q]
    split <;> first | exact xv.1 | exact yv.1
  have ex : G.Adj v x := xv.2.resolve_left (by
    rintro rfl
    exact e (yv.2.resolve_left (Ne.symm xy)))
  have ey : G.Adj v y := yv.2.resolve_left (by rintro rfl; exact e ex.symm)
  let q := fun i : ℕ => if i=0 then x else if i=1 then v else y
  refine ⟨q,2,⟨?_,?_⟩,?_,rfl,rfl⟩
  · intro i j hi hj eq
    simp only [q] at eq
    split_ifs at eq <;> first | omega | exact (ex.ne eq).elim | exact (ex.ne eq.symm).elim | exact (ey.ne eq).elim | exact (ey.ne eq.symm).elim | exact (xy eq).elim | exact (xy eq.symm).elim
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ex.symm
    exact ey
  intro i _
  simp only [q]
  split_ifs <;> first | exact xv.1 | exact a.off | exact yv.1

lemma Scene.apart (a : Scene G w p n v) (hi : Port G p n v i)
    (hj : Port G p n v j) (ij : i < j) : ¬G.Adj (p (i+1)) (p (j+1)) := by
  intro e
  obtain ⟨x,hx,xi⟩ := hi.2
  obtain ⟨y,hy,yj⟩ := hj.2
  obtain ⟨q,m,h,o,eq,eq'⟩ := a.bridge hx hy
  have := a.splice h o le_rfl ij (hj.lt a.toLong) (eq.symm ▸ xi) (eq'.symm ▸ yj) e
    (by intros; omega)
  omega

lemma Scene.space (a : Scene G w p n v) (hi : Port G p n v i)
    (hj : Port G p n v j) (ij : i < j) : i+2 ≤ j := by
  have h := a.apart hi hj ij
  have jn := hj.lt a.toLong
  by_contra hn
  exact h (by rw [show i+1=j by omega]; exact a.adj _ jn)

lemma Scene.equalHub (a : Scene G w p n v) (jn : j < n) (ij : i+2=j)
    (nw : p (i+1) ≠ w) (hx : Hub G p n v x) (hy : Hub G p n v y)
    (xi : G.Adj x (p i)) (yj : G.Adj y (p j)) : x = y := by
  obtain ⟨q,m,h,o,eq,eq'⟩ := a.bridge hx hy
  have z := a.splice (i:=i) (r:=i+1) h o (by omega) (by omega) jn
    (eq.symm ▸ xi) (eq'.symm ▸ yj) (by rw [show i+1+1=j by omega]; exact a.adj _ jn)
    (fun k _ _ => by rw [show k=i+1 by omega]; exact nw)
  rw [show m=0 by omega] at eq'
  exact eq.symm.trans eq'

end Wow190

/- Assume v and the initial endpoint have no common neighbour. The interval between the last
endpoint neighbour and the first port gives a centre with saturated boundary. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

structure Far (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) (v : V) : Prop
    extends Scene G w p n v where
  yw : p 0 ≠ w
  far : ∀ z, G.Adj v z → ¬G.Adj (p 0) z

structure Band (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (v : V) (b i : ℕ) : Prop where
  bi : b ≤ i
  port : Port G p n v i
  start : G.Adj (p 0) (p b)
  free : ∀ k, b ≤ k → k < i → ¬Port G p n v k
  last : ∀ k, b < k → k ≤ i → ¬ G.Adj (p 0) (p k)

omit [Fintype V] [DecidableEq V] in
lemma Scene.first (a : Scene G w p n v) :
    ∃ b i, Band G p n v b i ∧ ∀ k, Port G p n v k → i ≤ k := by
  classical
  obtain ⟨j,h,e⟩ := a.touch
  have ex : ∃ i, Port G p n v i := ⟨_,a.port h e⟩
  let i := Nat.find ex
  have hi : Port G p n v i := Nat.find_spec ex
  have low : ∀ k, Port G p n v k → i ≤ k := fun _ hk => Nat.find_min' ex hk
  let A := (range (i+1)).filter fun k => G.Adj (p 0) (p k)
  have ip := hi.pos a.toLong
  have ad : 1 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),a.adj 0 (by have := a.len; omega)⟩
  obtain ⟨b,hb,hmax⟩ := A.exists_max_image id ⟨_,ad⟩
  obtain ⟨r,s⟩ := mem_filter.mp hb
  refine ⟨b,i,⟨Nat.le_of_lt_succ (mem_range.mp r),hi,s,fun k _ h t => (not_le.mpr h) (low k t),?_⟩,low⟩
  intro k h ki e
  exact (not_le.mpr h) (hmax k (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Band.bp (z : Band G p n v b i) : 0 < b :=
  Nat.pos_of_ne_zero fun e => z.start.ne (congrArg p e.symm)

structure Span (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (p : ℕ → V)
    (n : ℕ) (v : V) (b i : ℕ) (s : Finset V) : Prop extends Band G p n v b i where
  pk : Peak G s (2*d-1)
  mv : v ∈ s
  my : p 0 ∈ s
  ma : p (i+1) ∈ fringe G s
  dv : G.degree v = d
  leaves : ∀ z ∈ fringe G s, z = p (i+1) ∨ G.Adj v z ∨ G.Adj (p 0) z
  row : ∀ k, k ≤ n → (p k ∈ s ↔ k=0 ∨ b ≤ k ∧ k ≤ i)
  extra : ∀ z ∈ s, ¬ On p n z → z ≠ v → ¬G.Adj v (p i) ∧ G.Adj z (p i)
  single : ∀ x ∈ s, G.Adj v x → ∀ y ∈ s, G.Adj v y → x=y

lemma Far.saturated (a : Far G w p n v) (g : Data G d w)
    (con : (G.induce (s : Set V)).Connected) (mv : v ∈ s) (my : p 0 ∈ s)
    (xv : G.Adj v x) (yy : G.Adj (p 0) y)
    (uv : ∀ z ∈ s, G.Adj v z → z=x) (uy : ∀ z ∈ s, G.Adj (p 0) z → z=y)
    (ma : u ∈ fringe G s) (av : ¬G.Adj v u) (ay : ¬G.Adj (p 0) u) :
    Peak G s (2*d-1) ∧ G.degree v = d ∧
      ∀ z ∈ fringe G s, z=u ∨ G.Adj v z ∨ G.Adj (p 0) z := by
  let A := (G.neighborFinset v).erase x
  let B := (G.neighborFinset (p 0)).erase y
  have ab : Disjoint A B := disjoint_left.mpr fun z h k =>
    a.far z (edge (mem_of_mem_erase h)) (edge (mem_of_mem_erase k))
  have sub : insert u (A ∪ B) ⊆ fringe G s := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ ma
    rcases mem_union.mp h with k|k
    · obtain ⟨ne,t⟩ := mem_erase.mp k
      exact fr (fun m => ne (uv z m (edge t))) mv (edge t)
    obtain ⟨ne,t⟩ := mem_erase.mp k
    exact fr (fun m => ne (uy z m (edge t))) my (edge t)
  have size : (insert u (A ∪ B)).card = A.card + B.card + 1 := by
    rw [card_insert_of_notMem,card_union_of_disjoint ab]
    exact fun h => (mem_union.mp h).elim (fun z => av (edge (mem_of_mem_erase z)))
      (fun z => ay (edge (mem_of_mem_erase z)))
  have sa : A.card + 1 = G.degree v :=
    (card_erase_add_one (nb xv)).trans (card_neighborFinset_eq_degree ..)
  have sb : B.card + 1 = G.degree (p 0) :=
    (card_erase_add_one (nb yy)).trans (card_neighborFinset_eq_degree ..)
  have da := g.deg v a.vw
  have db := g.deg _ a.yw
  have h := card_le_card sub
  have c := g.cap _ con
  refine ⟨g.sat con (by omega),by omega,?_⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  intro z hz
  rw [← eq] at hz
  rcases mem_insert.mp hz with t|t
  · exact Or.inl t
  exact Or.inr ((mem_union.mp t).imp (fun k => edge (mem_of_mem_erase k))
    (fun k => edge (mem_of_mem_erase k)))

lemma Far.span (a : Far G w p n v) (g : Data G d w) (z : Band G p n v b i) :
    ∃ s, Span G d p n v b i s := by
  have hi := z.port.lt a.toLong
  have bp := z.bp
  have bi := z.bi
  obtain ⟨t,ht,ti,alt⟩ : ∃ t, Hub G p n v t ∧ G.Adj t (p i) ∧
      (t=v ∨ ¬G.Adj v (p i)) := by
    by_cases e : G.Adj v (p i)
    · exact ⟨v,a.selfHub,e,Or.inl rfl⟩
    obtain ⟨t,ht,ti⟩ := z.port.2
    exact ⟨_,ht,ti,Or.inr e⟩
  let R := insert (p 0) (block p b i)
  let S := insert v (insert t R)
  have ro : ∀ x ∈ R, On p n x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact a.mem (Nat.zero_le n)
    exact block_on hi.le h
  have yt : p 0 ∈ R := mem_insert_self ..
  have it : p i ∈ R := mem_insert_of_mem (block_mem bi le_rfl)
  have con : (G.induce (S : Set V)).Connected := by
    have cr : (G.induce (R : Set V)).Connected :=
      join (a.block_con bi hi.le) (block_mem le_rfl bi) z.start
    have ct := join cr it ti
    rcases ht.2 with eq|e
    · unfold S
      rw [← eq, insert_idem]
      exact ct
    exact join ct (mem_insert_self ..) e
  have row : ∀ k, k ≤ n → (p k ∈ S ↔ k=0 ∨ b ≤ k ∧ k ≤ i) := by
    intro k hk
    have eq : p k = p 0 ↔ k=0 := ⟨a.inj hk (by omega),fun h => congrArg p h⟩
    have pt : p k ≠ t := fun h => ht.1 ⟨_,hk,h⟩
    simp only [S,R,mem_insert,a.diff hk,pt,eq,a.block_iff hi.le hk,false_or]
  have extra : ∀ u ∈ S, ¬On p n u → u ≠ v → ¬G.Adj v (p i) ∧ G.Adj u (p i) := by
    intro u hu off ne
    have eq := (mem_insert.mp ((mem_insert.mp hu).resolve_left ne)).resolve_right (off ∘ ro u)
    subst u
    exact ⟨alt.resolve_left ne,ti⟩
  have uy : ∀ u ∈ S, G.Adj (p 0) u → u=p b := by
    intro u h e
    obtain ⟨k,hk,rfl⟩ := a.head_on e
    rcases (row k hk).mp h with rfl|⟨bk,ki⟩
    · exact (e.ne rfl).elim
    exact congrArg p (le_antisymm (le_of_not_gt (fun gt => z.last _ gt ki e)) bk)
  obtain ⟨x,xv,uv⟩ : ∃ x, G.Adj v x ∧ ∀ u ∈ S, G.Adj v u → u=x := by
    have on : ∀ u ∈ R, G.Adj v u → u=p i := by
      intro u h e
      obtain ⟨k,hk,rfl⟩ := ro u h
      rcases (row k hk).mp (mem_insert_of_mem (mem_insert_of_mem h)) with rfl|⟨bk,ki⟩
      · exact (a.head a.off e).elim
      exact congrArg p (le_antisymm ki (le_of_not_gt fun lt => z.free _ bk lt (a.port hk e)))
    by_cases tv : t=v
    · subst t
      refine ⟨_,ti,fun u h e => on u ?_ e⟩
      exact (mem_insert.mp ((mem_insert.mp h).resolve_left e.ne.symm)).resolve_left e.ne.symm
    refine ⟨_,ht.2.resolve_left tv,fun u h e => ?_⟩
    rcases mem_insert.mp ((mem_insert.mp h).resolve_left e.ne.symm) with eq|m
    · exact eq
    exact ((alt.resolve_left tv) ((on u m e) ▸ e)).elim
  have mv : v ∈ S := mem_insert_self ..
  have my : p 0 ∈ S := mem_insert_of_mem (mem_insert_of_mem yt)
  have ma : p (i+1) ∈ fringe G S := fr (by rw [row _ hi]; omega)
    (mem_insert_of_mem (mem_insert_of_mem it)) (a.adj _ hi)
  have av : ¬G.Adj v (p (i+1)) := fun e => by
    have := a.space z.port (a.port hi e) (by omega)
    omega
  obtain ⟨pk,dv,leaves⟩ := a.saturated g con mv my xv z.start uv uy ma av (z.port.noY a.toLong)
  exact ⟨S,z,pk,mv,my,ma,dv,leaves,row,extra,
    fun u h e r m f => (uv _ h e).trans (uv _ m f).symm⟩
end Wow190

/- Rotate the other endpoint while keeping the first one fixed. Saturation forces every such
terminal vertex to equal w, which must therefore have degree one. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

lemma Span.ins (h : Span G d p n v b i s) (ki : k ≤ i) (bk : b ≤ k) :
    p k ∈ s := (h.row _ (ki.trans h.port.1)).mpr (Or.inr ⟨bk,ki⟩)

lemma Span.hide (h : Span G d p n v b i s) (kn : k ≤ n) (ik : i+1 < k)
    (vy : ¬G.Adj v (p k)) (yy : ¬G.Adj (p 0) (p k)) (a : Long G w p n) :
    p k ∉ s ∪ fringe G s := by
  intro t
  rcases mem_union.mp t with t|t
  · have := (h.row _ kn).mp t
    omega
  rcases h.leaves _ t with e|e|e
  · have := a.inj kn (by omega) e
    omega
  · exact vy e
  exact yy e

lemma Span.next (h : Span G d p n v b i s) (kn : k < n) (o : p k ∉ s)
    (vy : ¬G.Adj v (p (k+1))) (yy : ¬G.Adj (p 0) (p (k+1))) (a : Long G w p n) :
    p (k+1) ∉ s ∪ fringe G s := by
  have ko := mt (h.row k kn.le).mpr o
  have kb : k+1 ≠ b := fun e => yy (by rw [e]; exact h.start)
  have bi := h.bi
  intro t
  rcases mem_union.mp t with t|t
  · have := (h.row _ kn).mp t
    omega
  rcases h.leaves _ t with e|e|e
  · have := a.inj kn (h.port.lt a) e
    omega
  · exact vy e
  exact yy e

lemma Far.tail_eq (a : Far G w p n v) (g : Data G d w) (dd : 3 ≤ d) : p n = w := by
  obtain ⟨b,i,z,low⟩ := a.first
  obtain ⟨s,h⟩ := a.span g z
  have il := z.port.lt a.toLong
  by_contra xw
  have ix : i+1 < n := by
    by_contra hn
    obtain ⟨j,hj,vj⟩ := a.touch
    have eq : ∀ k, k ≤ n → G.Adj v (p k) → k=i := by
      intro k hk vk
      have := low _ (a.port hk vk)
      have := (a.inner hk vk).2
      omega
    rw [eq _ hj vj] at vj
    have sub := g.subdeg a.vw (t:={p i}) (by
      intro u e
      by_cases on : On p n u
      · obtain ⟨k,hk,rfl⟩ := on
        rw [mem_singleton,eq _ hk e]
      apply False.elim
      apply a.flip.drop (mt rev_on.mp a.off) (mt rev_on.mp on) e
      · simpa [rev] using xw
      simpa [rev,show n-1=i by omega] using vj)
    rw [card_singleton] at sub
    omega
  have out := h.hide le_rfl ix (a.tail a.off) a.ends_ne a.toLong
  have each : ∀ u ∈ G.neighborFinset (p n) ∩ fringe G s, u=p (n-1) := by
    intro u hu
    obtain ⟨e,f⟩ := mem_inter.mp hu
    obtain ⟨k,hk,rfl⟩ := a.tail_on (edge e)
    have xk := edge e
    have kl := lt_of_le_of_ne hk (by rintro rfl; exact xk.ne rfl)
    obtain ⟨q,l,same,y,x⟩ := a.roll hk xk
    have oq := mt (same v).mp a.off
    have t : Touch G q n v := by
      obtain ⟨j,hj,vj⟩ := a.touch
      obtain ⟨r,hr,e⟩ := (same _).mpr (a.mem hj)
      exact ⟨_,hr,by rw [e]; exact vj⟩
    have vy := l.tail oq
    have yy := l.ends oq t
    rw [x] at vy
    rw [x,y] at yy
    have ko := h.next kl (mem_fringe.mp f).1 vy yy a.toLong
    have eq := a.inj le_rfl kl (h.pk.unique f out ko xk.symm (a.adj _ kl))
    exact congrArg p (by omega)
  have small : (G.neighborFinset (p n) ∩ fringe G s).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy => (each _ hx).trans (each _ hy).symm
  have dl := dd.trans (g.deg _ xw)
  have := h.pk.many g.con out dl
  omega

lemma Far.leaf (a : Far G w p n v) (g : Data G d w) (dd : 3 ≤ d) :
    ∀ x, G.Adj (p n) x → x=p (n-1) := by
  intro x e
  obtain ⟨k,hk,rfl⟩ := a.tail_on e
  obtain ⟨q,l,same,y,x⟩ := a.roll hk e
  have t : Touch G q n v := by
    obtain ⟨j,hj,vj⟩ := a.touch
    obtain ⟨r,hr,e⟩ := (same _).mpr (a.mem hj)
    exact ⟨_,hr,by rw [e]; exact vj⟩
  have f : Far G w q n v := ⟨⟨l,mt (same v).mp a.off,t⟩,by rw [y]; exact a.yw,
    by rw [y]; exact a.far⟩
  have kl : k < n := lt_of_le_of_ne hk (by rintro rfl; exact e.ne rfl)
  have eq := a.inj kl le_rfl (x.symm.trans ((f.tail_eq g dd).trans (a.tail_eq g dd).symm))
  exact congrArg p (by omega)

structure Remote (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) (v : V) : Prop
    extends Far G w p n v where
  last_eq : p n = w
  leaf : ∀ x, G.Adj w x → x=p (n-1)

lemma Far.remote (a : Far G w p n v) (g : Data G d w) (dd : 3 ≤ d) : Remote G w p n v :=
  ⟨a,a.tail_eq g dd,fun x h => a.leaf g dd x (by rw [a.tail_eq g dd]; exact h)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Remote.high (a : Remote G w p n v) (kn : k < n) : p k ≠ w :=
  (a.last_eq ▸ a.ne kn.le le_rfl kn.ne : p k ≠ w)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Remote.low (a : Remote G w p n v) (o : ¬On p n x) : x ≠ w :=
  fun e => o (e.symm ▸ a.root)

lemma Remote.noW (a : Remote G w p n v) (h : Span G d p n v b i s) : w ∉ s := by
  have := h.port.lt a.toLong
  rw [← a.last_eq,h.row n le_rfl]
  omega

end Wow190

/- A saturated boundary has room for at most two distant vertices other than w. When two occur,
even one unused boundary point gives a strong obstruction. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

lemma Peak.alone (h : Peak G s (2*d-1)) (g : Data G d w) (dd : 3 ≤ d)
    (xo : x ∉ s ∪ fringe G s) (xw : x ≠ w)
    (yo : y ∉ s ∪ fringe G s) (uo : u ∉ s ∪ fringe G s)
    (xy : G.Adj x y) (xu : G.Adj x u) : y = u := by
  have dl := dd.trans (g.deg _ xw)
  have m := h.many g.con xo dl
  obtain ⟨t,hm⟩ := card_pos.mp (show 0 < (G.neighborFinset x ∩ fringe G s).card by omega)
  obtain ⟨e,f⟩ := mem_inter.mp hm
  obtain ⟨p,eq⟩ := h.step f (edge e).symm xo
  have sub : ∀ z, z ∉ s ∪ fringe G s → G.Adj x z →
      z ∉ insert t s ∪ fringe G (insert t s) := by
    intro z o xz
    rw [eq]
    have a := not_or.mp (mt mem_union.mpr o)
    simp [a.1,a.2,xz.ne.symm,show z ≠ t from fun h => a.2 (h.symm ▸ f)]
  exact p.unique (by rw [eq]; exact mem_insert_self ..) (sub _ yo xy) (sub _ uo xu) xy xu

lemma Peak.only (h : Peak G s (2*d-1)) (g : Data G d w) (dd : 3 ≤ d)
    (xo : x ∉ s ∪ fringe G s) (xw : x ≠ w)
    (yo : y ∉ s ∪ fringe G s) (yw : y ≠ w) (ne : x ≠ y)
    (uo : u ∉ s ∪ fringe G s) : u=x ∨ u=y ∨ u=w := by
  by_contra! hn
  have t := h.at_most_two g.con dd w g.deg
  exact (not_lt.mpr t) (two_lt_card.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,xw,xo⟩,y,mem_filter.mpr ⟨mem_univ _,yw,yo⟩,
      u,mem_filter.mpr ⟨mem_univ _,hn.2.2,uo⟩,ne,hn.1.symm,hn.2.1.symm⟩)

lemma Peak.full (_h : Peak G s (2*d-1)) (g : Data G d w)
    (xo : x ∉ s ∪ fringe G s) (xw : x ≠ w)
    (none : ∀ z, z ∉ s ∪ fringe G s → ¬G.Adj x z) :
    d ≤ (G.neighborFinset x ∩ fringe G s).card := by
  apply g.subdeg xw
  intro z e
  refine mem_inter.mpr ⟨nb e,?_⟩
  by_contra zf
  exact none _ (fun h => (mem_union.mp h).elim (fun a => no_edge xo a e) zf) e

lemma Peak.disjoint_pair (h : Peak G s (2*d-1)) (g : Data G d w) (dd : 3 ≤ d)
    (xo : x ∉ s ∪ fringe G s) (xw : x ≠ w)
    (yo : y ∉ s ∪ fringe G s) (yw : y ≠ w) (ne : x ≠ y)
    (wf : w ∈ fringe G s) (no : ¬G.Adj x y) : False := by
  have only := fun {z} (zo : z ∉ s ∪ fringe G s) => h.only g dd xo xw yo yw ne zo
  have a := h.full g xo xw (by
    intro z o e
    rcases only o with rfl|rfl|rfl
    · exact e.ne rfl
    · contradiction
    exact o (mem_union_right _ wf))
  have b := h.full g yo yw (by
    intro z o e
    rcases only o with rfl|rfl|rfl
    · exact no e.symm
    · exact e.ne rfl
    exact o (mem_union_right _ wf))
  have c := pair_count inter_subset_right inter_subset_right (h.separate xo yo ne)
  rw [h.size] at c
  omega

lemma Peak.spare (h : Peak G s (2*d-1)) (g : Data G d w) (dd : 3 ≤ d)
    (xo : x ∉ s ∪ fringe G s) (xw : x ≠ w)
    (yo : y ∉ s ∪ fringe G s) (yw : y ≠ w) (ne : x ≠ y)
    (wc : w ∉ s) (leaf : ∀ z, G.Adj w z → z=u)
    {f : V} (hf : f ∈ fringe G s) (fw : f ≠ w)
    (xf : ¬G.Adj x f) (yf : ¬G.Adj y f) (wf : ¬G.Adj w f) : False := by
  let X := G.neighborFinset x ∩ fringe G s
  let Y := G.neighborFinset y ∩ fringe G s
  have hx : d ≤ X.card + 1 := (g.deg _ xw).trans (h.many g.con xo (dd.trans (g.deg _ xw)))
  have hy : d ≤ Y.card + 1 := (g.deg _ yw).trans (h.many g.con yo (dd.trans (g.deg _ yw)))
  have sub : X ∪ Y ⊆ (fringe G s).erase f := by
    intro z hz
    rcases mem_union.mp hz with t|t
    · exact mem_erase.mpr ⟨by rintro rfl; exact xf (edge (mem_inter.mp t).1),(mem_inter.mp t).2⟩
    exact mem_erase.mpr ⟨by rintro rfl; exact yf (edge (mem_inter.mp t).1),(mem_inter.mp t).2⟩
  have e : (X ∪ Y).card = X.card + Y.card := card_union_of_disjoint (h.separate xo yo ne)
  have c := card_le_card sub
  have r := card_erase_add_one hf
  rw [h.size] at r
  have eq := eq_of_subset_of_card_le sub (by omega)
  have cover : ∀ z ∈ fringe G s, z ≠ f → G.Adj z x ∨ G.Adj z y := by
    intro z hz zf
    have hz' : z ∈ X ∪ Y := eq.symm ▸ mem_erase.mpr ⟨zf,hz⟩
    exact (mem_union.mp hz').imp (fun t => (edge (mem_inter.mp t).1).symm)
      (fun t => (edge (mem_inter.mp t).1).symm)
  have wo : w ∉ s ∪ fringe G s := by
    intro wm
    have wm' := (mem_union.mp wm).resolve_left wc
    obtain ⟨_,z,zc,zw⟩ := mem_fringe.mp wm'
    rcases cover w wm' fw.symm with wx|wy
    · exact xo (mem_union_left _ (by rw [(leaf _ wx).trans (leaf _ zw.symm).symm]; exact zc))
    exact yo (mem_union_left _ (by rw [(leaf _ wy).trans (leaf _ zw.symm).symm]; exact zc))
  have all := fun {z} (zo : z ∉ s ∪ fringe G s) => h.only g dd xo xw yo yw ne zo
  have ex : ∃ z, z ∉ s ∪ fringe G s ∧ G.Adj x z := by
    by_contra! none
    have H : d ≤ X.card := h.full g xo xw none
    omega
  have ey : ∃ z, z ∉ s ∪ fringe G s ∧ G.Adj y z := by
    by_contra! none
    have H : d ≤ Y.card := h.full g yo yw none
    omega
  have wn : G.Adj w x ∨ G.Adj w y := by
    let : Nontrivial V := ⟨⟨x,y,ne⟩⟩
    obtain ⟨z,wz⟩ := g.con.preconnected.exists_adj_of_nontrivial w
    have zo : z ∉ s ∪ fringe G s := by
      intro zm
      rcases mem_union.mp zm with zc|zf
      · exact no_edge wo zc wz
      rcases cover z zf (by rintro rfl; contradiction) with zx|zy
      · exact xw (h.unique zf xo wo zx wz.symm)
      exact yw (h.unique zf yo wo zy wz.symm)
    rcases all zo with rfl|rfl|rfl
    · exact Or.inl wz
    · exact Or.inr wz
    exact (wz.ne rfl).elim
  obtain ⟨r',or',xr⟩ := ex
  obtain ⟨t,ot,yt⟩ := ey
  rcases wn with wx|wy
  · rcases all ot with rfl|rfl|rfl
    · exact yw (h.alone g dd xo xw yo wo yt.symm wx.symm)
    · exact yt.ne rfl
    exact ne ((leaf _ wx).trans (leaf _ yt.symm).symm)
  rcases all or' with rfl|rfl|rfl
  · exact xr.ne rfl
  · exact xw (h.alone g dd yo yw xo wo xr.symm wy.symm)
  exact ne ((leaf _ xr.symm).trans (leaf _ wy).symm)
end Wow190

/- Use a second saturated centre when the last port immediately precedes w. This rules out
three or more ports. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.after (a : Scene G w p n v) (hi : Port G p n v i) :
    ¬Port G p n v (i+1) := by
  intro f
  have := a.space hi f (by omega)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.noV (a : Scene G w p n v) (hi : Port G p n v i) :
    ¬G.Adj v (p (i+1)) := fun e => a.after hi (a.port (hi.lt a.toLong) e)

lemma Scene.later (a : Scene G w p n v) (h : Span G d p n v b i s)
    (hj : Port G p n v j) (ij : i < j) : p (j+1) ∉ s ∪ fringe G s :=
  h.hide (hj.lt a.toLong) (by omega) (a.noV hj) (hj.noY a.toLong) a.toLong

lemma Remote.final_span (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (hj : Port G p n v j) (ij : i+3 ≤ j) (jn : j+1=n) :
    ∃ b' s', Span G d p n v b' j s' ∧ j ≤ b'+1 ∧ w ∈ fringe G s' := by
  have nj : j < n := hj.lt a.toLong
  have no : ¬Port G p n v (j-1) := fun e => by
    have := a.space e hj (by omega)
    omega
  have ex : ∃ b', Band G p n v b' j ∧ j ≤ b'+1 := by
    by_cases y : G.Adj (p 0) (p j)
    · exact ⟨j,⟨le_rfl,hj,y,by intros; omega,by intros; omega⟩,by omega⟩
    have prev : G.Adj (p 0) (p (j-1)) := by
      by_contra yp
      have out := h.hide (k:=j-1) (by omega) (by omega)
        (fun e => no (a.port (by omega) e)) yp a.toLong
      have out' := a.later h hj (by omega)
      have ne := a.ne (i:=j-1) (by omega) nj (by omega)
      have e : G.Adj (p j) (p (j-1)) := by
        simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using (a.adj (j-1) (by omega)).symm
      by_cases jf : p j ∈ fringe G s
      · exact ne (h.pk.unique jf out out' e (a.adj _ nj))
      have jo : p j ∉ s ∪ fringe G s := by rw [mem_union,h.row _ nj.le]; exact not_or.mpr ⟨by omega,jf⟩
      exact ne (h.pk.alone g dd jo (a.high nj) out out' e (a.adj _ nj))
    refine ⟨j-1,⟨by omega,hj,prev,?_,?_⟩,by omega⟩
    · intro k _ _
      rw [show k=j-1 by omega]
      exact no
    intro k _ _
    rw [show k=j by omega]
    exact y
  obtain ⟨t,z,sz⟩ := ex
  obtain ⟨r,hr⟩ := a.span g z
  exact ⟨_,_,hr,sz,by rw [← a.last_eq,← jn]; exact hr.ma⟩

lemma Scene.earlier (a : Scene G w p n v) (h : Span G d p n v b j s)
    (bj : j ≤ b+1) (hi : Port G p n v i) (ij : i < j) :
    p (i+1) ∉ s ∪ fringe G s := by
  have gap := a.space hi h.port ij
  have ny := hi.noY a.toLong
  have ne : i+1 ≠ b := by intro e; apply ny; rw [e]; exact h.start
  intro m
  rcases mem_union.mp m with c|c
  · have := (h.row _ (hi.lt a.toLong)).mp c
    omega
  rcases h.leaves _ c with e|e|e
  · have := a.inj (hi.lt a.toLong) (h.port.lt a.toLong) e
    omega
  · exact a.noV hi e
  exact ny e

lemma Remote.few (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (hj : Port G p n v j) (hk : Port G p n v k)
    (ij : i < j) (jk : j < k) : False := by
  have gi := a.space h.port hj ij
  have gj := a.space hj hk jk
  have kn := hk.lt a.toLong
  have jn := hj.lt a.toLong
  have hi := h.port.lt a.toLong
  have ne := a.ne jn kn (by omega)
  by_cases nw : k+1=n
  · obtain ⟨b',s',r,bk,wf⟩ := a.final_span g dd h hk (by omega) nw
    exact r.pk.disjoint_pair g dd (a.earlier r bk h.port (by omega)) (a.high (by omega))
      (a.earlier r bk hj jk) (a.high (by omega)) (a.ne hi jn (by omega)) wf
        (a.apart h.port hj ij)
  apply h.pk.spare g dd (a.later h hj ij) (a.high (by omega))
    (a.later h hk (by omega)) (a.high (by omega)) ne (a.noW h) a.leaf h.ma
    (a.high (by omega)) (fun e => a.apart h.port hj ij e.symm)
    (fun e => a.apart h.port hk (by omega) e.symm)
  intro e
  have := a.inj hi (Nat.sub_le n 1) (a.leaf _ e)
  omega

lemma Remote.outside (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (allowed : ∀ k, Port G p n v k → k=i ∨ k=j) :
    ∃ u, ¬On p n u ∧ G.Adj v u := by
  by_contra! no
  have sub := g.subdeg a.vw (t:={p i,p j}) (by
    intro z e
    have on : On p n z := by_contra fun o => no z o e
    obtain ⟨k,hk,rfl⟩ := on
    rcases allowed _ (a.port hk e) with rfl|rfl <;> simp)
  have := card_insert_le (p i) {p j}
  rw [card_singleton] at this
  omega

lemma Remote.free_hub (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (allowed : ∀ r, Port G p n v r → r=i ∨ r=j) :
    ∃ u, ¬On p n u ∧ G.Adj v u ∧ u ∈ fringe G s := by
  obtain ⟨t,ot,vt⟩ := a.outside g dd allowed
  by_contra! no
  have all : ∀ z, ¬On p n z → G.Adj v z → z ∈ s := by
    intro z o e
    by_contra k
    exact no z o e (fr k h.mv e)
  have mt' := all t ot vt
  have noti := (h.extra t mt' ot vt.ne.symm).1
  have sub := g.subdeg a.vw (t:={t,p j}) (by
    intro z e
    by_cases on : On p n z
    · obtain ⟨k,hk,rfl⟩ := on
      rcases allowed _ (a.port hk e) with eq | eq
      · exact (noti (eq ▸ e)).elim
      exact mem_insert_of_mem (mem_singleton.mpr (congrArg p eq))
    exact mem_insert.mpr (Or.inl (h.single _ (all z on e) e _ mt' vt)))
  have := card_insert_le t {p j}
  rw [card_singleton] at this
  omega
end Wow190

/- Two ports. Treat a gap of two separately because its intermediate vertex can be replaced
without lengthening the path. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

lemma Remote.spare_hub (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (allowed : ∀ r, Port G p n v r → r=i ∨ r=j)
    {t : ℕ} (ko : p k ∉ s ∪ fringe G s) (kn : k < n) (nk : ¬Port G p n v k)
    (to' : p t ∉ s ∪ fringe G s) (tn : t < n) (nt : ¬Port G p n v t)
    (ne : k ≠ t) : False := by
  obtain ⟨u,ou,vu,uf⟩ := a.free_hub g dd h allowed
  have hub : Hub G p n v u := ⟨ou,Or.inr vu⟩
  apply h.pk.spare g dd ko (a.high kn) to' (a.high tn) (a.ne kn.le tn.le ne)
    (a.noW h) a.leaf uf (a.low ou) (fun e => nk ⟨kn.le,u,hub,e.symm⟩)
    (fun e => nt ⟨tn.le,u,hub,e.symm⟩)
  intro wu
  exact ou ⟨n-1,by omega,(a.leaf _ wu).symm⟩

lemma Remote.wide (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (hj : Port G p n v j) (ij : i+3 ≤ j)
    (allowed : ∀ r, Port G p n v r → r=i ∨ r=j) : False := by
  have jn := hj.lt a.toLong
  have hi := h.port.lt a.toLong
  have no : ¬Port G p n v (i+2) := fun e => by have := allowed _ e; omega
  have noV : ¬G.Adj v (p (i+2)) := fun e => no (a.port (by omega) e)
  have noY : ¬G.Adj (p 0) (p (i+2)) := by
    intro e
    obtain ⟨t,ht,ti⟩ := h.port.2
    obtain ⟨u,ou,tu⟩ : ∃ u, ¬On p n u ∧ G.Adj t u := by
      rcases ht.2 with rfl|vt
      · exact a.outside g dd allowed
      exact ⟨_,a.off,vt.symm⟩
    have i2 : i+2 ≤ n := by omega
    apply (a.rotate i2 e).drop (mt (turn_on i2).mp ht.1) (mt (turn_on i2).mp ou) tu
    · simpa [turn] using a.high (k:=i+1) (by omega)
    simpa [turn] using ti
  by_cases endp : j+1=n
  · obtain ⟨b',s',r,bj,wf⟩ := a.final_span g dd h hj ij endp
    have out : p (i+2) ∉ s' ∪ fringe G s' := by
      intro m
      rcases mem_union.mp m with m|m
      · have := (r.row _ (by omega)).mp m
        have ne : i+2 ≠ b' := by intro e; apply noY; rw [e]; exact r.start
        omega
      rcases r.leaves _ m with e|e|e
      · have := a.inj (by omega) jn e
        omega
      · contradiction
      contradiction
    exact a.spare_hub g dd r (j:=i) (fun k hk => (allowed _ hk).symm)
      (a.earlier r bj h.port (by omega)) (by omega) (a.after h.port)
      out (by omega) no (by omega)
  exact a.spare_hub g dd h allowed (h.hide (by omega) (by omega) noV noY a.toLong)
    (by omega) no (a.later h hj (by omega)) (by omega) (a.after hj) (by omega)

lemma Remote.diff_count (a : Remote G w p n v) (g : Data G d w)
    (h : Span G d p n v b i s) (ou : ¬On p n u) :
    (G.neighborFinset v \ G.neighborFinset u).card ≤
    (G.neighborFinset u \ G.neighborFinset v).card := by
  have p1 := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset u)
  have p2 := card_sdiff_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [card_neighborFinset_eq_degree,h.dv,inter_comm] at p1
  rw [card_neighborFinset_eq_degree] at p2
  have := g.deg _ (a.low ou)
  omega

lemma Span.off_hidden (h : Span G d p n v b i s) (a : Scene G w p n v) (o : ¬On p n x)
    (_xv : x ≠ v) (vx : ¬G.Adj v x) (xs : x ∉ s) :
    x ∉ s ∪ fringe G s := by
  intro t
  rcases h.leaves _ ((mem_union.mp t).resolve_left xs) with e|e|e
  · exact o ⟨_,h.port.lt a.toLong,e.symm⟩
  · contradiction
  exact o (a.head_on e)

lemma Remote.close (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (hj : Port G p n v j) (ij : i+2=j)
    (allowed : ∀ r, Port G p n v r → r=i ∨ r=j) : False := by
  have nj := hj.lt a.toLong
  have ni := h.port.lt a.toLong
  have same := fun {x y} (hx : Hub G p n v x) (hy : Hub G p n v y)
    (xi : G.Adj x (p i)) (yj : G.Adj y (p j)) =>
      a.equalHub nj ij (a.high (by omega)) hx hy xi yj
  obtain ⟨r,hr,ri⟩ := h.port.2
  obtain ⟨t,ht,tj⟩ := hj.2
  obtain ⟨k,hk,vk⟩ := a.touch
  have vr : v=r := by
    rcases allowed _ (a.port hk vk) with e|e
    · exact (same a.selfHub ht (e ▸ vk) tj).trans (same hr ht ri tj).symm
    exact (same hr a.selfHub ri (e ▸ vk)).symm
  have vi : G.Adj v (p i) := vr.symm ▸ ri
  have vj : G.Adj v (p j) := (vr.trans (same hr ht ri tj)).symm ▸ tj
  obtain ⟨u,ou,vu,uf⟩ := a.free_hub g dd h allowed
  have hu : Hub G p n v u := ⟨ou,Or.inr vu⟩
  have no : ∀ z, G.Adj u z → ¬On p n z := by
    rintro _ e ⟨l,hl,rfl⟩
    rcases allowed _ ⟨hl,u,hu,e⟩ with eq|eq
    · exact vu.ne (same hu a.selfHub (eq ▸ e) vj).symm
    exact vu.ne (same a.selfHub hu vi (eq ▸ e))
  let A := G.neighborFinset v \ G.neighborFinset u
  let B := G.neighborFinset u \ G.neighborFinset v
  have large : 2 < A.card := by
    refine two_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨nb vu,by simp⟩,p i,
      mem_sdiff.mpr ⟨nb vi,fun e => no _ (edge e) (a.mem ni.le)⟩,p j,
      mem_sdiff.mpr ⟨nb vj,fun e => no _ (edge e) (a.mem nj.le)⟩,?_,?_,a.ne ni.le nj.le (by omega)⟩
    · exact fun e => ou ⟨_,ni.le,e.symm⟩
    exact fun e => ou ⟨_,nj.le,e.symm⟩
  have hid : ∀ x ∈ B.erase v, G.Adj u x ∧ x ∉ s ∪ fringe G s := by
    intro x m
    obtain ⟨ne,m'⟩ := mem_erase.mp m
    obtain ⟨e,nv⟩ := mem_sdiff.mp m'
    have ox := no _ (edge e)
    exact ⟨edge e,h.off_hidden a.toScene ox ne (fun e => nv (nb e))
      (fun c => (h.extra _ c ox ne).1 vi)⟩
  have small : (B.erase v).card ≤ 1 := by
    rw [card_le_one]
    intro x m y m'
    exact h.pk.unique uf (hid _ m).2 (hid _ m').2 (hid _ m).1 (hid _ m').1
  have le : A.card ≤ B.card := a.diff_count g h ou
  have eq := card_erase_add_one (show v ∈ B from mem_sdiff.mpr ⟨nb vu.symm,by simp⟩)
  omega

lemma Remote.single (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (low : ∀ k, Port G p n v k → i ≤ k) :
    ∀ k, Port G p n v k → k=i := by
  intro j hj
  by_contra ne
  have ij := lt_of_le_of_ne (low j hj) (Ne.symm ne)
  have all : ∀ r, Port G p n v r → r=i ∨ r=j := by
    intro r hr
    have l := low _ hr
    by_contra! no
    rcases lt_or_gt_of_ne no.2 with t|t
    · exact a.few g dd h hr hj (by omega) t
    exact a.few g dd h hj hr ij t
  have := a.space h.port hj ij
  rcases eq_or_lt_of_le this with e|e
  · exact a.close g dd h hj e all
  exact a.wide g dd h hj e all
end Wow190

/- One port. All neighbours of v outside the path must see that same port. They form, together
with v, a set of d vertices attached only there. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Remote.solo (a : Remote G w p n v) (one : ∀ k, Port G p n v k → k=i) :
    G.Adj v (p i) := by
  obtain ⟨k,hk,e⟩ := a.touch
  exact (one _ (a.port hk e)) ▸ e

lemma Remote.no_cross (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (one : ∀ k, Port G p n v k → k=i)
    (ox : ¬On p n x) (xo : x ∉ s ∪ fringe G s) :
    ∀ z, G.Adj x z → ¬On p n z := by
  rintro z e ⟨k,kn,rfl⟩
  have kl : k < n := lt_of_le_of_ne kn (by rintro rfl; exact a.tail ox e)
  have ko : p k ∉ s := fun c => no_edge xo c e
  have noY := a.prev ox kl e
  have noV : ¬G.Adj v (p (k+1)) := by
    intro f
    have eq := one _ (a.port kl f)
    have bi := h.bi
    have bk : b ≠ k+1 := fun t => noY (t ▸ h.start)
    exact ko (h.ins (by omega) (by omega))
  have next := h.next kl ko noV noY a.toLong
  apply ox
  refine ⟨k+1,kl,Eq.symm ?_⟩
  by_cases kf : p k ∈ fringe G s
  · exact h.pk.unique kf xo next e.symm (a.adj _ kl)
  have out : p k ∉ s ∪ fringe G s := fun t => (mem_union.mp t).elim ko kf
  exact h.pk.alone g dd out (a.high kl) xo next e.symm (a.adj _ kl)

lemma Remote.no_hidden (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (one : ∀ k, Port G p n v k → k=i)
    (ox : ¬On p n x) (xo : x ∉ s ∪ fringe G s) : False := by
  let W := (G.neighborFinset v).erase (p i)
  have size : W.card+1 = d := (card_erase_add_one (nb (a.solo one))).trans
    ((card_neighborFinset_eq_degree ..).trans h.dv)
  have all : ∀ u, ¬On p n u → u ∉ s ∪ fringe G s →
      G.neighborFinset u ∩ fringe G s = W := by
    intro u ou uo
    have du := g.deg _ (a.low ou)
    have c := h.pk.many g.con uo (dd.trans du)
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro z t
    obtain ⟨e,f⟩ := mem_inter.mp t
    have oz := a.no_cross g dd h one ou uo _ (edge e)
    refine mem_erase.mpr ⟨fun eq => oz ⟨_,h.port.1,eq.symm⟩,?_⟩
    rcases h.leaves z f with e|e|e
    · exact (oz ⟨_,h.port.lt a.toLong,e.symm⟩).elim
    · exact nb e
    exact (oz (a.head_on e)).elim
  obtain ⟨y,xy,yo⟩ : ∃ y, G.Adj x y ∧ y ∉ s ∪ fringe G s := by
    by_contra! no
    have full := h.pk.full g xo (a.low ox) (fun y o e => o (no y e))
    rw [all x ox xo] at full
    omega
  have oy := a.no_cross g dd h one ox xo _ xy
  have sep := h.pk.separate xo yo xy.ne
  rw [all x ox xo,all y oy yo] at sep
  obtain ⟨t,mt⟩ := card_pos.mp (show 0 < W.card by omega)
  exact disjoint_left.mp sep mt mt

structure Cluster (G : SimpleGraph V) (p : ℕ → V) (n i d : ℕ) (A : Finset V) : Prop where
  size : A.card = d
  off : ∀ x ∈ A, ¬On p n x
  sees : ∀ x ∈ A, G.Adj x (p i)
  only : ∀ x ∈ A, ∀ k, k ≤ n → G.Adj x (p k) → k=i

lemma Remote.cluster (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) (one : ∀ k, Port G p n v k → k=i) :
    ∃ A, Cluster G p n i d A := by
  have vi := a.solo one
  let W := (G.neighborFinset v).erase (p i)
  have hub : ∀ u ∈ W, Hub G p n v u := by
    intro u hu
    obtain ⟨ne,nv⟩ := mem_erase.mp hu
    refine ⟨?_,Or.inr (edge nv)⟩
    rintro ⟨k,hk,rfl⟩
    exact ne (congrArg p (one _ (a.port hk (edge nv))))
  have sees : ∀ u ∈ W, G.Adj u (p i) := by
    intro u hu
    have ou := (hub _ hu).1
    have vu := edge (mem_of_mem_erase hu)
    by_contra ni
    have small : (G.neighborFinset u \ G.neighborFinset v) ⊆ {v} := by
      intro z hz
      rw [mem_singleton]
      obtain ⟨nu,nv⟩ := mem_sdiff.mp hz
      by_contra zv
      have oz : ¬On p n z := by
        rintro ⟨k,hk,rfl⟩
        exact ni ((one _ ⟨hk,u,hub _ hu,edge nu⟩) ▸ edge nu)
      exact a.no_hidden g dd h one oz (h.off_hidden a.toScene oz zv (fun e => nv (nb e))
        (fun c => (h.extra _ c oz zv).1 vi))
    have big : 1 < (G.neighborFinset v \ G.neighborFinset u).card :=
      one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨nb vu,by simp⟩,p i,
        mem_sdiff.mpr ⟨nb vi,fun t => ni (edge t)⟩,(mem_erase.mp hu).1⟩
    have le := (a.diff_count g h ou).trans (card_le_card small)
    rw [card_singleton] at le
    omega
  have all : ∀ u ∈ insert v W, Hub G p n v u := by
    intro u hm
    rcases mem_insert.mp hm with rfl|m
    · exact a.selfHub
    exact hub _ m
  refine ⟨insert v W,?_,fun u m => (all u m).1,?_,
    fun u m k hk e => one k ⟨hk,u,all u m,e⟩⟩
  · have size : W.card+1=d := (card_erase_add_one (nb vi)).trans
      ((card_neighborFinset_eq_degree ..).trans h.dv)
    rwa [card_insert_of_notMem (by simp [W])]
  intro u m
  rcases mem_insert.mp m with rfl|m
  · exact vi
  exact sees u m
end Wow190

/- The port and its predecessor form another saturated centre. Counting the first endpoint and
its neighbours gives a contradiction. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

lemma Remote.dense (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d)
    (h : Span G d p n v b i s) {A : Finset V} (r : Cluster G p n i d A)
    (one : ∀ k, Port G p n v k → k=i) : False := by
  have ip := h.port.pos a.toLong
  have il := h.port.lt a.toLong
  let c := p (i-1)
  let C : Finset V := {c,p i}
  let B := (G.neighborFinset c).erase (p i)
  have ci : G.Adj c (p i) := by simpa [c,Nat.sub_add_cancel ip] using a.adj (i-1) (by omega)
  have con : (G.induce (C : Set V)).Connected :=
    join (one_con G (p i)) (mem_singleton_self _) ci
  have ac : ∀ x ∈ A, ¬G.Adj c x := by
    intro x hx e
    have := r.only x hx (i-1) (by omega) e.symm
    omega
  have ab : Disjoint A B := disjoint_left.mpr fun x t e => ac _ t (edge (mem_of_mem_erase e))
  have sub : A ∪ B ⊆ fringe G C := by
    intro x m
    rcases mem_union.mp m with t|t
    · have ox := r.off x t
      have ne : x ≠ c := fun e => ox ⟨i-1,by omega,e.symm⟩
      exact fr (by simp [C,ne,(r.sees _ t).ne]) (by simp [C]) (r.sees _ t).symm
    obtain ⟨e,t⟩ := mem_erase.mp t
    exact fr (by simp [C,e,(edge t).ne.symm]) (mem_insert_self ..) (edge t)
  have sa : (A ∪ B).card = d+B.card := by rw [card_union_of_disjoint ab,r.size]
  have bs : B.card + 1 = G.degree c :=
    (card_erase_add_one (nb ci)).trans (card_neighborFinset_eq_degree ..)
  have dc : d ≤ G.degree c := g.deg _ (a.high (k:=i-1) (by omega))
  have cap := g.cap _ con
  have le := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have pk := g.sat con (by omega)
  have fs : ∀ x, On p n x → x ∈ fringe G C → x ∈ B := by
    intro x on f
    rw [← eq] at f
    exact (mem_union.mp f).resolve_left fun m => r.off x m on
  have step : p (i+1) ∈ B := by
    apply fs _ (a.mem il)
    have ne : p (i+1) ≠ c := a.ne il (by omega) (by omega)
    exact fr (by simp [C,ne,(a.adj _ il).ne.symm]) (by simp [C]) (a.adj _ il)
  have iw : p (i+1) ≠ w := by
    intro e
    have f := (edge (mem_of_mem_erase step)).symm
    rw [e] at f
    have eq' : c=p (n-1) := a.leaf _ f
    have := a.inj (i:=i-1) (by omega) (by omega) eq'
    omega
  let E := insert (p 0) (insert (p (i+1)) (G.neighborFinset (p 0)))
  have es : E.card = G.degree (p 0)+1+1 := by
    have ne := a.ne (Nat.zero_le n) il (by omega)
    simp only [E,card_insert_of_notMem (show p 0 ∉ insert (p (i+1)) (G.neighborFinset (p 0))
      by simp [ne]),card_insert_of_notMem (show p (i+1) ∉ G.neighborFinset (p 0)
        from fun t => h.port.noY a.toLong (edge t)),card_neighborFinset_eq_degree]
  have good : ∀ x ∈ E, On p n x ∧ x ≠ w ∧ x ≠ p i := by
    intro x m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨a.mem (Nat.zero_le n),a.yw,a.ne (by omega) il.le (by omega)⟩
    rcases mem_insert.mp m with rfl|m
    · exact ⟨a.mem il,iw,(a.adj _ il).ne.symm⟩
    have e := edge m
    exact ⟨a.head_on e,fun t => a.ends_ne (by rw [a.last_eq,← t]; exact e),
      fun t => a.far _ (a.solo one) (t ▸ e)⟩
  have shared : ∀ x ∈ E, x ∉ C ∪ fringe G C → G.neighborFinset x ∩ fringe G C = B := by
    intro x m xo
    obtain ⟨on,xw,ne⟩ := good x m
    have dx := g.deg x xw
    have many := pk.many g.con xo (dd.trans dx)
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro y t
    obtain ⟨xy,f⟩ := mem_inter.mp t
    rw [← eq] at f
    apply (mem_union.mp f).resolve_left
    intro ya
    obtain ⟨k,kn,rfl⟩ := on
    exact ne (congrArg p (r.only _ ya _ kn (edge xy).symm))
  have hid : (E \ (C ∪ fringe G C)).card ≤ 1 := by
    rw [card_le_one]
    intro x m y t
    obtain ⟨xm,xo⟩ := mem_sdiff.mp m
    obtain ⟨ym,yo⟩ := mem_sdiff.mp t
    by_contra ne
    have sep := pk.separate xo yo ne
    rw [shared _ xm xo,shared _ ym yo] at sep
    exact disjoint_left.mp sep step step
  have small : E ∩ (C ∪ fringe G C) ⊆ insert c B := by
    intro x m
    obtain ⟨xm,t⟩ := mem_inter.mp m
    obtain ⟨on,_,ne⟩ := good _ xm
    rcases mem_union.mp t with r'|r'
    · exact mem_insert.mpr (Or.inl ((mem_insert.mp r').resolve_right (by simp [ne])))
    exact mem_insert_of_mem (fs _ on r')
  have u' := (card_le_card small).trans (card_insert_le _ _)
  have y := g.deg _ a.yw
  have z := card_sdiff_add_card_inter E (C ∪ fringe G C)
  omega

lemma Remote.impossible (a : Remote G w p n v) (g : Data G d w) (dd : 3 ≤ d) : False := by
  obtain ⟨b,i,z,low⟩ := a.first
  obtain ⟨s,h⟩ := a.span g z
  have one := a.single g dd h low
  obtain ⟨A,r⟩ := a.cluster g dd h one
  exact a.dense g dd h r one

lemma Scene.common (a : Scene G w p n v) (g : Data G d w) (yw : p 0 ≠ w) :
    ∃ x, G.Adj v x ∧ G.Adj (p 0) x := by
  by_contra! hn
  have f : Far G w p n v := ⟨a,yw,hn⟩
  have dd : 3 ≤ d := by_contra fun no => g.small a yw (by omega)
  exact (f.remote g dd).impossible g dd
end Wow190

/- For a vertex with a neighbour outside the path, count rotated endpoints, successors of
attachment points and neighbours off the path on a single boundary. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

lemma star (h : s ⊆ G.neighborFinset v) :
    (G.induce ((insert v s : Finset V) : Set V)).Connected := by
  induction s using Finset.induction_on with
  | empty => exact one_con G v
  | @insert x s hx ih =>
    rw [insert_comm]
    exact join (ih (fun z hz => h (mem_insert_of_mem hz))) (mem_insert_self ..)
      (edge (h (mem_insert_self ..))).symm

def Ahead (p : ℕ → V) (n : ℕ) (s : Finset V) : Finset V :=
  ((range n).filter (fun k => p k ∈ s)).image (fun k => p (k+1))

omit [Fintype V] in
lemma ahead : x ∈ Ahead p n s ↔ ∃ k, k < n ∧ p k ∈ s ∧ p (k+1)=x := by
  simp [Ahead,and_assoc]

def Plus (p : ℕ → V) (n : ℕ) (s : Finset V) := insert (p 0) (Ahead p n s)
def Minus (p : ℕ → V) (n : ℕ) (s : Finset V) := Plus (rev p n) n s

omit [Fintype V] in
lemma minus : x ∈ Minus p n s ↔ x=p n ∨ ∃ k, k < n ∧ p (k+1) ∈ s ∧ p k=x := by
  rw [Minus,Plus,mem_insert,ahead]
  simp only [rev,Nat.sub_zero]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k,h,m,rfl⟩
    exact ⟨n-(k+1),by omega,by rwa [show n-(k+1)+1=n-k by omega],rfl⟩
  rintro ⟨k,h,m,rfl⟩
  refine ⟨n-(k+1),by omega,?_,?_⟩
  · rwa [show n-(n-(k+1))=k+1 by omega]
  rw [show n-(n-(k+1)+1)=k by omega]

omit [Fintype V] [DecidableRel G.Adj] in
lemma Long.ahead_size (l : Long G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Ahead p n s).card = s.card := by
  let I := (range n).filter fun k => p k ∈ s
  have eq : I.image p = s := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,m,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp m).2
    intro hz
    obtain ⟨k,hk,rfl⟩ := on z hz
    have lt := lt_of_le_of_ne hk (by rintro rfl; contradiction)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,hz⟩,rfl⟩
  have h : ∀ k ∈ I, k < n := fun k m => mem_range.mp (mem_filter.mp m).1
  have a : (I.image p).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact l.inj (h i hi).le (h j hj).le e)
  have b : (Ahead p n s).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact Nat.succ.inj (l.inj (h i hi) (h j hj) e))
  rw [eq] at a
  exact b.trans a.symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma Long.plus_size (l : Long G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Plus p n s).card = s.card + 1 := by
  rw [Plus,card_insert_of_notMem,l.ahead_size on nx]
  intro m
  obtain ⟨i,h,_,e⟩ := ahead.mp m
  have := l.inj h (by omega) e
  omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma Long.minus_size (l : Long G w p n) (on : ∀ x ∈ s, On p n x) (ny : p 0 ∉ s) :
    (Minus p n s).card = s.card + 1 :=
  l.flip.plus_size (fun z hz => rev_on.mpr (on z hz)) (by simpa [rev] using ny)

def Dset (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ → V) (n : ℕ) (v : V) :=
  G.neighborFinset v ∩ block p 0 n

lemma dset : x ∈ Dset G p n v ↔ G.Adj v x ∧ On p n x := by
  rw [Dset,mem_inter,mem_neighborFinset]
  exact and_congr Iff.rfl ⟨block_on le_rfl,by rintro ⟨k,hk,rfl⟩; exact block_mem (by omega) hk⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Scene.rearrange (a : Scene G w p n v) (l : Long G w q n)
    (same : ∀ z, On q n z ↔ On p n z) : Scene G w q n v := by
  obtain ⟨j,hj,vj⟩ := a.touch
  obtain ⟨k,hk,e⟩ := (same _).mpr (a.mem hj)
  exact ⟨l,mt (same v).mp a.off,k,hk,by rw [e]; exact vj⟩

lemma Scene.reach (a : Scene G w p n v) (g : Data G d w) (xw : x ≠ w)
    (m : x ∈ Minus p n (G.neighborFinset (p 0))) :
    On p n x ∧ ¬G.Adj v x ∧ (∃ z ∈ Dset G p n v, G.Adj x z) ∧
      (∀ u, ¬On p n u → G.Adj v u → x ∉ Ahead p n (Dset G p n v)) := by
  obtain ⟨q,r,hq,qx,succ⟩ : ∃ q, Scene G w q n v ∧ (∀ z, On q n z ↔ On p n z) ∧
      q 0=x ∧ (∀ k, k < n → p (k+1)=x → q 1=p k) := by
    rcases minus.mp m with eq|⟨j,h,adj,eq⟩
    · subst x
      refine ⟨_,a.back,fun _ => rev_on,by simp [rev],?_⟩
      intro k hk e
      have := a.inj hk le_rfl e
      rw [rev,show n-1=k by omega]
    subst x
    refine ⟨_,a.rearrange (a.rotate h (edge adj)) (fun _ => turn_on h),fun _ => turn_on h,
      by simp [turn],?_⟩
    intro k hk e
    have := a.inj hk h.le e
    rw [turn,ite_eq_left (by omega),show j+1-1-1=k by omega]
  subst x
  obtain ⟨z,vz,yz⟩ := r.common g xw
  refine ⟨(hq _).mp (r.mem (Nat.zero_le n)),r.head r.off,⟨z,dset.mpr ⟨vz,
    (hq z).mp (r.head_on yz)⟩,yz⟩,?_⟩
  intro u ou vu t
  obtain ⟨k,h,m,e⟩ := ahead.mp t
  exact r.drop r.off (mt (hq u).mp ou) vu xw (by rw [succ k h e]; exact (dset.mp m).1)

lemma Scene.isolated (a : Scene G w p n v) (g : Data G d w) (yw : p 0 ≠ w)
    (ou : ¬On p n u) (vu : G.Adj v u) : False := by
  let D := Dset G p n v
  let R := (Minus p n (G.neighborFinset (p 0))).erase w
  let S := Ahead p n D
  let T := G.neighborFinset v \ D
  let F := fringe G (insert v D)
  have sub : D ⊆ G.neighborFinset v := inter_subset_left
  have h := g.cap _ (star sub)
  have rc := a.minus_size (s:=G.neighborFinset (p 0))
    (fun x m => a.head_on (edge m)) (by simp)
  rw [card_neighborFinset_eq_degree] at rc
  have rl : d ≤ R.card := by
    have y := g.deg _ yw
    have e := card_erase_le (s:=Minus p n (G.neighborFinset (p 0))) (a:=w)
    have r : Minus p n (G.neighborFinset (p 0)) ⊆ insert w R := by
      intro x hx
      by_cases eq : x=w
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_erase.mpr ⟨eq,hx⟩)
    have := (card_le_card r).trans (card_insert_le _ _)
    omega
  have sc : S.card = D.card := a.ahead_size (fun _ m => (dset.mp m).2)
    (fun m => a.tail a.off (dset.mp m).1)
  have tc : T.card+D.card = G.degree v := by
    have := card_sdiff_add_card_inter (G.neighborFinset v) D
    rwa [inter_eq_right.mpr sub,card_neighborFinset_eq_degree] at this
  have rprop := fun {x} (m : x ∈ R) => a.reach g (mem_erase.mp m).1 (mem_erase.mp m).2
  have rf : R ⊆ F := by
    intro x m
    obtain ⟨on,no,⟨z,zd,xz⟩,_⟩ := rprop m
    apply fr _ (mem_insert_of_mem zd) xz.symm
    intro t
    rcases mem_insert.mp t with rfl|t
    · exact a.off on
    exact no (dset.mp t).1
  have sn : ∀ x ∈ S, ¬G.Adj v x := by
    intro x m
    obtain ⟨k,hk,t,rfl⟩ := ahead.mp m
    exact a.noV (a.port hk.le (dset.mp t).1)
  have sf : S ⊆ F := by
    intro x m
    have no := sn _ m
    obtain ⟨k,hk,t,rfl⟩ := ahead.mp m
    apply fr _ (mem_insert_of_mem t) (a.adj _ hk)
    intro c
    exact no (dset.mp ((mem_insert.mp c).resolve_left (a.diff hk))).1
  have tf : T ⊆ F := by
    intro x m
    obtain ⟨e,t⟩ := mem_sdiff.mp m
    exact fr (by simp [(edge e).ne.symm,t]) (mem_insert_self ..) (edge e)
  have count := triple rf sf tf
    (disjoint_left.mpr fun _ m t => (rprop m).2.2.2 _ ou vu t)
    (disjoint_left.mpr fun _ m t => (rprop m).2.1 (edge (mem_sdiff.mp t).1))
    (disjoint_left.mpr fun _ m t => sn _ m (edge (mem_sdiff.mp t).1))
  have dv := g.deg _ a.vw
  change F.card+1 ≤ _ at h
  omega
end Wow190

/- Choose a small subset of the neighbours of v covering all successors and the first endpoint.
Count the boundary before and after adding a vertex with the fewest neighbours among all
attachment points. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}
variable {D E F K U B : Finset V} {t : ℕ} {e : V}

def Hit (G : SimpleGraph V) (K : Finset V) (x : V) := ∃ z ∈ K, G.Adj x z
def Covers (G : SimpleGraph V) (K U : Finset V) := ∀ x ∈ U, Hit G K x

omit [Fintype V] [DecidableRel G.Adj] in
lemma select [Nonempty V] (h : Covers G D U) (us : U.card ≤ t) (td : t ≤ D.card) :
    ∃ K, K ⊆ D ∧ K.card=t ∧ Covers G K U := by
  classical
  have hh : ∀ x ∈ U, ∃ z, z ∈ D ∧ G.Adj x z := h
  choose! f hf using hh
  have sub : U.image f ⊆ D := by
    intro z m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact (hf _ hx).1
  obtain ⟨K,hk,kd,sz⟩ := exists_subsuperset_card_eq sub (card_image_le.trans us) td
  exact ⟨K,kd,sz,fun x m => ⟨_,hk (mem_image_of_mem _ m),(hf _ m).2⟩⟩

lemma forced (kd : K ⊆ D)
    (size : D.card < K.card + (G.neighborFinset x ∩ D).card) : Hit G K x := by
  by_contra no
  have dis : Disjoint K (G.neighborFinset x ∩ D) :=
    disjoint_left.mpr fun z m h => no ⟨z,m,edge (mem_inter.mp h).1⟩
  exact (not_le.mpr size) (pair_count kd inter_subset_right dis)

structure Side (G : SimpleGraph V) (w v : V) (D E : Finset V) : Prop where
  size : E.card = D.card + 1
  away : ∀ x ∈ E, x ≠ v ∧ x ∉ D
  indep : ∀ x ∈ E, ∀ y ∈ E, ¬G.Adj x y
  hits : ∀ x ∈ E, x ≠ w → Hit G D x

structure Choices (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) (D E F : Finset V) : Prop where
  vw : v ≠ w
  eq : D = G.neighborFinset v
  left : Side G w v D E
  right : Side G w v D F
  hit : Covers G D E

structure Least (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (D E : Finset V)
    (e : V) (t : ℕ) : Prop where
  mem : e ∈ E
  high : e ≠ w
  eq : (G.neighborFinset e ∩ D).card = t
  min : ∀ x ∈ E, x ≠ w → t ≤ (G.neighborFinset x ∩ D).card

lemma Choices.lower (a : Choices G w v D E F) (g : Data G d w) : d ≤ D.card :=
  by rw [a.eq,card_neighborFinset_eq_degree]; exact g.deg v a.vw

lemma Choices.minimum (a : Choices G w v D E F) (g : Data G d w) :
    ∃ e t, Least G w D E e t := by
  have c := a.left.size
  have := a.lower g
  have := g.pos
  have ne : (E.erase w).Nonempty := by
    rw [← card_pos,card_erase_eq_ite]
    split <;> omega
  obtain ⟨e,m,low⟩ := (E.erase w).exists_min_image (fun x => (G.neighborFinset x ∩ D).card) ne
  exact ⟨e,_,(mem_erase.mp m).2,(mem_erase.mp m).1,rfl,
    fun _ hx xw => low _ (mem_erase.mpr ⟨xw,hx⟩)⟩

lemma Least.range (l : Least G w D E e t) (h : Covers G D E) : 1 ≤ t ∧ t ≤ D.card := by
  obtain ⟨z,m,f⟩ := h _ l.mem
  rw [← l.eq]
  exact ⟨card_pos.mpr ⟨z,mem_inter.mpr ⟨nb f,m⟩⟩,card_le_card inter_subset_right⟩

lemma Least.cover (l : Least G w D E e t) (kd : K ⊆ D) (sz : D.card < K.card+t)
    (hw : ∀ x ∈ E, x=w → Hit G K x) : Covers G K E := by
  intro x m
  by_cases h : x=w
  · exact hw _ m h
  exact forced kd (by have := l.min _ m h; omega)

lemma Choices.make (a : Choices G w v D E F) (l : Least G w D E e t)
    (hit : Covers G D U) (size : U.card ≤ D.card-t) :
    ∃ K, K ⊆ D ∧ K.card=D.card-t+1 ∧ Covers G K E ∧ Covers G K U := by
  let : Nonempty V := ⟨v⟩
  obtain ⟨lo,hi⟩ := l.range a.hit
  let R := E ∩ {w}
  have small : R.card ≤ 1 := (card_le_card (show R ⊆ {w} from inter_subset_right)).trans
    (le_of_eq (card_singleton w))
  have c : Covers G D (U ∪ R) := by
    intro x m
    rcases mem_union.mp m with h|h
    · exact hit _ h
    exact a.hit _ (mem_inter.mp h).1
  obtain ⟨K,kd,sz,all⟩ := select c (t:=D.card-t+1)
    ((card_union_le _ _).trans (by omega)) (by omega)
  exact ⟨K,kd,sz,l.cover kd (by omega) (fun x m h => all _ (mem_union_right _
    (mem_inter.mpr ⟨m,mem_singleton.mpr h⟩))),fun x m => all x (mem_union_left _ m)⟩

lemma Choices.fringe (a : Choices G w v D E F) (kd : K ⊆ D) (all : Covers G K E) :
    (D \ K) ∪ E ⊆ Wow190.fringe G (insert v K) := by
  intro x m
  rcases mem_union.mp m with t|t
  · obtain ⟨h,xk⟩ := mem_sdiff.mp t
    rw [a.eq] at h
    exact fr (by simp [xk,(edge h).ne.symm]) (mem_insert_self ..) (edge h)
  obtain ⟨z,zk,xz⟩ := all x t
  obtain ⟨ne,nd⟩ := a.left.away _ t
  exact fr (by simp [ne,show x ∉ K from fun h => nd (kd h)]) (mem_insert_of_mem zk) xz.symm

lemma Choices.second (a : Choices G w v D E F) (g : Data G d w)
    (l : Least G w D E e t) (kd : K ⊆ D) (all : Covers G K E) :
    2*D.card + G.degree e + 1 ≤ 2*d+K.card+t ∧
    (2*d+K.card+t ≤ 2*D.card + G.degree e + 1 →
      ∀ x ∈ F, x ∉ E → Hit G K x → G.Adj e x) := by
  let A := D \ K
  let B := E.erase e
  let C := G.neighborFinset e \ D
  let S := insert e (insert v K)
  have con := star (G:=G) (v:=v) (show K ⊆ G.neighborFinset v by rwa [← a.eq])
  have ee := a.fringe kd all (mem_union_right _ l.mem)
  have cap := g.cap S (add_point con ee)
  have ed := (a.left.away _ l.mem).2
  have ev : ¬G.Adj e v := fun h => ed (by rw [a.eq]; exact nb h.symm)
  have nbe : ∀ x ∈ E, x ∉ C :=
    fun _ h t => a.left.indep _ l.mem _ h (edge (mem_sdiff.mp t).1)
  have ab : Disjoint A B := disjoint_left.mpr fun _ m h =>
    (a.left.away _ (mem_of_mem_erase h)).2 (mem_sdiff.mp m).1
  have ac : Disjoint A C := disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 (mem_sdiff.mp m).1
  have bc : Disjoint B C := disjoint_left.mpr fun _ m => nbe _ (mem_of_mem_erase m)
  have sub : A ∪ B ∪ C ⊆ Wow190.fringe G S := by
    intro x m
    rcases mem_union.mp m with h|h
    · have p : x ∈ D \ K ∪ E ∧ x ≠ e := by
        rcases mem_union.mp h with k|k
        · exact ⟨mem_union_left _ k,fun eq => ed (eq ▸ (mem_sdiff.mp k).1)⟩
        exact ⟨mem_union_right _ (mem_of_mem_erase k),(mem_erase.mp k).1⟩
      obtain ⟨o,z,zm,zx⟩ := mem_fringe.mp (a.fringe kd all p.1)
      exact fr (by simp [S,p.2,o]) (mem_insert_of_mem zm) zx
    obtain ⟨ex,nd⟩ := mem_sdiff.mp h
    have ne : x ≠ v := fun e' => ev (e' ▸ edge ex)
    exact fr (by simp [S,(edge ex).ne.symm,ne,show x ∉ K from fun t => nd (kd t)])
      (mem_insert_self ..) (edge ex)
  have sa : A.card + K.card = D.card := card_sdiff_add_card_eq_card kd
  have sb : B.card + 1 = D.card + 1 := (card_erase_add_one l.mem).trans a.left.size
  have sc : C.card + t = G.degree e := by
    have := card_sdiff_add_card_inter (G.neighborFinset e) D
    rwa [l.eq,card_neighborFinset_eq_degree] at this
  have sz : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
  have count := card_le_card sub
  refine ⟨by omega,?_⟩
  intro tight x m out hit
  have eq := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨z,zk,xz⟩ := hit
  obtain ⟨nv,nd⟩ := a.right.away _ m
  have ne : x ≠ e := by rintro rfl; exact out l.mem
  have f : x ∈ Wow190.fringe G S := fr (by simp [S,ne,nv,show x ∉ K from fun h => nd (kd h)])
    (mem_insert_of_mem (mem_insert_of_mem zk)) xz.symm
  rw [← eq] at f
  rcases mem_union.mp f with t|t
  · rcases mem_union.mp t with t|t
    · exact (nd (mem_sdiff.mp t).1).elim
    exact (out (mem_of_mem_erase t)).elim
  exact edge (mem_sdiff.mp t).1
end Wow190

/- Compare the two independent sets obtained by taking successors in the two orientations.
Their intersection contains an ordinary minimizer with a neighbour outside the attachment
set. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}
variable {D E F K U B : Finset V} {t : ℕ} {e : V}

lemma Choices.count (a : Choices G w v D E F) (g : Data G d w)
    (kd : K ⊆ D) (all : Covers G K E)
    (sub : B ⊆ F \ E) (hit : Covers G K B) :
    2*D.card+2+B.card ≤ 2*d+K.card := by
  have c := g.cap _ (star (G:=G) (v:=v) (show K ⊆ G.neighborFinset v by rwa [← a.eq]))
  have hf := a.fringe kd all
  have more : B ⊆ Wow190.fringe G (insert v K) := by
    intro x m
    obtain ⟨z,zk,xz⟩ := hit _ m
    obtain ⟨ne,nd⟩ := a.right.away _ (mem_sdiff.mp (sub m)).1
    exact fr (by simp [ne,show x ∉ K from fun t => nd (kd t)]) (mem_insert_of_mem zk) xz.symm
  have ds : Disjoint (D \ K) E :=
    disjoint_left.mpr fun _ t m => (a.left.away _ m).2 (mem_sdiff.mp t).1
  have db : Disjoint (D \ K ∪ E) B := by
    apply Finset.disjoint_left.mpr
    intro x t m
    obtain ⟨xf,xe⟩ := mem_sdiff.mp (sub m)
    exact (mem_union.mp t).elim (fun r => (a.right.away _ xf).2 (mem_sdiff.mp r).1) xe
  have n := pair_count hf more db
  rw [card_union_of_disjoint ds,a.left.size] at n
  have := card_sdiff_add_card_eq_card kd
  omega

lemma Choices.finish (a : Choices G w v D E F) (g : Data G d w) :
    D.card=d ∧ (∀ x ∈ F, Hit G D x → x ∈ E) ∧
      ∃ u ∈ E, u ∈ F ∧ u ≠ w ∧ ¬G.neighborFinset u ⊆ D := by
  let : Nonempty V := ⟨v⟩
  obtain ⟨e,t,l⟩ := a.minimum g
  obtain ⟨lo,hi⟩ := l.range a.hit
  obtain ⟨K,kd,sz,all,h0⟩ := a.make l (U:=∅) (by simp [Covers]) (by simp)
  have low := a.lower g
  have de := g.deg _ l.high
  have bound := (a.second g l kd all).1
  have eq : D.card=d := by omega
  have c := a.count g kd all (empty_subset _) h0
  rw [card_empty] at c
  have lt : t < d := by omega
  let B := (F.erase w) \ E
  have bs : B.card < d-t := by
    by_contra! h
    obtain ⟨T,_,sub,size⟩ := exists_subsuperset_card_eq (empty_subset B) (by simp) h
    have cov : Covers G D T := by
      intro x m
      obtain ⟨ne,f⟩ := mem_erase.mp (mem_sdiff.mp (sub m)).1
      exact a.right.hits _ f ne
    obtain ⟨J,jd,sj,all',hit⟩ := a.make l cov (by omega)
    have incl : T ⊆ F \ E := by
      intro x m
      obtain ⟨f,no⟩ := mem_sdiff.mp (sub m)
      exact mem_sdiff.mpr ⟨mem_of_mem_erase f,no⟩
    have := a.count g jd all' incl hit
    omega
  let U := E \ (F.erase w)
  have us : U.card ≤ d-t := by
    have fe : (F.erase w).card + 1 ≥ E.card := by
      rw [a.left.size,card_erase_eq_ite,a.right.size]
      split <;> omega
    have h : U.card+(E ∩ F.erase w).card=E.card := card_sdiff_add_card_inter _ _
    have j : B.card+(E ∩ F.erase w).card=(F.erase w).card := by
      rw [inter_comm]; exact card_sdiff_add_card_inter _ _
    omega
  obtain ⟨J,jd,sj,cover⟩ := select
    (show Covers G D U from fun _ m => a.hit _ (mem_sdiff.mp m).1) us (by omega)
  have common : ∃ u, u ∈ F ∧ Least G w D E u t := by
    by_contra! no
    have full : Covers G J E := by
      intro z m
      by_cases zf : z ∈ F.erase w
      · obtain ⟨ne,f⟩ := mem_erase.mp zf
        have h := l.min z m ne
        have di : (G.neighborFinset z ∩ D).card ≠ t :=
          fun r => no _ f ⟨m,ne,r,l.min⟩
        exact forced jd (by omega)
      exact cover _ (mem_sdiff.mpr ⟨m,zf⟩)
    have := (a.second g l jd full).1
    omega
  obtain ⟨u,uf,m⟩ := common
  have du := g.deg _ m.high
  refine ⟨eq,?_,u,m.mem,uf,m.high,?_⟩
  · intro x f hit
    by_contra out
    have ss : Covers G D {x} := by
      intro z h
      rwa [mem_singleton.mp h]
    obtain ⟨I,id',si,al,cs⟩ := a.make m ss (by rw [card_singleton]; omega)
    have step := (a.second g m id' al).2 (by omega) _ f out (cs _ (mem_singleton_self x))
    exact a.right.indep _ uf _ f step
  intro sub
  have r := m.eq
  rw [inter_eq_left.mpr sub,card_neighborFinset_eq_degree] at r
  omega
end Wow190

/- The neighbours of v must occupy an initial segment of the odd positions. After an exchange
the same number of positions is forced, so the neighbourhood cannot acquire a new vertex. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}
variable {D E F K U B : Finset V} {t : ℕ} {e : V}

lemma Scene.on_nbr (a : Scene G w p n v) (g : Data G d w) (yw : p 0 ≠ w) :
    ∀ x ∈ G.neighborFinset v, On p n x := by
  intro x m
  exact by_contra fun o => a.isolated g yw o (edge m)

lemma Scene.side (a : Scene G w p n v) (g : Data G d w)
    (on : ∀ x ∈ G.neighborFinset v, On p n x) :
    Side G w v (G.neighborFinset v) (Plus p n (G.neighborFinset v)) := by
  let D := G.neighborFinset v
  have spec : ∀ x ∈ Plus p n D, x=p 0 ∨ ∃ k, Port G p n v k ∧ p (k+1)=x := by
    intro x m
    rcases mem_insert.mp m with h|h
    · exact Or.inl h
    obtain ⟨k,hk,t,rfl⟩ := ahead.mp h
    exact Or.inr ⟨_,a.port hk.le (edge t),rfl⟩
  have indep : ∀ x ∈ Plus p n D, ∀ y ∈ Plus p n D, ¬G.Adj x y := by
    intro x hx y hy e
    rcases spec x hx with rfl|⟨i,hi,rfl⟩ <;> rcases spec y hy with rfl|⟨j,hj,rfl⟩
    · exact e.ne rfl
    · exact hj.noY a.toLong e
    · exact hi.noY a.toLong e.symm
    rcases lt_trichotomy i j with h|rfl|h
    · exact a.apart hi hj h e
    · exact e.ne rfl
    exact a.apart hj hi h e.symm
  refine ⟨a.plus_size on (fun m => a.tail a.off (edge m)),?_,indep,?_⟩
  · intro x m
    rcases spec _ m with rfl|⟨i,hi,rfl⟩
    · exact ⟨a.diff (by omega),fun t => a.head a.off (edge t)⟩
    exact ⟨a.diff (hi.lt a.toLong),fun t => a.noV hi (edge t)⟩
  intro x m xw
  rcases mem_insert.mp m with rfl|m
  · obtain ⟨z,vz,e⟩ := a.common g xw
    exact ⟨_,nb vz,e⟩
  obtain ⟨k,hk,mem,rfl⟩ := ahead.mp m
  exact ⟨_,mem,(a.adj _ hk).symm⟩

lemma Scene.choices (a : Scene G w p n v) (g : Data G d w) (yw : p 0 ≠ w) :
    Choices G w v (G.neighborFinset v) (Plus p n (G.neighborFinset v))
      (Minus p n (G.neighborFinset v)) := by
  have on := a.on_nbr g yw
  have left := a.side g on
  refine ⟨a.vw,rfl,left,a.back.side g (fun x m => rev_on.mpr (on x m)),?_⟩
  intro x m
  rcases mem_insert.mp m with rfl|h
  · exact left.hits _ (mem_insert_self ..) yw
  obtain ⟨k,hk,mem,rfl⟩ := ahead.mp h
  exact ⟨_,mem,(a.adj _ hk).symm⟩

structure Stripe (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (p : ℕ → V)
    (n : ℕ) (v : V) (d : ℕ) : Prop extends Scene G w p n v where
  on : ∀ x ∈ G.neighborFinset v, On p n x
  sz : (G.neighborFinset v).card = d
  step : ∀ k, k+2 ≤ n → G.Adj v (p (k+2)) → G.Adj v (p k)

lemma Scene.stripe (a : Scene G w p n v) (g : Data G d w) (yw : p 0 ≠ w) :
    Stripe G w p n v d := by
  obtain ⟨sz,inc,_⟩ := (a.choices g yw).finish g
  refine ⟨a,a.on_nbr g yw,sz,?_⟩
  intro k kn e
  have adj := a.adj (k+1) kn
  have m : p (k+1) ∈ Minus p n (G.neighborFinset v) :=
    minus.mpr (Or.inr ⟨_,kn,nb e,rfl⟩)
  have r := inc _ m ⟨_,nb e,adj⟩
  rcases mem_insert.mp r with z|z
  · have := a.inj (by omega) (by omega) z
    omega
  obtain ⟨j,hj,t,eq⟩ := ahead.mp z
  have ej : j=k := Nat.succ.inj (a.inj hj (by omega) eq)
  exact ej ▸ edge t

omit [DecidableEq V] in
lemma Stripe.odd (a : Stripe G w p n v d) (kn : k ≤ n) (e : G.Adj v (p k)) :
    k % 2 = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have := a.inner kn e
    by_cases h : k=1
    · omega
    have e' : G.Adj v (p (k-2+2)) := by rwa [show k-2+2=k by omega]
    have := ih (k-2) (by omega) (by omega) (a.step _ (by omega) e')
    omega

omit [DecidableEq V] in
lemma Stripe.down (a : Stripe G w p n v d) (jn : j ≤ n) (e : G.Adj v (p j))
    (ij : i ≤ j) (io : i % 2 = 1) : G.Adj v (p i) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have := a.odd jn e
    by_cases same : i=j
    · rwa [same]
    have e' : G.Adj v (p (j-2+2)) := by rwa [show j-2+2=j by omega]
    exact ih (j-2) (by omega) (by omega) (a.step _ (by omega) e') (by omega)

lemma Stripe.swap_subset (a : Stripe G w p n v d) (ei : p i=e)
    (ve : ¬G.Adj v e) (r : Stripe G w (swap p i v) n e d) :
    G.neighborFinset e ⊆ G.neighborFinset v := by
  by_contra h
  obtain ⟨x,xe,xv⟩ := Finset.not_subset.mp h
  have no : ¬G.neighborFinset v ⊆ G.neighborFinset e := fun sub =>
    h (eq_of_subset_of_card_le sub (by rw [a.sz,r.sz])).symm.subset
  obtain ⟨y,yv,ye⟩ := Finset.not_subset.mp no
  obtain ⟨j,jn,rfl⟩ := r.on _ xe
  obtain ⟨k,kn,rfl⟩ := a.on _ yv
  have ji : j ≠ i := by
    rintro rfl
    apply ve
    simpa [swap] using (edge xe).symm
  have ki : k ≠ i := by
    rintro rfl
    exact ve (ei ▸ edge yv)
  rcases le_total j k with jk|kj
  · apply xv
    rw [swap,ite_eq_right ji]
    exact nb (a.down kn (edge yv) jk (r.odd jn (edge xe)))
  apply ye
  have adj := r.down jn (edge xe) kj (a.odd kn (edge yv))
  rw [swap,ite_eq_right ki] at adj
  exact nb adj
end Wow190

/- Exchange the common minimizer with v, preserving w. The two conclusions about the new
omitted vertex contradict each other. Orient the original path so that its first endpoint
differs from w. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

lemma Scene.done (a : Scene G w p n v) (g : Data G d w) (yw : p 0 ≠ w) : False := by
  have c := a.choices g yw
  have stripe := a.stripe g yw
  obtain ⟨_,_,e,me,mf,ew,bad⟩ := c.finish g
  have ep : On p n e := by
    rcases mem_insert.mp me with rfl|m
    · exact a.mem (by omega)
    obtain ⟨i,h,_,eq⟩ := ahead.mp m
    exact ⟨_,h,eq⟩
  obtain ⟨i,hi,rfl⟩ := ep
  have ve : ¬G.Adj v (p i) := fun t => (c.left.away _ me).2 (nb t)
  have left : ∀ j, j+1=i → G.Adj v (p j) := by
    intro j ji
    rcases mem_insert.mp me with t|t
    · have := a.inj hi (by omega) t
      omega
    obtain ⟨k,hk,m,eq⟩ := ahead.mp t
    have := a.inj hk hi eq
    rw [show j=k by omega]
    exact edge m
  have right : i<n → G.Adj v (p (i+1)) := by
    intro lt
    rcases minus.mp mf with t|⟨k,hk,m,eq⟩
    · have := a.inj hi le_rfl t
      omega
    rw [← a.inj hk.le hi eq]
    exact edge m
  obtain ⟨l,o⟩ := a.swap_at a.off hi ew left right
  have touch : Touch G (swap p i v) n (p i) := by
    obtain ⟨z,m,e⟩ := c.hit _ me
    obtain ⟨k,hk,rfl⟩ := stripe.on _ m
    have ne : k ≠ i := by rintro rfl; exact e.ne rfl
    exact ⟨_,hk,by simpa [swap,ne] using e⟩
  have y' : swap p i v 0 ≠ w := by
    unfold swap
    split
    · exact a.vw
    exact yw
  have sc : Scene G w (swap p i v) n (p i) := ⟨l,o,touch⟩
  exact bad (stripe.swap_subset rfl ve (sc.stripe g y'))

theorem trace [Nontrivial V] (con : G.Connected) (hyp : LeafHyp G) :
    ∃ u v : V, ∃ t : G.Walk u v, t.IsHamiltonian := by
  obtain ⟨d,w,g⟩ := get_data con hyp
  obtain ⟨p,n,l⟩ := Long.exists_path G w
  apply l.toLine.ham
  intro x
  by_contra o
  obtain ⟨v,off,t⟩ := l.get_touch con o
  have a : Scene G w p n v := ⟨l,off,t⟩
  by_cases yw : p 0 = w
  · have xw : p n ≠ w := by
      rw [← yw]
      exact a.ne le_rfl (Nat.zero_le n) (by have := a.len; omega)
    exact a.back.done g (by simpa [rev] using xw)
  exact a.done g yw
end Wow190

theorem Conjectures.WrittenOnTheWall.LeafBoundTraceability : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
        (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      (∀ (T : SimpleGraph V) [DecidableRel T.Adj], T ≤ G → T.IsTree →
        ∀ u v : V, u ≠ v →
          (Finset.univ.filter (fun x : V => T.degree x = 1)).card + 1 ≤
            2 * max (G.degree u) (G.degree v)) →
      ∃ u v : V, ∃ w : G.Walk u v, w.IsHamiltonian) := by
  intro V _ _ _ G _ con hyp
  exact Wow190.trace con hyp
