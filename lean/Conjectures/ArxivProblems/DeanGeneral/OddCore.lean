import Conjectures.ArxivProblems.DeanGeneral.Separations

/- Open Math Agents #103669, jeongminl and contributors, Apache 2.0.
   Ported to the finite graph statement. -/

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tetragonal_neighbor_bound {m : ℕ} {f : ℕ → V} (p : BoundaryOrder G (2*m) f)
    (color : G.Coloring Bool) (v : V) :
    (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ m := by
  let A := (range (2*m)).filter (fun i => G.Adj v (f i))
  have sub : G.neighborFinset v ∩ (range (2*m)).image f ⊆ A.image f := by
    intro w h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩,rfl⟩
  have noPair (i : ℕ) (hi : i+1<2*m) (a : G.Adj v (f i)) (b : G.Adj v (f (i+1))) : False := by
    have c := color.valid (p.step i hi)
    have ac := color.valid a
    have bc := color.valid b
    cases h₁ : color v <;> cases h₂ : color (f i) <;> cases h₃ : color (f (i+1)) <;> simp_all
  have half : Set.InjOn (fun i : ℕ => i/2) (A : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨ir,ei⟩ := mem_filter.mp hi
    obtain ⟨jr,ej⟩ := mem_filter.mp hj
    have h₁ := mem_range.mp ir
    have h₂ := mem_range.mp jr
    change i/2=j/2 at eq
    rcases lt_trichotomy i j with lt|e|lt
    · have e : j=i+1 := by omega
      exact (noPair i (by omega) ei (e ▸ ej)).elim
    · exact e
    · have e : i=j+1 := by omega
      exact (noPair j (by omega) ej (e ▸ ei)).elim
  have h : A.image (fun i => i/2) ⊆ range m := by
    intro a h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  have ct := card_le_card h
  rw [card_image_of_injOn half,card_range] at ct
  exact (card_le_card sub).trans (card_image_le.trans ct)

theorem tetragonal_pivot_closes {m k L : ℕ} (odd : Odd k) (hm : 3 ≤ m)
    (safe : 5 ≤ k-L) (balance : L+2 ≤ m) (color : G.Coloring Bool) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (C : Finset V) (M : Set V) (r : V)
    (memC : ∀ v, v ∈ C ↔ v ∈ vertexSet f (2*m))
    (sep : Disjoint M (C : Set V)) (outside : ∀ v ≠ r, ∃ w ∈ M, G.Adj v w)
    {u : V} (um : u ∈ M) (pos : 1 ≤ (G.neighborFinset u ∩ C).card)
    (b : (G.neighborFinset u ∩ C).card ≤ L)
    (F : ∀ w ∈ M, u ≠ w → Admissible (Through G u w M) (k-(G.neighborFinset u ∩ C).card-1)) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  have member {i : ℕ} (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  obtain ⟨t,ht⟩ := card_pos.mp pos
  obtain ⟨ut,tc⟩ := mem_inter.mp ht
  obtain ⟨i,hi,e⟩ := (memC _).mp tc
  let g := fun j => f ((j+i) % (2*m))
  have Q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have sub (j : ℕ) : g j ∈ C := member (Nat.mod_lt _ (by omega))
  have eu : G.Adj u (g 0) := by simpa [g,Nat.mod_eq_of_lt hi,e] using (G.mem_neighborFinset _ _).mp ut
  have pick : ∃ j, (j=1 ∨ j=2*m-1) ∧ g j ≠ r := by
    by_cases h : g 1=r
    · exact ⟨2*m-1,Or.inr rfl,fun eq => by
        have := Q.boundary.inj 1 (by omega) (2*m-1) (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨1,Or.inl rfl,h⟩
  obtain ⟨j,hj,jr⟩ := pick
  obtain ⟨w,wm,ew⟩ := outside _ jr
  have edge : G.Adj (g 0) (g j) := by
    rcases hj with eq|eq
    · exact eq ▸ Q.boundary.step 0 (by omega)
    · exact eq ▸ Q.boundary.close.symm
  have ne : u ≠ w := by
    intro eq
    have h := color.valid edge
    have h₁ := color.valid eu
    have h₂ := color.valid (eq ▸ ew.symm : G.Adj u (g j))
    cases a : color u <;> cases b : color (g 0) <;> cases c : color (g j) <;> simp_all
  have outer := F w wm ne
  let X := {z | z ∈ Through G u w (C : Set V) ∧ 3 ≤ z}
  have inner : Admissible X ((m-2)+2) := by
    refine ⟨3,2,Or.inr rfl,fun z hz => ?_⟩
    have allowed : PairRange (2*m) 2 (j-0) (2*z+1) := by
      unfold PairRange
      rcases hj with eq|eq <;> rw [eq,Nat.sub_zero] <;> omega
    have path := Q.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega) allowed
    have inc : vertexSet g (2*m) ⊆ (C : Set V) := by
      rintro v ⟨i,_,rfl⟩
      exact sub i
    obtain ⟨t,ht,len,T⟩ := with_attachments (path.enlarge inc) eu ew.symm
      (Set.disjoint_left.mp sep um) (Set.disjoint_left.mp sep wm) ne
    exact ⟨⟨t,ht,len.trans (by omega),T⟩,by omega⟩
  have ext : Admissible (Through G u w M) ((k-L-3)+2) := by
    obtain ⟨s,d,step,R⟩ := outer
    exact ⟨s,d,step,fun i hi => R i (by change (G.neighborFinset u ∩ C).card ≤ L at b; omega)⟩
  obtain ⟨s,d,step,R⟩ := add_admissible ext inner (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne sep ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible odd ⟨s,d,step,fun i hi => R i (by omega)⟩

theorem bipartite_connected_tetragonal_core_except {m k L : ℕ} (odd : Odd k)
    (hm : 3 ≤ m) (mk : m < k) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (safe : 5 ≤ k-L) (balance : L+2 ≤ m)
    (weak : IsWeak G k) (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (limited : ∀ v ∉ vertexSet f (2*m), v ≠ r → (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ L)
    (connected : (G.induce (vertexSet f (2*m))ᶜ).Connected) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let M := (vertexSet f (2*m))ᶜ
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have member {i : ℕ} (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  have outside (v : V) (vr : v ≠ r) : ∃ w ∈ M, G.Adj v w := by
    by_contra! no
    have sub : G.neighborFinset v ⊆ G.neighborFinset v ∩ C := by
      intro w e
      exact mem_inter.mpr ⟨e,by by_contra h; exact no w (fun hv => h ((memC w).mpr hv)) ((G.mem_neighborFinset _ _).mp e)⟩
    have b := (card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color v)
    rw [card_neighborFinset_eq_degree] at b
    have := high v vr
    omega
  have large : ∃ w ∈ M, w ≠ r := by
    by_cases hr : r ∈ M
    · have nr (i : ℕ) (hi : i<2*m) : f i ≠ r := fun e => hr ⟨i,hi,e⟩
      obtain ⟨a,ha,ea⟩ := outside (f 0) (nr 0 (by omega))
      obtain ⟨b,hb,eb⟩ := outside (f 1) (nr 1 (by omega))
      by_cases ar : a=r
      · refine ⟨b,hb,fun br => ?_⟩
        have h := color.valid (p.boundary.step 0 (by omega))
        have h₁ := color.valid (ar ▸ ea : G.Adj (f 0) r)
        have h₂ := color.valid (br ▸ eb : G.Adj (f 1) r)
        cases t : color r <;> cases x : color (f 0) <;> cases y : color (f 1) <;> simp_all
      · exact ⟨a,ha,ar⟩
    · obtain ⟨a⟩ := connected.nonempty
      exact ⟨a.val,a.property,fun e => hr (e ▸ a.property)⟩
  have sep : Disjoint M (C : Set V) := Set.disjoint_left.mpr (fun v vm vc => vm ((memC _).mp vc))
  obtain ⟨u,um,ur,pos,F⟩ := component_pivot_away_from_exception G C (f 0) (member (by omega))
    (two_connected G weak) (k := k) (L := L) (by omega) r high M connected sep
    (fun _ _ w hw _ => (memC _).mpr (by by_contra h; exact hw h)) large (fun v hv vr => limited v hv vr)
    (fun j _ hj => paths _ (by omega))
  exact tetragonal_pivot_closes odd hm safe balance color p C M r memC sep outside um pos
    (limited u um ur) F

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem close_near_ports {m k L h j : ℕ} (odd : Odd k) (safe : 5 ≤ k-L)
    (balance : L+h+1 ≤ m) (near : h=1 ∨ h=2) (index : j=h ∨ j=2*m-h)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) {M : Set V}
    (dis : Disjoint M (vertexSet f (2*m))) {u w : V} (um : u ∈ M) (wm : w ∈ M)
    (ne : u ≠ w) (left : G.Adj u (f 0)) (right : G.Adj w (f j))
    (outer : Admissible (Through G u w M) (k-L-1)) : ∃ z ∈ G.cycleLengths, k ∣ z := by
  let X := {l | l ∈ Through G u w (vertexSet f (2*m)) ∧ 3 ≤ l}
  have inner : Admissible X ((m-h-1)+2) := by
    refine ⟨h+2,2,Or.inr rfl,fun i hi => ?_⟩
    have len : PairRange (2*m) 2 (j-0) (h+2*i) := by
      unfold PairRange
      rcases index with e|e <;> rw [e,Nat.sub_zero] <;> omega
    have q := p.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega) len
    obtain ⟨t,ht,lt,T⟩ := with_attachments q left right (Set.disjoint_left.mp dis um)
      (Set.disjoint_left.mp dis wm) ne
    exact ⟨⟨t,ht,lt.trans (by omega),T⟩,by omega⟩
  have eq : k-L-1=(k-L-3)+2 := by omega
  rw [eq] at outer
  obtain ⟨a,d,step,F⟩ := add_admissible outer inner (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne dis ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible odd ⟨a,d,step,fun i hi => F i (by omega)⟩

theorem bipartite_tetragonal_last_component {m k : ℕ} (hk : 7 ≤ k) (odd : Odd k)
    (hm : 3 ≤ m) (mk : m<k) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (two : IsTwoConn G) (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (ro : r ∉ vertexSet f (2*m))
    (M : Set V) [DecidablePred (· ∈ M)] (con : (G.induce M).Connected)
    (dis : Disjoint M (vertexSet f (2*m))) (rm : r ∉ M)
    (cover : ∀ v ∉ vertexSet f (2*m), v ≠ r → v ∈ M)
    (isolated : ∀ v ∈ M, ¬ G.Adj v r)
    (limited : ∀ v ∈ M, (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ min 2 (m-2)) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have sep : Disjoint M (C : Set V) := Set.disjoint_left.mpr
    (fun v vm vc => Set.disjoint_left.mp dis vm ((memC v).mp vc))
  have bd (v : V) (vm : v ∈ M) (w : V) (wo : w ∉ M) (e : G.Adj v w) : w ∈ C := by
    apply (memC w).mpr
    by_contra miss
    exact wo (cover w miss (fun eq => isolated v vm (eq ▸ e)))
  obtain ⟨v⟩ := con.nonempty
  obtain ⟨u,um,pos,F⟩ := component_pivot_at_reduced_degree G C (f 0)
    ((memC _).mpr ⟨0,by omega,rfl⟩) two (k := k) (L := min 2 (m-2)) (by omega) r high M con
    sep bd ⟨v.val,v.property,fun e => rm (e ▸ v.property)⟩ (fun w wm _ => limited w wm)
    (fun j _ hj => paths _ (by omega))
  have loss := limited u um
  change (G.neighborFinset u ∩ C).card ≤ min 2 (m-2) at loss
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨ez,zc⟩ := mem_inter.mp hz
  obtain ⟨i,hi,ei⟩ := (memC z).mp zc
  let g := fun j => f ((j+i) % (2*m))
  have q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have inc : vertexSet g (2*m) ⊆ vertexSet f (2*m) := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have gc (j : ℕ) : g j ∈ C := (memC _).mpr ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have eu : G.Adj u (g 0) := by simpa [g,Nat.mod_eq_of_lt hi,ei] using (G.mem_neighborFinset _ _).mp ez
  have exterior (j : ℕ) (good : m+2 ≤ k ∨ color (g j)=color r) : ∃ w ∈ M, G.Adj w (g j) := by
    by_contra! no
    have jr : g j ≠ r := fun e => ro ((memC _).mp (e ▸ gc j))
    have d := high _ jr
    let N := G.neighborFinset (g j)
    have sub : N ⊆ insert r (N ∩ C) := by
      intro w hw
      by_cases e : w=r
      · simp [e]
      apply mem_insert_of_mem
      refine mem_inter.mpr ⟨hw,?_⟩
      by_contra off
      exact no w (cover w (fun h => off ((memC _).mpr h)) e) ((G.mem_neighborFinset _ _).mp hw).symm
    have b := tetragonal_neighbor_bound p.boundary color (g j)
    change (N ∩ C).card ≤ m at b
    change k ≤ N.card at d
    rcases good with small|same
    · have := (card_le_card sub).trans (card_insert_le ..)
      omega
    · have fresh : r ∉ N := fun h => color.valid ((G.mem_neighborFinset _ _).mp h) same
      have s : N ⊆ N ∩ C := fun w hw => (mem_insert.mp (sub hw)).resolve_left (fun e => fresh (e ▸ hw))
      have := card_le_card s
      omega
  have finish (h j : ℕ) (near : h=1 ∨ h=2) (index : j=h ∨ j=2*m-h)
      (bal : min 2 (m-2)+h+1 ≤ m) (w : V) (wm : w ∈ M) (ne : u ≠ w) (ew : G.Adj w (g j)) :
      ∃ z ∈ G.cycleLengths, k ∣ z := by
    apply close_near_ports (L := min 2 (m-2)) odd (by omega) bal near index q (dis.mono_right inc) um wm ne eu ew
    obtain ⟨a,d,step,R⟩ := F w wm ne
    exact ⟨a,d,step,fun n hn => R n (by omega)⟩
  have diff := color.valid (q.boundary.step 0 (by omega))
  have bool_same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
    cases a <;> cases b <;> cases c <;> simp_all
  by_cases good : m+2 ≤ k ∨ color (g 1)=color r
  · obtain ⟨w,wm,ew⟩ := exterior 1 good
    exact finish 1 1 (Or.inl rfl) (Or.inl rfl) (by omega) w wm (fun eq =>
      diff (bool_same (color.valid eu).symm (color.valid (eq ▸ ew : G.Adj u (g 1))))) ew
  have zero : color (g 0)=color r := bool_same diff (fun e => good (Or.inr e))
  have twoColor := bool_same diff (color.valid (q.boundary.step 1 (by omega)))
  have lastEdge : G.Adj (g (2*m-2)) (g (2*m-1)) := by
    simpa only [show 2*m-2+1=2*m-1 by omega] using q.boundary.step (2*m-2) (by omega)
  have lastColor := bool_same (color.valid lastEdge) (color.valid q.boundary.close)
  have pick : ∃ j, (j=2 ∨ j=2*m-2) ∧ ¬ G.Adj u (g j) := by
    by_contra! no
    let N := G.neighborFinset u ∩ C
    have mem (j : ℕ) (e : G.Adj u (g j)) : g j ∈ N := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,gc _⟩
    have sub : {g 0,g 2,g (2*m-2)} ⊆ N := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem 0 eu,mem 2 (no 2 (Or.inl rfl)),mem _ (no _ (Or.inr rfl))⟩
    have inj (a b : ℕ) (ha : a<2*m) (hb : b<2*m) (ne : a ≠ b) : g a ≠ g b :=
      fun eq => ne (q.boundary.inj _ ha _ hb eq)
    have bound := card_le_card sub
    simp [inj 0 2 (by omega) (by omega) (by omega),inj 0 (2*m-2) (by omega) (by omega) (by omega),
      inj 2 (2*m-2) (by omega) (by omega) (by omega)] at bound
    change N.card ≤ min 2 (m-2) at loss
    omega
  obtain ⟨j,hj,notAdj⟩ := pick
  have same : color (g j)=color r := hj.elim (fun e => e ▸ twoColor.symm.trans zero) (fun e => e ▸ lastColor.trans zero)
  obtain ⟨w,wm,ew⟩ := exterior j (Or.inr same)
  exact finish 2 j (Or.inr rfl) hj (by omega) w wm (fun e => notAdj (e ▸ ew)) ew

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_core_except {m k L : ℕ} (hk : 7 ≤ k ∨ m+2 ≤ k) (odd : Odd k) (hm : 3 ≤ m) (mk : m < k)
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) (safe : 5 ≤ k-L) (balance : L+2 ≤ m)
    (twice : 2*L+3 ≤ k) (weak : IsWeak G k) (color : G.Coloring Bool)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (gap : m+2 ≤ k ∨ L ≤ 2)
    (limited : ∀ v ∉ vertexSet f (2*m), v ≠ r → (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ L) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let U := univ \ C
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have member {i : ℕ} (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  have memU (v : V) : v ∈ U ↔ v ∉ C := by simp [U]
  have outside (margin : m+2 ≤ k) (v : V) (vr : v ≠ r) : ∃ w ∈ U, w ≠ r ∧ G.Adj v w := by
    by_contra! no
    have sub : G.neighborFinset v ⊆ insert r (G.neighborFinset v ∩ C) := by
      intro w hw
      by_cases wc : w ∈ C
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hw,wc⟩)
      by_cases wr : w=r
      · simp [wr]
      · exact (no w ((memU _).mpr wc) wr ((G.mem_neighborFinset _ _).mp hw)).elim
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [card_neighborFinset_eq_degree] at h
    have b := tetragonal_neighbor_bound p.boundary color v
    change (G.neighborFinset v ∩ C).card ≤ m at b
    have := high v vr
    omega
  have ex : ∃ w ∈ U, w ≠ r := by
    by_contra! no
    have pick : ∃ i<2*m, f i ≠ r ∧ color (f i)=color r := by
      have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
        cases a <;> cases b <;> cases c <;> simp_all
      have e01 := color.valid (p.boundary.step 0 (by omega))
      have e12 := color.valid (p.boundary.step 1 (by omega))
      have e23 := color.valid (p.boundary.step 2 (by omega))
      have choose (i j : ℕ) (hi : i<2*m) (hj : j<2*m) (ne : i ≠ j) (h : color (f i)=color r)
          (h' : color (f j)=color r) : ∃ t<2*m, f t ≠ r ∧ color (f t)=color r := by
        by_cases eq : f i=r
        · exact ⟨j,hj,fun e => ne (p.boundary.inj _ hi _ hj (eq.trans e.symm)),h'⟩
        · exact ⟨i,hi,eq,h⟩
      by_cases h : color (f 0)=color r
      · exact choose 0 2 (by omega) (by omega) (by omega) h ((same e01 e12).symm.trans h)
      · have h' := same e01.symm h
        exact choose 1 3 (by omega) (by omega) (by omega) h' ((same e12 e23).symm.trans h')
    obtain ⟨i,_,ir,ci⟩ := pick
    have sub : G.neighborFinset (f i) ⊆ G.neighborFinset (f i) ∩ C := by
      intro v hv
      refine mem_inter.mpr ⟨hv,?_⟩
      by_contra vc
      exact color.valid ((G.mem_neighborFinset _ _).mp hv) ((no v ((memU _).mpr vc)) ▸ ci)
    have b := (card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color _)
    rw [card_neighborFinset_eq_degree] at b
    have := high _ ir
    omega
  obtain ⟨w,wu,wr⟩ := ex
  let M := compIn G U w
  have sep (a : V) : Disjoint (compIn G U a : Set V) (C : Set V) :=
    Set.disjoint_left.mpr (fun _ h => (memU _).mp (compIn_subset h))
  have sp (a : V) : Disjoint (compIn G U a : Set V) (vertexSet f (2*m)) :=
    Set.disjoint_left.mpr (fun v h c => Set.disjoint_left.mp (sep a) h ((memC _).mpr c))
  have boundary (a x : V) (xm : x ∈ compIn G U a) (y : V) (ym : y ∉ compIn G U a) (e : G.Adj x y) :
      y ∈ C := by by_contra miss; exact compIn_no_edge_out xm ((memU _).mpr miss) ym e
  have loss (a x : V) (xm : x ∈ compIn G U a) (xr : x ≠ r) : (G.neighborFinset x ∩ C).card ≤ L :=
    limited x (fun h => Set.disjoint_left.mp (sp a) xm h) xr
  have pivot (a : V) (au : a ∈ U) (ar : a ≠ r) := component_pivot_away_from_exception G C (f 0)
    (member (by omega)) (two_connected G weak) (k := k) (L := L) (by omega) r high
    (compIn G U a : Set V) (connected_induce_compIn au) (sep a) (boundary a)
    ⟨a,self_mem_compIn au,ar⟩ (fun x xm xr => loss a x xm xr) (fun j _ hj => paths _ (by omega))
  by_cases extra : ∃ a ∈ U, a ≠ r ∧ a ∉ M
  · obtain ⟨b,bu,br,bm⟩ := extra
    have dis : Disjoint (M : Set V) (compIn G U b : Set V) := by
      apply Set.disjoint_left.mpr
      intro a am ab
      obtain ⟨_,t,H⟩ := mem_compIn_iff.mp ab
      exact bm (walk_in_U_stays_in_compIn am t.reverse (fun v hv => H v (by simpa using hv)) b t.reverse.end_mem_support)
    have make (a : V) (au : a ∈ U) (ar : a ≠ r) : ComponentPaths G (compIn G U a : Set V) (2*m) f ((k-L-3)+2) := by
      obtain ⟨u,um,ur,pos,F⟩ := pivot a au ar
      obtain ⟨v,hv⟩ := card_pos.mp pos
      obtain ⟨uv,vc⟩ := mem_inter.mp hv
      have am := self_mem_compIn (G := G) au
      have sz : 2 ≤ (compIn G U a).card := by
        by_contra! one
        have sub : G.neighborFinset a ⊆ G.neighborFinset a ∩ C := by
          intro y hy
          have e := (G.mem_neighborFinset _ _).mp hy
          exact mem_inter.mpr ⟨hy,boundary a a am y (fun ym => e.ne (card_le_one.mp (by omega) _ am _ ym)) e⟩
        have h := (card_le_card sub).trans (loss a a am ar)
        rw [card_neighborFinset_eq_degree] at h
        have := high a ar
        omega
      apply component_paths_from_pivot (two_connected G weak) p.boundary _ (sp a)
        (fun x xm y ym e => (memC _).mp (boundary a x xm y ym e)) sz um
        (fun h => Set.disjoint_left.mp (sep a) h vc) ((G.mem_neighborFinset _ _).mp uv)
      intro t tm ne
      obtain ⟨s,d,step,R⟩ := F t tm ne
      have b := loss a u um ur
      exact ⟨s,d,step,fun i hi => R i (by omega)⟩
    obtain ⟨s,d,step,R⟩ := component_path_sum p.boundary dis (sp w) (sp b) (make w wu wr) (make b bu br)
    exact divisible_of_odd_admissible odd ⟨s,d,step,fun i hi => R i (by omega)⟩
  have cover (v : V) (vo : v ∉ vertexSet f (2*m)) (vr : v ≠ r) : v ∈ M := by
    by_contra off
    exact extra ⟨v,(memU _).mpr (fun vc => vo ((memC _).mp vc)),vr,off⟩
  by_cases margin : m+2 ≤ k
  · obtain ⟨u,um,ur,pos,F⟩ := pivot w wu wr
    apply tetragonal_pivot_closes odd hm safe balance color p C (M : Set V) r memC (sep w) _
      um pos (loss w u um ur) F
    intro x xr
    obtain ⟨y,yu,yr,e⟩ := outside margin x xr
    exact ⟨y,by by_contra off; exact extra ⟨y,yu,yr,off⟩,e⟩
  have hk7 := hk.resolve_right margin
  have light := gap.resolve_left margin
  by_cases outsideR : r ∈ U ∧ r ∉ M
  · exact bipartite_tetragonal_last_component hk7 odd hm mk paths (two_connected G weak) color p r high
      (fun c => (memU _).mp outsideR.1 ((memC _).mpr c)) M (connected_induce_compIn wu)
      (sp w) outsideR.2 cover (fun v vm e => (memU _).mp outsideR.1 (boundary w v vm r outsideR.2 e))
      (fun v vm => by have := loss w v vm (fun eq => outsideR.2 (eq ▸ vm)); change (G.neighborFinset v ∩ C).card ≤ min 2 (m-2); omega)
  · have eq : (M : Set V)=(vertexSet f (2*m))ᶜ := by
      ext v
      refine ⟨fun vm => Set.disjoint_left.mp (sp w) vm,fun vo => ?_⟩
      by_cases vr : v=r
      · subst v
        by_contra off
        exact outsideR ⟨(memU _).mpr (fun h => vo ((memC _).mp h)),off⟩
      · exact cover v vo vr
    apply bipartite_connected_tetragonal_core_except odd hm mk paths safe balance weak color p r high limited
    rw [← eq]
    exact connected_induce_compIn wu

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanSeparations DeanBlocks DeanProgressions Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

abbrev Nodes (M : Finset V) := Bool ⊕ {v // v ∈ M}

def groupAdj (G : SimpleGraph V) (M : Finset V) (side : V → Bool) : Nodes M → Nodes M → Prop
  | .inl _, .inl _ => False
  | .inr x, .inr y => G.Adj x.val y.val
  | .inl c, .inr y | .inr y, .inl c => ∃ t ∉ M, side t=c ∧ G.Adj t y.val

def groups (G : SimpleGraph V) (M : Finset V) (side : V → Bool) : SimpleGraph (Nodes M) where
  Adj := groupAdj G M side
  symm := ⟨fun i j => by cases i <;> cases j <;> intro e <;> first | exact e | exact e.symm⟩
  loopless := ⟨fun i => by cases i <;> intro e <;> first | exact e | exact e.ne rfl⟩

def project (M : Finset V) (side : V → Bool) (v : V) : Nodes M :=
  if h : v ∈ M then .inr ⟨v,h⟩ else .inl (side v)

theorem lift_group_path {M : Finset V} {side : V → Bool}
    (p : (groups G M side).Walk (.inl false) (.inl true)) (hp : p.IsPath) :
    ∃ a ∉ M, ∃ b ∉ M, side a=false ∧ side b=true ∧ (∃ u ∈ M, G.Adj a u) ∧ (∃ v ∈ M, G.Adj b v) ∧
      p.length ∈ Through G a b (M : Set V) := by
  classical
  let H := groups G M side
  have notnil : ¬p.Nil := Walk.not_nil_of_ne (by simp : (Sum.inl false : Nodes M) ≠ .inl true)
  have arm {z : Nodes M} {s : Bool} (e : H.Adj (.inl s) z) :
      ∃ a ∉ M, side a=s ∧ ∃ t : {v // v ∈ M}, z=.inr t ∧ G.Adj a t.val := by
    cases z with
    | inl _ => exact e.elim
    | inr t =>
      obtain ⟨a,am,sa,et⟩ := e
      exact ⟨a,am,sa,t,rfl,et⟩
  obtain ⟨a,am,sa,u,he,au⟩ := arm (p.adj_snd notnil)
  obtain ⟨b,bm,sb,v,he',bv⟩ := arm (p.adj_penultimate notnil).symm
  let rep : Nodes M → V := Sum.elim (fun c => if c then b else a) Subtype.val
  have retract (i : Nodes M) : project M side (rep i)=i := by
    cases i with
    | inl c => cases c <;> simp [rep,project,am,bm,sa,sb]
    | inr t => simp [rep,project,t.property]
  have inject := Function.LeftInverse.injective retract
  let K := G.comap rep
  have root {c : Bool} {z : Nodes M} (mem : s(Sum.inl c,z) ∈ p.edges) : K.Adj (.inl c) z := by
    cases c
    · have eq := (hp.eq_snd_of_mem_edges mem).trans he
      exact eq ▸ au
    · have eq := (hp.eq_penultimate_of_mem_edges mem).trans he'
      exact eq ▸ bv
  have allowed (e : Sym2 (Nodes M)) (h : e ∈ p.edges) : e ∈ K.edgeSet := by
    induction e using Sym2.ind with | _ i j =>
      cases i with
      | inl c => exact root h
      | inr x =>
        cases j with
        | inl c => exact (root (Sym2.eq_swap ▸ h)).symm
        | inr y => exact (p.adj_of_mem_edges h : H.Adj (.inr x) (.inr y))
  let lift : K →g G := ⟨rep,fun h => h⟩
  let t := (p.transfer K allowed).map lift
  have ht : (p.transfer K allowed).IsPath := by
    rw [Walk.isPath_def,Walk.support_transfer]
    exact hp.support_nodup
  refine ⟨a,am,b,bm,sa,sb,⟨u.val,u.property,au⟩,⟨v.val,v.property,bv⟩,t,ht.map inject,(Walk.length_map (f := lift) (p := p.transfer K allowed)).trans (p.length_transfer allowed),?_⟩
  intro z hz
  change z ∈ ((p.transfer K allowed).map lift).support at hz
  rw [Walk.support_map,List.mem_map] at hz
  obtain ⟨w,_,rfl⟩ := hz
  cases w with
  | inl c => cases c <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  | inr t => exact Or.inr (Or.inr t.property)

theorem project_step {M : Finset V} {side : V → Bool} {u v : V} (e : G.Adj u v) :
    let H := addEdge (groups G M side) (.inl false) (.inl true)
    project M side u=project M side v ∨ H.Adj (project M side u) (project M side v) := by
  dsimp only
  by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
  · exact Or.inr (Or.inl (by rw [project,dite_eq_left hu,project,dite_eq_left hv]; exact e))
  · simp only [project,dite_eq_left hu,dite_eq_right hv]
    exact Or.inr (Or.inl ⟨v,hv,rfl,e.symm⟩)
  · simp only [project,dite_eq_right hu,dite_eq_left hv]
    exact Or.inr (Or.inl ⟨u,hu,rfl,e⟩)
  · simp only [project,dite_eq_right hu,dite_eq_right hv]
    cases c : side u <;> cases d : side v
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨by simp,Or.inr ⟨rfl,rfl⟩⟩)
    · exact Or.inl rfl

theorem follow_group {A B : Type} {H : SimpleGraph A} {D : SimpleGraph B}
    (f : A → B) (step : ∀ {a b}, H.Adj a b → f a=f b ∨ D.Adj (f a) (f b))
    {a b : A} (hr : H.Reachable a b) : D.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | cons e _ ih =>
    rcases step e with eq|h
    · exact eq ▸ ih
    · exact h.reachable.trans ih

theorem grouped_two_connected {M : Finset V} (side : V → Bool)
    (two : IsTwoConn G) (conn : (G.induce (M : Set V)).Connected)
    (active : ∀ s, ∃ u ∈ M, ∃ v ∉ M, side v=s ∧ G.Adj v u) :
    IsTwoConn (addEdge (groups G M side) (.inl false) (.inl true)) := by
  classical
  let H := addEdge (groups G M side) (.inl false) (.inl true)
  let F := project M side
  have onto (s : Nodes M) : ∃ v, F v=s := by
    cases s with
    | inl s => obtain ⟨_,_,v,vm,sv,_⟩ := active s; exact ⟨v,by simp [F,project,vm,sv]⟩
    | inr u => exact ⟨u.val,by simp [F,project,u.property]⟩
  constructor
  · apply @Connected.mk _ H _ ⟨.inl false⟩
    intro x y
    obtain ⟨a,ha⟩ := onto x
    obtain ⟨b,hb⟩ := onto y
    exact ha ▸ hb ▸ follow_group F (fun e => project_step e) (two.1 a b)
  · intro r
    let D := H.induce {z | z ≠ r}
    cases r with
    | inl s =>
      let other : {z : Nodes M // z ≠ .inl s} := ⟨.inl (!s),by cases s <;> simp⟩
      let emb : (G.induce (M : Set V)) →g D :=
        ⟨fun v => ⟨.inr v,by simp⟩,fun e => Or.inl e⟩
      obtain ⟨a,am,b,bm,bs,e⟩ := active (!s)
      let A : {v // v ∈ M} := ⟨a,am⟩
      have link : D.Adj other (emb A) := Or.inl ⟨b,bm,bs,e⟩
      have reach (v : {z : Nodes M // z ≠ .inl s}) : D.Reachable other v := by
        obtain ⟨i,hi⟩ := v
        cases i with
        | inl b =>
          have eq : b=(!s) := by cases b <;> cases s <;> simp_all
          exact (show other=⟨.inl b,hi⟩ from Subtype.ext (congrArg Sum.inl eq.symm)) ▸ Reachable.refl other
        | inr x => exact link.reachable.trans ((conn A x).map emb)
      exact @Connected.mk _ D (fun a b => (reach a).symm.trans (reach b)) ⟨other⟩
    | inr r =>
      let f (v : {x : V // x ≠ r.val}) : {z : Nodes M // z ≠ .inr r} :=
        ⟨F v.val,by
          dsimp [F,project]
          split_ifs with vm
          · intro eq
            exact v.property (congrArg Subtype.val (Sum.inr.inj eq))
          · simp⟩
      have sur (w : {z : Nodes M // z ≠ .inr r}) : ∃ v, f v=w := by
        obtain ⟨a,eq⟩ := onto w.val
        have ar : a ≠ r.val := by
          rintro rfl
          exact w.property (eq.symm.trans (by simp [F,project,r.property]))
        exact ⟨⟨a,ar⟩,Subtype.ext eq⟩
      have step {u v : {x : V // x ≠ r.val}} (e : (G.induce {x | x ≠ r.val}).Adj u v) :
          f u=f v ∨ D.Adj (f u) (f v) := (project_step (M := M) (side := side) e).imp Subtype.ext id
      apply @Connected.mk _ D _ ⟨⟨.inl false,by simp⟩⟩
      intro x y
      obtain ⟨a,ha⟩ := sur x
      obtain ⟨b,hb⟩ := sur y
      exact ha ▸ hb ▸ follow_group f step ((two.2 r.val) a b)

theorem rooted_boundary_groups [Fintype V] [DecidableRel G.Adj] (M : Finset V) (side : V → Bool)
    (two : IsTwoConn G) (conn : (G.induce (M : Set V)).Connected) (size : 2 ≤ M.card)
    (active : ∀ s, ∃ u ∈ M, ∃ v ∉ M, side v=s ∧ G.Adj v u)
    (unique : ∀ u ∈ M, ∀ a ∉ M, ∀ b ∉ M, G.Adj u a → G.Adj u b → side a=side b → a=b)
    {k : ℕ} (rooted : RootedPathTheorem k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) :
    ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<k-1, ∃ x ∉ M, ∃ y ∉ M,
      side x=false ∧ side y=true ∧ (∃ u ∈ M, G.Adj x u) ∧ (∃ v ∈ M, G.Adj y v) ∧
      a+d*i ∈ Through G x y (M : Set V) := by
  classical
  let H := groups G M side
  have ht := grouped_two_connected side two conn active
  have lower (u : {v // v ∈ M}) : G.degree u.val ≤ H.degree (.inr u) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn (project M side)
    · intro w hw
      apply (H.mem_neighborFinset _ _).mpr
      have e := (G.mem_neighborFinset _ _).mp hw
      by_cases wm : w ∈ M
      · rw [project,dite_eq_left wm]; exact e
      · simp only [project,dite_eq_right wm]
        exact ⟨w,wm,rfl,e.symm⟩
    · intro a ha b hb eq
      by_cases am : a ∈ M <;> by_cases bm : b ∈ M
      · simp only [project,dite_eq_left am,dite_eq_left bm,Sum.inr.injEq] at eq
        exact congrArg Subtype.val eq
      · simp [project,am,bm] at eq
      · simp [project,am,bm] at eq
      · simp only [project,dite_eq_right am,dite_eq_right bm,Sum.inl.injEq] at eq
        exact unique _ u.property _ am _ bm ((G.mem_neighborFinset _ _).mp ha)
          ((G.mem_neighborFinset _ _).mp hb) eq
  have sz : 4 ≤ Fintype.card (Nodes M) := by simp [Nodes]; omega
  obtain ⟨start,d,step,F⟩ := rooted H (.inl false) (.inl true) (by simp) sz ht.1 ht.2 (by
    intro u v uf ut vf vt uv
    cases u with
    | inl c => cases c <;> contradiction
    | inr a =>
      cases v with
      | inl c => cases c <;> contradiction
      | inr b =>
        by_cases ar : a.val=r
        · exact Or.inr ((high _ (fun br => uv (congrArg Sum.inr (Subtype.ext (ar.trans br.symm))))).trans (lower b))
        · exact Or.inl ((high _ ar).trans (lower a)))
  refine ⟨start,d,step,fun i hi => ?_⟩
  obtain ⟨w,hp,len,_⟩ := F i hi
  simpa only [← len] using lift_group_path w hp

theorem odd_cycles_from_boundary_groups [Fintype V] [DecidableRel G.Adj]
    (M : Finset V) (side : V → Bool) (two : IsTwoConn G) (conn : (G.induce (M : Set V)).Connected)
    (size : 2 ≤ M.card) (active : ∀ s, ∃ u ∈ M, ∃ v ∉ M, side v=s ∧ G.Adj v u)
    (unique : ∀ u ∈ M, ∀ a ∉ M, ∀ b ∉ M, G.Adj u a → G.Adj u b → side a=side b → a=b)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    {C : Set V} (dis : Disjoint (M : Set V) C) (c : ℕ)
    (core : ∀ x ∉ M, ∀ y ∉ M, side x=false → side y=true →
      (∃ u ∈ M, G.Adj x u) → (∃ v ∈ M, G.Adj y v) →
      c ∈ Through G x y C ∧ c+2 ∈ Through G x y C) : ∃ z ∈ G.cycleLengths, k ∣ z := by
  obtain ⟨a,d,step,R⟩ := rooted_boundary_groups M side two conn size active unique rooted r high
  let Z := insert 2 G.cycleLengths
  have both (i : ℕ) (hi : i<k-1) : a+d*i+c ∈ Z ∧ a+d*i+(c+2) ∈ Z := by
    obtain ⟨x,xm,y,ym,sx,sy,ex,ey,P⟩ := R i hi
    have ne : x ≠ y := by rintro rfl; simp_all
    obtain ⟨s,t⟩ := core x xm y ym sx sy ex ey
    exact ⟨sum_through ne dis P s,sum_through ne dis P t⟩
  obtain ⟨z,hz,hkz⟩ := divisible_of_odd_admissible (S := Z) ho (by
    refine ⟨a+c,d,step,fun i hi => ?_⟩
    by_cases small : i<k-1
    · convert (both i small).1 using 1; omega
    · rcases step with rfl|rfl
      · convert (both (i-2) (by omega)).2 using 1; omega
      · convert (both (i-1) (by omega)).2 using 1; omega)
  refine ⟨z,hz.resolve_left (fun h => ?_),hkz⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) (show k ∣ 2 from h ▸ hkz)
  omega

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanRootCores DeanSeparations DeanBlocks DeanWeak DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem grouped_in_core {M K : Finset V} (two : IsTwoConn G)
    (conn : (G.induce (M : Set V)).Connected) (size : 2 ≤ M.card) (dis : Disjoint M K)
    (boundary : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ K)
    (loss : ∀ v ∈ M, (G.neighborFinset v ∩ K).card ≤ 1)
    {B : Finset V} (active : ∀ s : Bool, ∃ u ∈ M, ∃ t ∈ K, decide (t ∈ B)=s ∧ G.Adj t u)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    {c : ℕ} (core : ∀ x ∈ K, ∀ y ∈ K, x ∉ B → y ∈ B →
      (∃ u ∈ M, G.Adj x u) → (∃ v ∈ M, G.Adj y v) →
      ∀ i<2, PathIn G (K : Set V) x y (c+2*i)) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  refine odd_cycles_from_boundary_groups M (fun v => decide (v ∈ B)) two conn size ?_ ?_ hk ho
    rooted r high (Finset.disjoint_coe.mpr dis) c ?_
  · intro s
    obtain ⟨u,um,t,tk,h,e⟩ := active s
    exact ⟨u,um,t,fun tm => Finset.disjoint_left.mp dis tm tk,h,e⟩
  · intro u hu a ao b bo ua ub _
    exact card_le_one.mp (loss u hu) _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ua,boundary u hu a ao ua⟩)
      _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ub,boundary u hu b bo ub⟩)
  · intro x xm y ym sx sy ex ey
    obtain ⟨u,um,xu⟩ := ex
    obtain ⟨v,vm,yv⟩ := ey
    have P := core x (boundary u um x xm xu.symm) y (boundary v vm y ym yv.symm)
      (by simpa using sx) (by simpa using sy) ⟨u,um,xu⟩ ⟨v,vm,yv⟩
    have run (i : ℕ) (hi : i<2) : c+2*i ∈ Through G x y (K : Set V) := by
      obtain ⟨t,ht,len,S⟩ := P i hi
      exact ⟨t,ht,len,fun z hz => Or.inr (Or.inr (S z hz))⟩
    exact ⟨by simpa using run 0 (by decide),by simpa using run 1 (by decide)⟩

theorem cut_at_pair {M K : Finset V} (two : IsTwoConn G)
    (dis : Disjoint M K) (large : 2 ≤ M.card) (big : 4 ≤ K.card) {x y : V}
    (xK : x ∈ K) (yK : y ∈ K) (ne : x ≠ y)
    (boundary : ∀ v ∈ M, ∀ a ∉ M, G.Adj v a → a=x ∨ a=y)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) : ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let S := insert x (insert y M)
  let T := univ \ M
  have xo : x ∉ M := fun h => Finset.disjoint_left.mp dis h xK
  have yo : y ∉ M := fun h => Finset.disjoint_left.mp dis h yK
  have hs : 4 ≤ S.card := by simp [S,card_insert_of_notMem,ne,xo,yo]; omega
  have ht := big.trans (card_le_card (show K ⊆ T from fun _ h => mem_sdiff.mpr
    ⟨mem_univ _,fun m => Finset.disjoint_left.mp dis m h⟩))
  have xm : x ∈ S := by simp [S]
  have ym : y ∈ S := by simp [S]
  have xt : x ∈ T := by simp [T,xo]
  have yt : y ∈ T := by simp [T,yo]
  apply odd_separator (by omega) ho rooted G two.1 two.2 r high (S := (S : Set V)) (T := (T : Set V))
    (by simpa using hs) (by simpa using ht) x y ne xm ym xt yt
  · intro a b e out
    have h := a.property
    change a.val ∈ insert x (insert y M) at h
    rcases mem_insert.mp h with h|h
    · exact Or.inl (Subtype.ext h)
    rcases mem_insert.mp h with h|h
    · exact Or.inr (Subtype.ext h)
    obtain h|h := boundary _ h b (fun m => out (mem_insert_of_mem (mem_insert_of_mem m))) e
    · exact (out (h ▸ xm)).elim
    · exact (out (h ▸ ym)).elim
  · intro a b e out
    have bm : b ∈ M := by by_contra h; exact out (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    exact (boundary b bm _ (mem_sdiff.mp a.property).2 e.symm).imp Subtype.ext Subtype.ext
  · intro a h t
    rcases mem_insert.mp h with h|h
    · exact Or.inl h
    rcases mem_insert.mp h with h|h
    · exact Or.inr h
    · exact ((mem_sdiff.mp t).2 h).elim

theorem odd_clean_biclique {X Y M : Finset V} (sides : Disjoint X Y) (sx : X.card=2) (sy : 2 ≤ Y.card)
    (join : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b) (two : IsTwoConn G)
    (conn : (G.induce (M : Set V)).Connected) (large : 2 ≤ M.card) (dis : Disjoint M (X ∪ Y))
    (bound : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X ∪ Y)
    (loss : ∀ v ∈ M, (G.neighborFinset v ∩ (X ∪ Y)).card ≤ 1)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let K := X ∪ Y
  have big : 4 ≤ K.card := by rw [card_union_of_disjoint sides,sx]; omega
  let attach (S : Finset V) := ∃ u ∈ M, ∃ t ∈ S, G.Adj t u
  have pairCut (S : Finset V) (sz : S.card=2) (sub : S ⊆ K)
      (only : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ S) : ∃ z ∈ G.cycleLengths, k ∣ z := by
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp sz
    exact cut_at_pair two dis large big (sub (eq ▸ mem_insert_self ..))
      (sub (eq ▸ mem_insert_of_mem (mem_singleton_self y))) ne
      (fun v vm w wm e => by simpa only [eq,mem_insert,mem_singleton] using only v vm w wm e) hk ho rooted r high
  by_cases aY : attach Y
  · by_cases aX : attach X
    · refine grouped_in_core (B := Y) two conn large dis bound loss ?_ hk ho rooted r high (c := 1) ?_
      · intro s
        cases s
        · obtain ⟨u,um,t,tx,e⟩ := aX
          exact ⟨u,um,t,mem_union_left _ tx,by simp [Finset.disjoint_left.mp sides tx],e⟩
        · obtain ⟨u,um,t,ty,e⟩ := aY
          exact ⟨u,um,t,mem_union_right _ ty,by simp [ty],e⟩
      · intro x xk y _ xy yy _ _ i hi
        have xx := (mem_union.mp xk).resolve_right xy
        let P : BicliqueCore G x (X.erase x) Y := ⟨notMem_erase _ _,xy,sides.mono (erase_subset ..) (fun _ h => h),
          fun a ha b hb => join a (by simpa [insert_erase xx] using ha) b hb⟩
        have path := P.odd_paths yy (i := i) (by rw [card_erase_of_mem xx,sx]; omega) (by omega)
        have eq : insert x (X.erase x ∪ Y)=K := by rw [← insert_union,insert_erase xx]
        simpa only [eq,Nat.add_comm 1] using path
    · have only (v : V) (vm : v ∈ M) (w : V) (wm : w ∉ M) (e : G.Adj v w) : w ∈ Y :=
        (mem_union.mp (bound v vm w wm e)).resolve_left (fun wx => aX ⟨v,vm,w,wx,e.symm⟩)
      by_cases sz : Y.card=2
      · exact pairCut Y sz (subset_union_right) only
      obtain ⟨u,um,t,ty,tu⟩ := aY
      have tm : t ∉ M := fun m => Finset.disjoint_left.mp dis m (mem_union_right _ ty)
      obtain ⟨a,ha⟩ := exists_mem_ne large u
      obtain ⟨b,hb,bt⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) t
      obtain ⟨v,vm,x,xm,y,ym,vu,xy,ux,vy⟩ := disjoint_attachment_edges two M um tm tu.symm
        ⟨a,ha⟩ ⟨b,fun m => Finset.disjoint_left.mp dis m (mem_union_right _ hb),bt⟩
      have xx := only u um x xm ux
      have yy := only v vm y ym vy
      refine grouped_in_core (B := {y}) two conn large dis bound loss ?_ hk ho rooted r high (c := 2) ?_
      · intro s
        cases s
        · exact ⟨u,um,x,mem_union_right _ xx,by simp [xy],ux.symm⟩
        · exact ⟨v,vm,y,mem_union_right _ yy,by simp,vy.symm⟩
      · intro a ak b bk ay by' ea eb i hi
        obtain ⟨w,wm,wa⟩ := ea
        have aa := only w wm a (fun h => Finset.disjoint_left.mp dis h ak) wa.symm
        obtain rfl := mem_singleton.mp by'
        have ba : b ≠ a := fun h => ay (mem_singleton.mpr h.symm)
        have ax : a ∉ X := Finset.disjoint_right.mp sides aa
        let P : BicliqueCore G a (Y.erase a) X := ⟨notMem_erase _ _,ax,
          sides.symm.mono (erase_subset ..) (fun _ h => h),fun s hs t ht =>
            (join t ht s (by simpa [insert_erase aa] using hs)).symm⟩
        have path := P.even_paths (mem_erase.mpr ⟨ba,yy⟩) (i := i)
          (by rw [card_erase_of_mem aa]; omega) (by omega)
        have eq : insert a (Y.erase a ∪ X)=K := by rw [← insert_union,insert_erase aa]; exact union_comm ..
        simpa only [eq,Nat.add_comm 2] using path
  · exact pairCut X sx subset_union_left (fun v vm w wm e =>
      (mem_union.mp (bound v vm w wm e)).resolve_right (fun wy => aY ⟨v,vm,w,wy,e.symm⟩))

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanWeak DeanBlocks DeanSeparations Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Biclique (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y

omit [Fintype V] [DecidableRel G.Adj] in
theorem square_seed (sq : 4 ∈ G.cycleLengths) :
    ∃ X Y : Finset V, X.card=2 ∧ Y.card=2 ∧ Biclique G X Y := by
  obtain ⟨f,p⟩ := ear_of_cycle (d := 2) sq
  have ne (i j : ℕ) (hi : i<4) (hj : j<4) (h : i ≠ j) : f i ≠ f j := fun e => h (p.boundary.inj _ hi _ hj e)
  have h₀ := p.boundary.step 0 (by decide)
  have h₁ := p.boundary.step 1 (by decide)
  have h₂ := p.boundary.step 2 (by decide)
  have h₃ : G.Adj (f 3) (f 0) := p.boundary.close
  refine ⟨{f 0,f 2},{f 1,f 3},card_pair (ne _ _ (by decide) (by decide) (by decide)),
    card_pair (ne _ _ (by decide) (by decide) (by decide)),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    simp only [mem_insert,mem_singleton] at hv hw
    rcases hv with h|h <;> rcases hw with g|g <;> exact (ne _ _ (by decide) (by decide) (by decide)) (h.symm.trans g)
  · intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | assumption | exact h₁.symm | exact h₃.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem six_square_of_extra {X Y : Finset V} (B : Biclique G X Y)
    (sx : X.card=2) (sy : 3 ≤ Y.card) {z : V} (zo : z ∉ X ∪ Y)
    {u v : V} (uy : u ∈ Y) (vy : v ∈ Y) (uv : u ≠ v) (zu : G.Adj z u) (zv : G.Adj z v) :
    ∃ f, EarPolygon G 2 6 f := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp sx
  have ax : a ∈ X := eq ▸ mem_insert_self ..
  have bx : b ∈ X := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨w,wy,wu⟩ := exists_mem_notMem_of_card_lt_card (s := {u,v}) (t := Y)
    (by rw [card_pair uv]; omega)
  simp only [mem_insert,mem_singleton,not_or] at wu
  let f : ℕ → V | 0 => a | 1 => v | 2 => z | 3 => u | 4 => b | _ => w
  have inj (i : ℕ) (hi : i<6) (j : ℕ) (hj : j<6) : f i=f j → i=j := by
    have zX (x : V) (hx : x ∈ X) : z ≠ x := fun e => zo (e ▸ mem_union_left _ hx)
    have zY (y : V) (hy : y ∈ Y) : z ≠ y := fun e => zo (e ▸ mem_union_right _ hy)
    have sep (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) : x ≠ y := fun e => Finset.disjoint_left.mp B.1 hx (e ▸ hy)
    have za := zX _ ax; have zb := zX _ bx; have zw := zY _ wy
    have au := sep _ ax _ uy; have av := sep _ ax _ vy; have aw := sep _ ax _ wy
    have bu := sep _ bx _ uy; have bv := sep _ bx _ vy; have bw := sep _ bx _ wy
    have haz := zu.ne; have hvz := zv.ne
    obtain ⟨wu,wv⟩ := wu
    interval_cases i <;> interval_cases j <;> simp_all [f,ne_comm]
  have av := B.2 _ ax _ vy
  have ub := (B.2 _ bx _ uy).symm
  have bw := B.2 _ bx _ wy
  have wa := (B.2 _ ax _ wy).symm
  have ua := (B.2 _ ax _ uy).symm
  have step (i : ℕ) (hi : i+1<6) : G.Adj (f i) (f (i+1)) := by
    have bound : i ≤ 4 := by omega
    interval_cases i <;> first | exact av | exact zv.symm | exact zu | exact ub | exact bw
  have base : BoundaryOrder G 2 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),fun i hi => step i (by omega),av.symm⟩
  have square : BoundaryOrder G 4 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),fun i hi => step i (by omega),ua⟩
  have hex : BoundaryOrder G 6 f := ⟨by decide,inj,step,wa⟩
  exact ⟨f,.grow (.grow (.edge base) square (fun _ _ => rfl)) hex (fun _ _ => rfl)⟩

theorem odd_weak_square_no_six {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k)
    (weak : IsWeak G k) (color : G.Coloring Bool) (square : 4 ∈ G.cycleLengths)
    (small : ∀ f, ¬ EarPolygon G 2 6 f) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  let P (n : ℕ) := ∃ X Y : Finset V, X.card=2 ∧ Y.card=n ∧ Biclique G X Y
  have seed : P 2 := square_seed square
  have base : 2 ≤ Fintype.card V := by
    obtain ⟨X,_,eq,_,_⟩ := seed
    exact eq ▸ card_le_univ X
  let n := Nat.findGreatest P (Fintype.card V)
  have sy' : 2 ≤ n := Nat.le_findGreatest base seed
  obtain ⟨X,Y,sx,sy,B⟩ := (Nat.findGreatest_spec base seed : P n)
  let K := X ∪ Y
  have maximum {S T : Finset V} (sz : S.card=2) (C : Biclique G S T) : T.card ≤ n :=
    Nat.le_findGreatest (card_le_univ T) (show P T.card from ⟨S,T,sz,rfl,C⟩)
  have noTri {x y z : V} (ex : G.Adj z x) (ey : G.Adj z y) : ¬ G.Adj x y := by
    intro xy
    have h := color.valid xy
    have hx := color.valid ex
    have hy := color.valid ey
    cases a : color x <;> cases b : color y <;> cases c : color z <;> simp_all
  have loss (z : V) (zo : z ∉ K) : (G.neighborFinset z ∩ K).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra uv
    obtain ⟨eu,uk⟩ := mem_inter.mp hu
    obtain ⟨ev,vk⟩ := mem_inter.mp hv
    have zu := (G.mem_neighborFinset _ _).mp eu
    have zv := (G.mem_neighborFinset _ _).mp ev
    rcases mem_union.mp uk with ux|uy <;> rcases mem_union.mp vk with vx|vy
    · have eq : ({u,v} : Finset V)=X := eq_of_subset_of_card_le
        (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ux vx) (by rw [card_pair uv,sx])
      have zx : z ∉ X := fun h => zo (mem_union_left _ h)
      have zy : z ∉ Y := fun h => zo (mem_union_right _ h)
      have C : Biclique G X (insert z Y) := by
        refine ⟨Finset.disjoint_left.mpr (fun a ha hb => (mem_insert.mp hb).elim
          (fun e => zx (e ▸ ha)) (Finset.disjoint_left.mp B.1 ha)),?_⟩
        intro a ha b hb
        rcases mem_insert.mp hb with rfl|by'
        · have hh := eq ▸ ha
          rw [mem_insert,mem_singleton] at hh
          exact hh.elim (fun e => e ▸ zu.symm) (fun e => e ▸ zv.symm)
        · exact B.2 _ ha _ by'
      have := maximum sx C
      rw [card_insert_of_notMem zy,sy] at this
      omega
    · exact noTri zu zv (B.2 _ ux _ vy)
    · exact noTri zv zu (B.2 _ vx _ uy)
    · by_cases big : 3 ≤ Y.card
      · obtain ⟨g,h⟩ := six_square_of_extra B sx big zo uy vy uv zu zv
        exact small g h
      have zx : z ∉ X := fun h => zo (mem_union_left _ h)
      have C : Biclique G {u,v} (insert z X) := by
        refine ⟨Finset.disjoint_left.mpr (fun a ha hb => ?_),?_⟩
        · have ay : a ∈ Y := (mem_insert.mp ha).elim (fun e => e ▸ uy) (fun e => (mem_singleton.mp e) ▸ vy)
          exact (mem_insert.mp hb).elim (fun e => zo (mem_union_right _ (e ▸ ay))) (fun h => Finset.disjoint_left.mp B.1 h ay)
        · intro a ha b hb
          simp only [mem_insert,mem_singleton] at ha
          rcases mem_insert.mp hb with rfl|bx
          · exact ha.elim (fun e => e ▸ zu.symm) (fun e => e ▸ zv.symm)
          · exact (B.2 _ bx _ (ha.elim (fun e => e ▸ uy) (fun e => e ▸ vy))).symm
      have h := maximum (card_pair uv) C
      rw [card_insert_of_notMem zx,sx] at h
      omega
  obtain ⟨r,high⟩ := second_degree G weak
  obtain ⟨x,xx⟩ := card_pos.mp (by omega : 0<X.card)
  obtain ⟨y,yy,yr⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) r
  have pick : ∃ w ∉ K, w ≠ r := by
    by_contra! all
    have sub : G.neighborFinset y ⊆ insert r X := by
      intro w hw
      by_cases wk : w ∈ K
      · rcases mem_union.mp wk with wx|wy
        · exact mem_insert_of_mem wx
        · exact (noTri (B.2 _ xx _ yy) (B.2 _ xx _ wy) ((G.mem_neighborFinset _ _).mp hw)).elim
      · simp [all w wk]
    have := (card_le_card sub).trans (card_insert_le ..)
    rw [card_neighborFinset_eq_degree,sx] at this
    have := high y yr
    omega
  obtain ⟨w,wo,wr⟩ := pick
  let U := univ \ K
  have wu : w ∈ U := mem_sdiff.mpr ⟨mem_univ _,wo⟩
  let M := compIn G U w
  have wm : w ∈ M := self_mem_compIn wu
  have dis : Disjoint M K := Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp (compIn_subset h)).2)
  have bd (v : V) (vm : v ∈ M) (a : V) (am : a ∉ M) (va : G.Adj v a) : a ∈ K := by
    by_contra miss
    exact compIn_no_edge_out vm (mem_sdiff.mpr ⟨mem_univ _,miss⟩) am va
  have lg : 2 ≤ M.card := by
    by_contra! one
    have sub : G.neighborFinset w ⊆ G.neighborFinset w ∩ K := by
      intro v hv
      have e := (G.mem_neighborFinset _ _).mp hv
      have vm : v ∉ M := fun h => e.ne (card_le_one.mp (by omega) _ wm _ h)
      exact mem_inter.mpr ⟨hv,bd w wm v vm e⟩
    have := (card_le_card sub).trans (loss w wo)
    rw [card_neighborFinset_eq_degree] at this
    have := high w wr
    omega
  exact odd_clean_biclique B.1 sx (by omega) B.2 (two_connected G weak) (connected_induce_compIn wu) lg
    dis bd (fun _ h => loss _ (Finset.disjoint_left.mp dis h)) (by omega) ho rooted r high

end DeanReduction

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem tetragonal_grow_last_spec {n f} (p : EarPolygon G 2 n f) {u v : V}
    (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n) (uv : G.Adj u v)
    (last : G.Adj (f (n-1)) u) (first : G.Adj v (f 0)) : ∃ g, EarPolygon G 2 (n+2) g ∧ (∀ i<n, g i=f i) ∧ g n=u ∧ g (n+1)=v := by
  let g := fun i => if i<n then f i else if i=n then u else v
  have hn := p.boundary.size
  have old (i : ℕ) (hi : i<n) : g i=f i := ite_eq_left hi
  have gu : g n=u := by simp [g]
  have gv : g (n+1)=v := by simp [g]
  have fu (i : ℕ) (hi : i<n) : f i ≠ u := fun h => uo ⟨i,hi,h⟩
  have fv (i : ℕ) (hi : i<n) : f i ≠ v := fun h => vo ⟨i,hi,h⟩
  refine ⟨g,.grow p ⟨by omega,?_,?_,?_⟩ (fun i hi => (old i hi).symm),old,gu,gv⟩
  · intro i hi j hj h
    have cases (a : ℕ) (ha : a<n+2) : a<n ∨ a=n ∨ a=n+1 := by omega
    rcases cases i hi with il|rfl|rfl <;> rcases cases j hj with jl|rfl|rfl
    · exact p.boundary.inj _ il _ jl (by simpa only [old _ il,old _ jl] using h)
    · exact (fu _ il (by simpa [old _ il,gu] using h)).elim
    · exact (fv _ il (by simpa [old _ il,gv] using h)).elim
    · exact (fu _ jl (by simpa [old _ jl,gu] using h.symm)).elim
    · rfl
    · exact (uv.ne (by simpa only [gu,gv] using h)).elim
    · exact (fv _ jl (by simpa [old _ jl,gv] using h.symm)).elim
    · exact (uv.ne (by simpa only [gu,gv] using h.symm)).elim
    · rfl
  · intro i hi
    by_cases lt : i+1<n
    · rw [old _ (by omega),old _ lt]
      exact p.boundary.step _ lt
    by_cases eq : i=n
    · simpa only [eq,gu,gv] using uv
    have e : i+1=n := by omega
    rw [old _ (by omega),e,gu,show i=n-1 by omega]
    exact last
  · rw [show n+2-1=n+1 by omega,gv,old _ (by omega)]
    exact first

theorem tetragonal_grow_on_edge {n f} (p : EarPolygon G 2 n f) {i : ℕ} (hi : i<n)
    {u v : V} (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n) (uv : G.Adj u v)
    (prev : G.Adj (f ((n-1+i) % n)) u) (here : G.Adj v (f i)) : ∃ g, EarPolygon G 2 (n+2) g := by
  have hn := p.boundary.size
  let g := fun j => f ((j+i) % n)
  have q : EarPolygon G 2 n g := .rotate p i hi (by intros; rfl)
  have inc : vertexSet g n ⊆ vertexSet f n := by
    rintro w ⟨j,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  obtain ⟨t,Q,_,_,_⟩ := tetragonal_grow_last_spec q (fun h => uo (inc h)) (fun h => vo (inc h)) uv prev
    (by simpa [g,Nat.mod_eq_of_lt hi] using here)
  exact ⟨t,Q⟩

theorem no_core_neighbors_beside_heavy [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    (maximal : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) {u v : V} (uo : u ∉ vertexSet f (2*m))
    (vo : v ∉ vertexSet f (2*m)) (uv : G.Adj u v)
    (heavy : m-1 ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card) :
    ∀ j<2*m, ¬ G.Adj v (f j) := by
  classical
  intro j hj vj
  let r := if j=0 then 2*m-1 else j-1
  have rb : r<2*m := by dsimp [r]; split <;> omega
  let g := fun i => f ((i+r) % (2*m))
  have Q : EarPolygon G 2 (2*m) g := .rotate p r rb (by intros; rfl)
  have one : g 1=f j := by
    dsimp [g,r]
    split_ifs with e
    · simp [e,show 1+(2*m-1)=2*m by omega]
    · rw [show 1+(j-1)=j by omega,Nat.mod_eq_of_lt hj]
  have inc : vertexSet g (2*m) ⊆ vertexSet f (2*m) := by
    rintro w ⟨i,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have freshU : u ∉ vertexSet g (2*m) := fun h => uo (inc h)
  have freshV : v ∉ vertexSet g (2*m) := fun h => vo (inc h)
  have ev : G.Adj v (g 1) := one ▸ vj
  have miss0 : ¬ G.Adj u (g 0) := by
    intro e
    obtain ⟨t,h⟩ := tetragonal_grow_on_edge Q (i := 1) (by omega) freshU freshV uv
      (by simpa only [show 2*m-1+1=2*m by omega,Nat.mod_self] using e.symm) ev
    exact maximal t h
  have miss2 : ¬ G.Adj u (g 2) := by
    intro e
    obtain ⟨t,h⟩ := tetragonal_grow_on_edge Q (i := 2) (by omega) freshV freshU uv.symm
      (by simpa only [show 2*m-1+2=1+2*m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<2*m)] using ev.symm) e
    exact maximal t h
  have same {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) : x=z := by cases x <;> cases y <;> cases z <;> simp_all
  have eq1 := same (color.valid uv) (color.valid ev)
  have eq3 := eq1.trans (same (color.valid (Q.boundary.step 1 (by omega))) (color.valid (Q.boundary.step 2 (by omega))))
  let A := (range (2*m)).filter (fun i => G.Adj u (g i))
  have lower (i : ℕ) (hi : i ∈ A) : 4 ≤ i := by
    have e := (mem_filter.mp hi).2
    by_contra! small
    interval_cases i
    · exact miss0 e
    · exact color.valid e eq1
    · exact miss2 e
    · exact color.valid e eq3
  have inj : Set.InjOn (fun i : ℕ => i/2) (A : Set ℕ) := by
    intro i hi j hj eq
    have ib := mem_range.mp (mem_filter.mp hi).1
    have jb := mem_range.mp (mem_filter.mp hj).1
    have a := color.valid (mem_filter.mp hi).2
    have b := color.valid (mem_filter.mp hj).2
    have sameClr : color (g i)=color (g j) := same a.symm b
    change i/2=j/2 at eq
    rcases lt_trichotomy i j with h|h|h
    · have e : j=i+1 := by omega
      exact (color.valid (Q.boundary.step i (by omega)) (e ▸ sameClr)).elim
    · exact h
    · have e : i=j+1 := by omega
      exact (color.valid (Q.boundary.step j (by omega)) (e ▸ sameClr.symm)).elim
  have trim : A.image (fun i => i/2) ⊆ range m \ {0,1} := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have ib := mem_range.mp (mem_filter.mp hi).1
    have il := lower i hi
    simp only [mem_sdiff,mem_range,mem_insert,mem_singleton,not_or]
    omega
  have ct := card_le_card trim
  have pair : ({0,1} : Finset ℕ) ⊆ range m := by simp only [insert_subset_iff,singleton_subset_iff,mem_range]; omega
  rw [card_image_of_injOn inj,card_sdiff_of_subset pair,card_range,card_pair (by decide : (0 : ℕ) ≠ 1)] at ct
  have imageSub : (range (2*m)).image g ⊆ (range (2*m)).image f := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt _ (by omega)),rfl⟩
  have cover : (range (2*m)).image g=(range (2*m)).image f := by
    apply eq_of_subset_of_card_le imageSub
    rw [card_image_of_injOn (fun a ha b hb => Q.boundary.inj _ (mem_range.mp ha) _ (mem_range.mp hb))]
    exact card_image_le
  have sub : G.neighborFinset u ∩ (range (2*m)).image f ⊆ A.image g := by
    intro a ha
    obtain ⟨e,ac⟩ := mem_inter.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (cover ▸ ac)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(G.mem_neighborFinset _ _).mp e⟩,rfl⟩
  have h := (card_le_card sub).trans card_image_le
  omega

theorem boundary_color_class_size [DecidableEq V] {m : ℕ} {f : ℕ → V}
    (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) (b : Bool) :
    (((range (2*m)).image f).filter (fun x => color x=b)).card ≤ m := by
  let A := (range (2*m)).filter (fun i => color (f i)=b)
  have sub : ((range (2*m)).image f).filter (fun x => color x=b) ⊆ A.image f := by
    intro x hx
    obtain ⟨xf,xb⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xf
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,xb⟩,rfl⟩
  have inj : Set.InjOn (fun i : ℕ => i/2) (A : Set ℕ) := by
    intro i hi j hj h
    obtain ⟨ir,ci⟩ := mem_filter.mp hi
    obtain ⟨jr,cj⟩ := mem_filter.mp hj
    have ib := mem_range.mp ir
    have jb := mem_range.mp jr
    change i/2=j/2 at h
    rcases lt_trichotomy i j with lt|eq|lt
    · have eq : j=i+1 := by omega
      exact (color.valid (p.step i (by omega)) (eq ▸ ci.trans cj.symm)).elim
    · exact eq
    · have eq : i=j+1 := by omega
      exact (color.valid (p.step j (by omega)) (eq ▸ cj.trans ci.symm)).elim
  have rangeBound : A.image (fun i => i/2) ⊆ range m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  have h := card_le_card rangeBound
  rw [card_image_of_injOn inj,card_range] at h
  exact ((card_le_card sub).trans card_image_le).trans h

end DeanPolygons

namespace DeanPolygons
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def RimEdge (f : ℕ → V) (n : ℕ) (x y : V) : Prop :=
  ∃ i<n, s(f i,f ((i+1) % n))=s(x,y)

theorem RimEdge.symm {f : ℕ → V} {n x y} (e : RimEdge f n x y) : RimEdge f n y x := by
  obtain ⟨i,hi,eq⟩ := e
  exact ⟨i,hi,eq.trans Sym2.eq_swap⟩

theorem rim_step {f : ℕ → V} {i n} (hi : i+1<n) : RimEdge f n (f i) (f (i+1)) :=
  ⟨i,by omega,by rw [Nat.mod_eq_of_lt hi]⟩

theorem rim_close {f : ℕ → V} {n} (hn : 0<n) : RimEdge f n (f (n-1)) (f 0) :=
  ⟨n-1,by omega,by simp only [show n-1+1=n by omega,Nat.mod_self]⟩

theorem shift_rim {n r : ℕ} (hr : r<n) {f : ℕ → V} {x y : V} (edge : RimEdge f n x y) :
    RimEdge (fun i => f ((i+r) % n)) n x y := by
  obtain ⟨i,hi,e⟩ := edge
  let j := if r ≤ i then i-r else n-r+i
  have jb : j<n := by dsimp [j]; split <;> omega
  have pos : (j+r) % n=i := by
    dsimp [j]; split
    · rw [show i-r+r=i by omega,Nat.mod_eq_of_lt hi]
    · rw [show n-r+i+r=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  refine ⟨j,jb,?_⟩
  dsimp only
  rw [pos,Nat.mod_add_mod,show j+1+r=j+r+1 by omega,← Nat.mod_add_mod (j+r) n 1,pos]
  exact e

theorem tetragonal_add_face {n : ℕ} {f : ℕ → V} (p : EarPolygon G 2 n f)
    {x y u v : V} (edge : RimEdge f n x y) (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n)
    (xu : G.Adj x u) (uv : G.Adj u v) (vy : G.Adj v y) :
    ∃ g, EarPolygon G 2 (n+2) g ∧ vertexSet g (n+2) = insert u (insert v (vertexSet f n)) ∧
      RimEdge g (n+2) x u ∧ RimEdge g (n+2) u v ∧ RimEdge g (n+2) v y ∧
      ∀ a b, RimEdge f n a b → s(a,b) ≠ s(x,y) → RimEdge g (n+2) a b := by
  have hn := p.boundary.size
  obtain ⟨i,hi,ord⟩ := edge
  let r := (i+1) % n
  have hr : r<n := Nat.mod_lt _ (by omega)
  let g := fun j => f ((j+r) % n)
  have q : EarPolygon G 2 n g := .rotate p r hr (by intros; rfl)
  have g0 : g 0=f ((i+1) % n) := by simp [g,r]
  have gl : g (n-1)=f i := by
    dsimp [g,r]
    rw [Nat.add_mod_mod,show n-1+(i+1)=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  have cover : vertexSet g n=vertexSet f n := by
    ext w
    constructor
    · rintro ⟨j,_,rfl⟩
      exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases le : r ≤ j
      · exact ⟨j-r,by omega,by simp [g,Nat.sub_add_cancel le,Nat.mod_eq_of_lt hj]⟩
      · exact ⟨n-r+j,by omega,by simp [g,show n-r+j+r=j+n by omega,Nat.mod_eq_of_lt hj]⟩
  have make {u v : V} (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n)
      (eu : G.Adj (f i) u) (uv : G.Adj u v) (ev : G.Adj v (f ((i+1) % n))) :
      ∃ t, EarPolygon G 2 (n+2) t ∧ vertexSet t (n+2) = insert u (insert v (vertexSet f n)) ∧
      RimEdge t (n+2) (f i) u ∧ RimEdge t (n+2) u v ∧ RimEdge t (n+2) v (f ((i+1) % n)) ∧
      ∀ a b, RimEdge f n a b → s(a,b) ≠ s(x,y) → RimEdge t (n+2) a b := by
    obtain ⟨t,P,old,atU,atV⟩ := tetragonal_grow_last_spec q (cover ▸ uo) (cover ▸ vo) uv (gl ▸ eu) (g0 ▸ ev)
    have last : t (n-1)=f i := (old _ (by omega)).trans gl
    have first : t 0=f ((i+1) % n) := (old _ (by omega)).trans g0
    refine ⟨t,P,?_,?_,?_,?_,?_⟩
    · rw [← cover]
      ext w
      constructor
      · rintro ⟨j,hj,rfl⟩
        by_cases low : j<n
        · exact Or.inr (Or.inr ⟨j,low,(old j low).symm⟩)
        rcases (by omega : j=n ∨ j=n+1) with rfl|rfl
        · exact Or.inl atU
        · exact Or.inr (Or.inl atV)
      · rintro (e|e|⟨j,hj,e⟩)
        · exact ⟨n,by omega,atU.trans e.symm⟩
        · exact ⟨n+1,by omega,atV.trans e.symm⟩
        · exact ⟨j,by omega,(old j hj).trans e⟩
    · simpa only [last,show n-1+1=n by omega,atU] using
        (rim_step (f := t) (n := n+2) (i := n-1) (by omega))
    · simpa only [atU,atV] using (rim_step (f := t) (n := n+2) (i := n) (by omega))
    · simpa only [show n+2-1=n+1 by omega,atV,first] using (rim_close (f := t) (n := n+2) (by omega))
    · intro a b rim diff
      obtain ⟨j,hj,eq⟩ := shift_rim hr rim
      change s(g j,g ((j+1) % n))=s(a,b) at eq
      have jb : j+1<n := by
        by_contra! high
        have e : j=n-1 := by omega
        rw [e,show n-1+1=n by omega,Nat.mod_self,gl,g0] at eq
        exact diff (eq.symm.trans ord)
      rw [Nat.mod_eq_of_lt jb] at eq
      exact ⟨j,by omega,by rw [Nat.mod_eq_of_lt (by omega : j+1<n+2),old j hj,old _ jb]; exact eq⟩
  rcases Sym2.eq_iff.mp ord with ⟨ex,ey⟩|⟨ey,ex⟩
  · obtain ⟨t,P,S,A,B,D,keep⟩ := make uo vo (ex ▸ xu) uv (ey ▸ vy)
    exact ⟨t,P,S,ex ▸ A,B,ey ▸ D,keep⟩
  · obtain ⟨t,P,S,A,B,D,keep⟩ := make vo uo (ey ▸ vy.symm) uv.symm (ex ▸ xu.symm)
    exact ⟨t,P,S.trans (Set.insert_comm ..),ex ▸ D.symm,B.symm,ey ▸ A.symm,keep⟩

theorem tetragonal_fan {t : ℕ} (ht : 1 ≤ t) (f : ℕ → V) (u : V)
    (fresh : ∀ i<2*t-1, f i ≠ u)
    (inj : ∀ i<2*t-1, ∀ j<2*t-1, f i=f j → i=j)
    (step : ∀ i, i+1<2*t-1 → G.Adj (f i) (f (i+1)))
    (hub : ∀ i<2*t-1, i % 2=0 → G.Adj u (f i)) :
    ∃ g, EarPolygon G 2 (2*t) g ∧
      (∀ w ∈ vertexSet g (2*t), w=u ∨ w ∈ vertexSet f (2*t-1)) ∧
      (∀ i, i+1<2*t-1 → RimEdge g (2*t) (f i) (f (i+1))) ∧
      RimEdge g (2*t) u (f 0) ∧ RimEdge g (2*t) u (f (2*t-2)) := by
  let g := fun i => if i=0 then u else f (i-1)
  have zero : g 0=u := by simp [g]
  have succ (i : ℕ) : g (i+1)=f i := by simp [g]
  have B (s : ℕ) (hs : 1 ≤ s) (st : s ≤ t) : BoundaryOrder G (2*s) g := by
    refine ⟨by omega,?_,?_,?_⟩
    · intro i hi j hj eq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact (fresh j (by omega) ((succ j) ▸ zero ▸ eq.symm)).elim
      | succ i =>
        cases j with
        | zero => exact (fresh i (by omega) ((succ i) ▸ zero ▸ eq)).elim
        | succ j => exact congrArg Nat.succ (inj i (by omega) j (by omega) ((succ i) ▸ (succ j) ▸ eq))
    · intro i hi
      cases i with
      | zero => simpa only [zero,succ] using hub 0 (by omega) rfl
      | succ i => simpa only [succ] using step i (by omega)
    · rw [show 2*s-1=(2*s-2)+1 by omega,succ,zero]
      exact (hub _ (by omega) (by omega)).symm
  have fan (s : ℕ) (hs : 1 ≤ s) (st : s ≤ t) : EarPolygon G 2 (2*s) g := by
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases sz : s=0
      · subst s
        exact .edge (B 1 (by omega) st)
      have tail := ih (by omega) (by omega)
      rw [show 2*(s+1)=2*s+2 by omega]
      exact .grow tail (by simpa only [show 2*(s+1)=2*s+2 by omega] using B (s+1) hs st) (fun _ _ => rfl)
  refine ⟨g,fan t ht le_rfl,?_,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    cases i with
    | zero => exact Or.inl zero
    | succ i => exact Or.inr ⟨i,by omega,(succ i).symm⟩
  · intro i hi
    simpa only [succ] using (rim_step (f := g) (i := i+1) (n := 2*t) (by omega))
  · simpa only [zero,succ] using (rim_step (f := g) (i := 0) (n := 2*t) (by omega))
  · simpa only [show 2*t-1=(2*t-2)+1 by omega,succ,zero] using (rim_close (f := g) (n := 2*t) (by omega)).symm

end DeanPolygons

namespace DeanPolygons
open SimpleGraph DeanShortest DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem PathIn.prepend_fresh {S : Set V} {x y z : V} {l : ℕ} (p : PathIn G S y z l)
    (xy : G.Adj x y) (xo : x ∉ S) : PathIn G (insert x S) x z (l+1) := by
  obtain ⟨w,hw,hl,hs⟩ := p
  refine ⟨w.cons xy,hw.cons (fun h => xo (hs _ h)),by simp [hl],?_⟩
  intro v hv
  exact (List.mem_cons.mp hv).imp_right (hs v)

theorem tetragonal_heavy_hits_pair {m : ℕ} {f : ℕ → V} (p : BoundaryOrder G (2*m) f)
    (color : G.Coloring Bool) {r x y : V} (heavy : m-1 ≤ (G.neighborFinset r ∩ (range (2*m)).image f).card)
    (xc : x ∈ vertexSet f (2*m)) (yc : y ∈ vertexSet f (2*m)) (ne : x ≠ y)
    (opp : color r ≠ color x) (eq : color x=color y) : G.Adj r x ∨ G.Adj r y := by
  classical
  by_contra! no
  let C := (range (2*m)).image f
  let N := G.neighborFinset r ∩ C
  let S := C.filter (fun w => color w=color x)
  have memC (z : V) : z ∈ C ↔ z ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by revert ab bc; decide +revert
  have sub : N ⊆ S := by
    intro w hw
    obtain ⟨e,c⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨c,same (color.valid ((G.mem_neighborFinset _ _).mp e)).symm opp⟩
  have fresh (t : V) (h : ¬ G.Adj r t) : t ∉ N := fun z => h ((G.mem_neighborFinset _ _).mp (mem_inter.mp z).1)
  have sub' : insert x (insert y N) ⊆ S := insert_subset (mem_filter.mpr ⟨(memC _).mpr xc,rfl⟩)
    (insert_subset (mem_filter.mpr ⟨(memC _).mpr yc,eq.symm⟩) sub)
  have bound := (card_le_card sub').trans (boundary_color_class_size p color _)
  rw [card_insert_of_notMem (by simp [ne,fresh x no.1]),card_insert_of_notMem (fresh y no.2)] at bound
  change m-1 ≤ N.card at heavy
  omega

theorem tetragonal_heavy_port_paths {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool) {r a : V}
    (ro : r ∉ vertexSet f (2*m)) (ac : a ∈ vertexSet f (2*m))
    (heavy : m-1 ≤ (G.neighborFinset r ∩ (range (2*m)).image f).card) :
    ∃ s, ∀ i < m-1, PathIn G (insert r (vertexSet f (2*m))) a r (s+2*i) := by
  classical
  obtain ⟨i,hi,rfl⟩ := ac
  let g := fun j => f ((j+i) % (2*m))
  have q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have zero : g 0=f i := by simp [g,Nat.mod_eq_of_lt hi]
  have inc : vertexSet g (2*m) ⊆ vertexSet f (2*m) := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have one (j t : ℕ) (jb : j<2*m) (tb : t<2*m) (ne : j ≠ t)
      (opp : color r ≠ color (g j)) (eq : color (g j)=color (g t)) : G.Adj r (g j) ∨ G.Adj r (g t) :=
    tetragonal_heavy_hits_pair p.boundary color heavy (inc ⟨j,jb,rfl⟩) (inc ⟨t,tb,rfl⟩)
      (fun e => ne (q.boundary.inj _ jb _ tb e)) opp eq
  have e01 := color.valid (q.boundary.step 0 (by omega))
  have e12 := color.valid (q.boundary.step 1 (by omega))
  have last := color.valid q.boundary.close
  have pen : color (g (2*m-2)) ≠ color (g (2*m-1)) := by
    have e := color.valid (q.boundary.step (2*m-2) (by omega))
    rwa [show 2*m-2+1=2*m-1 by omega] at e
  have pick : ∃ h j, (h=1 ∨ h=2) ∧ (j=h ∨ j=2*m-h) ∧ G.Adj r (g j) := by
    by_cases eq : color r=color (g 0)
    · rcases one 1 (2*m-1) (by omega) (by omega) (by omega) (eq ▸ e01) (same e01.symm last.symm) with e|e
      · exact ⟨1,1,Or.inl rfl,Or.inl rfl,e⟩
      · exact ⟨1,_,Or.inl rfl,Or.inr rfl,e⟩
    · have e02 := same e01 e12
      rcases one 2 (2*m-2) (by omega) (by omega) (by omega) (e02 ▸ eq) (e02.symm.trans (same pen last).symm) with e|e
      · exact ⟨2,2,Or.inr rfl,Or.inl rfl,e⟩
      · exact ⟨2,_,Or.inr rfl,Or.inr rfl,e⟩
  obtain ⟨h,j,near,jh,er⟩ := pick
  refine ⟨h+1,fun t ht => ?_⟩
  have good : PairRange (2*m) 2 (j-0) (h+2*t) := by
    unfold PairRange
    rcases jh with e|e <;> rw [e,Nat.sub_zero] <;> omega
  have P := q.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega) good
  have Q := (((P.enlarge inc).rev).prepend_fresh er ro).rev
  simpa only [zero,show h+2*t+1=h+1+2*t by omega] using Q

end DeanPolygons

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem rotate_vertices {n r : ℕ} {f g : ℕ → V} (hr : r<n)
    (eq : ∀ i<n, g i=f ((i+r) % n)) : vertexSet g n=vertexSet f n := by
  ext v
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),(eq j hj).symm⟩
  · rintro ⟨j,hj,rfl⟩
    by_cases le : r ≤ j
    · exact ⟨j-r,by omega,by rw [eq _ (by omega),Nat.sub_add_cancel le,Nat.mod_eq_of_lt hj]⟩
    · exact ⟨n-r+j,by omega,by rw [eq _ (by omega),show n-r+j+r=j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]⟩

theorem peel_square {n : ℕ} {f : ℕ → V} (p : EarPolygon G 2 n f) (hn : 6 ≤ n) :
    ∃ g h, EarPolygon G 2 (n-2) g ∧ BoundaryOrder G n h ∧
      (∀ i<n-2, g i=h i) ∧ vertexSet h n=vertexSet f n := by
  induction p with
  | edge _ => omega
  | rotate P r hr eq ih =>
    obtain ⟨g,h,old,b,agree,S⟩ := ih hn
    exact ⟨g,h,old,b,agree,S.trans (rotate_vertices hr eq).symm⟩
  | @grow n f g old b eq ih =>
    simpa only [Nat.add_sub_cancel] using
      (show ∃ f' g', EarPolygon G 2 n f' ∧ BoundaryOrder G (n+2) g' ∧
        (∀ i<n, f' i=g' i) ∧ vertexSet g' (n+2)=vertexSet g (n+2) from ⟨f,g,old,b,eq,rfl⟩)

theorem two_faces_at_corner {n : ℕ} {f : ℕ → V} (p : EarPolygon G 2 n f)
    {l z a u v w : V} (edge : RimEdge f n l z) (ao : a ∉ vertexSet f n)
    (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n) (wo : w ∉ vertexSet f n)
    (la : G.Adj l a) (ua : G.Adj u a) (uz : G.Adj u z) (uw : G.Adj u w)
    (vw : G.Adj v w) (ne : u ≠ v) (va : v ≠ a) (wa : w ≠ a) (seen : G.Adj v a ∨ G.Adj v z) :
    ∃ h, EarPolygon G 2 (n+4) h := by
  obtain ⟨g,Q,S,_,au,zr,_⟩ := tetragonal_add_face p edge ao uo la ua.symm uz
  have wg : w ∉ vertexSet g (n+2) := by rw [S]; exact fun h => h.elim wa (fun h => h.elim uw.ne.symm wo)
  have vg : v ∉ vertexSet g (n+2) := by rw [S]; exact fun h => h.elim va (fun h => h.elim (Ne.symm ne) vo)
  rcases seen with e|e
  · obtain ⟨h,P,_⟩ := tetragonal_add_face Q au.symm wg vg uw vw.symm e
    exact ⟨h,P⟩
  · obtain ⟨h,P,_⟩ := tetragonal_add_face Q zr wg vg uw vw.symm e
    exact ⟨h,P⟩

theorem grow_around_leaf {t : ℕ} (ht : 2 ≤ t) {f : ℕ → V} (p : EarPolygon G 2 (2*t) f)
    (g : ℕ → V) (order : BoundaryOrder G (2*t) g) (vertices : vertexSet g (2*t)=vertexSet f (2*t))
    (close : RimEdge f (2*t) (g (2*t-1)) (g 0))
    (prev : RimEdge f (2*t) (g (2*t-1)) (g (2*t-2)))
    (color : G.Coloring Bool) {a b u v w : V}
    (ao : a ∉ vertexSet f (2*t)) (bo : b ∉ vertexSet f (2*t))
    (uo : u ∉ insert a (insert b (vertexSet f (2*t))))
    (vo : v ∉ insert a (insert b (vertexSet f (2*t))))
    (wo : w ∉ insert a (insert b (vertexSet f (2*t))))
    (la : G.Adj (g (2*t-1)) a) (ab : G.Adj a b) (bf : G.Adj b (g 0))
    (ne : u ≠ v) (uw : G.Adj u w) (vw : G.Adj v w)
    (hit : ∀ r, r=u ∨ r=v → ∀ x ∈ insert a (vertexSet f (2*t)), ∀ y ∈ insert a (vertexSet f (2*t)),
      x ≠ y → color x=color a → color y=color a → G.Adj r x ∨ G.Adj r y) :
    ∃ h, EarPolygon G 2 (2*t+4) h := by
  have mem (i : ℕ) (hi : i<2*t) : g i ∈ vertexSet f (2*t) := vertices ▸ (show g i ∈ vertexSet g (2*t) from ⟨i,hi,rfl⟩)
  have fresh {r : V} (h : r ∉ insert a (insert b (vertexSet f (2*t)))) : r ∉ vertexSet f (2*t) :=
    fun s => h (Or.inr (Or.inr s))
  have na {r : V} (h : r ∉ insert a (insert b (vertexSet f (2*t)))) : r ≠ a := fun e => h (Or.inl e)
  have same {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) : x=z := by revert xy yz; decide +revert
  have c0 := same (color.valid order.close).symm (color.valid la)
  have preEdge : G.Adj (g (2*t-2)) (g (2*t-1)) := by
    simpa only [show 2*t-2+1=2*t-1 by omega] using order.step (2*t-2) (by omega)
  have cp := same (color.valid preEdge) (color.valid la)
  have zeroPre : g 0 ≠ g (2*t-2) := fun e => by have := order.inj 0 (by omega) _ (by omega) e; omega
  have leaf {x y : V} (xo : x ∉ insert a (insert b (vertexSet f (2*t))))
      (yo : y ∉ insert a (insert b (vertexSet f (2*t)))) (xy : x ≠ y) (xw : G.Adj x w)
      (yw : G.Adj y w) (xuv : x=u ∨ x=v) (yuv : y=u ∨ y=v) (xa : G.Adj x a) :
      ∃ h, EarPolygon G 2 (2*t+4) h := by
    have some := hit x xuv _ (Or.inr (mem 0 (by omega))) _ (Or.inr (mem (2*t-2) (by omega))) zeroPre c0 cp
    have make (i : ℕ) (hi : i<2*t) (col : color (g i)=color a) (edge : RimEdge f (2*t) (g (2*t-1)) (g i))
        (xe : G.Adj x (g i)) : ∃ h, EarPolygon G 2 (2*t+4) h :=
      two_faces_at_corner p edge ao (fresh xo) (fresh yo) (fresh wo) la xa xe xw yw xy (na yo) (na wo)
        (hit y yuv a (Or.inl rfl) _ (Or.inr (mem i hi)) (fun e => ao (e ▸ mem i hi)) rfl col)
    exact some.elim (make 0 (by omega) c0 close) (make _ (by omega) cp prev)
  by_cases ua : G.Adj u a
  · exact leaf uo vo ne uw vw (Or.inl rfl) (Or.inr rfl) ua
  by_cases va : G.Adj v a
  · exact leaf vo uo (Ne.symm ne) vw uw (Or.inr rfl) (Or.inl rfl) va
  have position (i : ℕ) (hi : i<2*t) (ei : i % 2=0) : color (g i)=color a := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases z : i=0
      · exact z ▸ c0
      have ib : 2 ≤ i := by omega
      have e := same (color.valid (order.step (i-2) (by omega))) (color.valid (order.step (i-2+1) (by omega)))
      rw [show i-2+1+1=i by omega] at e
      exact e.symm.trans (ih _ (by omega) (by omega) (by omega))
  let idx := fun j : ℕ => if j+2<2*t then j+2 else 0
  let path := fun j => g (idx j)
  have ib (j : ℕ) : idx j<2*t := by dsimp [idx]; split <;> omega
  have pathIn (j : ℕ) : path j ∈ vertexSet f (2*t) := mem _ (ib j)
  have zr (j : ℕ) (e : j % 2=0) : color (path j)=color a := position _ (ib _) (by dsimp [idx]; split <;> omega)
  have edge (i : ℕ) (hi : i+1<2*t-1) : G.Adj (path i) (path (i+1)) := by
    dsimp [path,idx]
    split_ifs with h h'
    · exact order.step _ (by omega)
    · rw [show i+2=2*t-1 by omega]; exact order.close
    · omega
    · omega
  have sees (r : V) (rUV : r=u ∨ r=v) (no : ¬ G.Adj r a) (i : ℕ) (e : i % 2=0) :
      G.Adj r (path i) :=
    (hit r rUV a (Or.inl rfl) _ (Or.inr (pathIn _)) (fun h => ao (h ▸ pathIn _)) rfl (zr i e)).resolve_left no
  obtain ⟨h,H,S,along,_,last⟩ := tetragonal_fan (by omega : 1 ≤ t) path u
    (fun j _ eq => fresh uo (eq ▸ pathIn j)) (fun i hi j hj eq => by
      have e := order.inj _ (ib i) _ (ib j) eq
      dsimp [idx] at e
      split_ifs at e <;> omega) edge (fun i _ e => sees u (Or.inl rfl) ua i e)
  have final : path (2*t-2)=g 0 := by simp [path,idx,show ¬ (2*t-2+2<2*t) by omega]
  have pen : path (2*t-3)=g (2*t-1) := by
    simp [path,idx,show 2*t-3+2=2*t-1 by omega,show 2*t-1<2*t by omega]
  have LF := along (2*t-3) (by omega)
  rw [show 2*t-3+1=2*t-2 by omega,pen,final] at LF
  rw [final] at last
  have contained {z : V} (zh : z ∈ vertexSet h (2*t)) : z=u ∨ z ∈ vertexSet f (2*t) := by
    rcases S z zh with eq|⟨i,_,rfl⟩
    · exact Or.inl eq
    · exact Or.inr (pathIn _)
  have bn : b ≠ u := fun e => uo (Or.inr (Or.inl e.symm))
  obtain ⟨h',H',S',_,_,_,keep⟩ := tetragonal_add_face H LF
    (fun z => (contained z).elim (Ne.symm (na uo)) ao) (fun z => (contained z).elim bn bo) la ab bf
  have distinct : s(u,g 0) ≠ s(g (2*t-1),g 0) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with e|e
    · exact fresh uo (e.1 ▸ mem _ (by omega : 2*t-1<2*t))
    · exact fresh uo (e.1 ▸ mem 0 (by omega))
  have UF := keep _ _ last distinct
  have off {z : V} (zo : z ∉ insert a (insert b (vertexSet f (2*t)))) (zu : z ≠ u) : z ∉ vertexSet h' (2*t+2) := by
    rw [S']
    exact fun z' => z'.elim (na zo) (fun z' => z'.elim (fun eq => zo (Or.inr (Or.inl eq)))
      (fun zh => (contained zh).elim zu (fresh zo)))
  obtain ⟨g',P,_⟩ := tetragonal_add_face H' UF (off wo uw.ne.symm) (off vo (Ne.symm ne))
    uw vw.symm (final ▸ sees v (Or.inr rfl) va (2*t-2) (by omega))
  exact ⟨g',P⟩

theorem reverse_boundary {n : ℕ} {g : ℕ → V} (p : BoundaryOrder G n g) :
    BoundaryOrder G n (fun i => g (n-1-i)) := by
  have hn := p.size
  refine ⟨hn,?_,?_,?_⟩
  · intro i hi j hj e
    have := p.inj (n-1-i) (by omega) (n-1-j) (by omega) e
    omega
  · intro i hi
    simpa only [show n-1-(i+1)+1=n-1-i by omega] using (p.step (n-1-(i+1)) (by omega)).symm
  · simpa using p.close.symm

theorem tetragonal_shared_heavy_grows [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    {u v w : V} (ne : u ≠ v) (uo : u ∉ vertexSet f (2*m)) (vo : v ∉ vertexSet f (2*m))
    (wo : w ∉ vertexSet f (2*m)) (uw : G.Adj u w) (vw : G.Adj v w)
    (hu : m-1 ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card)
    (hv : m-1 ≤ (G.neighborFinset v ∩ (range (2*m)).image f).card) :
    ∃ h, EarPolygon G 2 (2*m+2) h := by
  let t := m-1
  have ht : 2 ≤ t := by dsimp [t]; omega
  have n : 2*t+2=2*m := by dsimp [t]; omega
  obtain ⟨g,h,P,B,eq,S⟩ := peel_square p (by omega)
  rw [show 2*m-2=2*t by omega] at P eq
  let C := vertexSet g (2*t)
  let T := vertexSet f (2*m)
  let a := h (2*t)
  let b := h (2*t+1)
  change vertexSet h (2*m) = T at S
  have sub : C ⊆ T := by
    rintro _ ⟨j,hj,rfl⟩
    exact S ▸ (show g j ∈ vertexSet h (2*m) from ⟨j,by omega,(eq j hj).symm⟩)
  have ac : a ∈ T := S ▸ (show a ∈ vertexSet h (2*m) from ⟨2*t,by omega,rfl⟩)
  have bc : b ∈ T := S ▸ (show b ∈ vertexSet h (2*m) from ⟨2*t+1,by omega,rfl⟩)
  have ao : a ∉ C := by
    rintro ⟨j,hj,e⟩
    have := B.inj j (by omega) (2*t) (by omega) ((eq j hj).symm.trans e)
    omega
  have bo : b ∉ C := by
    rintro ⟨j,hj,e⟩
    have := B.inj j (by omega) (2*t+1) (by omega) ((eq j hj).symm.trans e)
    omega
  have LA : G.Adj (g (2*t-1)) a := by
    simpa only [eq _ (by omega : 2*t-1<2*t),show 2*t-1+1=2*t by omega,a] using
      B.step (2*t-1) (by omega)
  have AB : G.Adj a b := B.step (2*t) (by omega)
  have BF : G.Adj b (g 0) := by
    simpa only [eq 0 (by omega),b,show 2*m-1=2*t+1 by omega] using B.close
  have same {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) : x=z := by revert xy yz; decide +revert
  have uvColor := same (color.valid uw) (color.valid vw).symm
  have run {a b : V} (ac : a ∈ T) (bc : b ∈ T) (ao : a ∉ C) (bo : b ∉ C)
      (col : color u ≠ color a) (h : ℕ → V) (Q : BoundaryOrder G (2*t) h)
      (vs : vertexSet h (2*t)=C) (e₁ : RimEdge g (2*t) (h (2*t-1)) (h 0))
      (e₂ : RimEdge g (2*t) (h (2*t-1)) (h (2*t-2))) (la : G.Adj (h (2*t-1)) a)
      (ab : G.Adj a b) (bf : G.Adj b (h 0)) : ∃ h, EarPolygon G 2 (2*m+2) h := by
    have small : insert a (insert b C) ⊆ T := Set.insert_subset ac (Set.insert_subset bc sub)
    have small' : insert a C ⊆ T := Set.insert_subset ac sub
    have grow := grow_around_leaf ht P h Q vs e₁ e₂ color ao bo (fun h => uo (small h))
      (fun h => vo (small h)) (fun h => wo (small h)) la ab bf ne uw vw (by
        intro r hr x xc y yc xy cx cy
        have opp : color r ≠ color x := by
          rcases hr with rfl|rfl
          · exact cx ▸ col
          · exact cx ▸ uvColor ▸ col
        apply tetragonal_heavy_hits_pair p.boundary color (r := r) _ (small' xc) (small' yc) xy opp (cx.trans cy.symm)
        exact hr.elim (fun e => e ▸ hu) (fun e => e ▸ hv))
    exact (show 2*t+4=2*m+2 by omega) ▸ grow
  by_cases ca : color u ≠ color a
  · exact run ac bc ao bo ca g P.boundary rfl (rim_close (by omega))
      (by simpa only [show 2*t-2+1=2*t-1 by omega] using
        (rim_step (f := g) (n := 2*t) (i := 2*t-2) (by omega)).symm) LA AB BF
  · have cb : color u ≠ color b := (not_not.mp ca) ▸ color.valid AB
    let s := fun i => g (2*t-1-i)
    have vs : vertexSet s (2*t)=C := by
      ext v
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨2*t-1-i,by omega,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨2*t-1-i,by omega,by simp [s,show 2*t-1-(2*t-1-i)=i by omega]⟩
    have s0 : s 0=g (2*t-1) := by simp [s]
    have sl : s (2*t-1)=g 0 := by simp [s]
    have sp : s (2*t-2)=g 1 := by simp [s,show 2*t-1-(2*t-2)=1 by omega]
    exact run bc ac bo ao cb s (reverse_boundary P.boundary) vs
      (by rw [sl,s0]; exact (rim_close (by omega)).symm)
      (by rw [sl,sp]; exact rim_step (by omega)) (sl ▸ BF.symm) AB.symm (s0 ▸ LA.symm)

end DeanPolygons
