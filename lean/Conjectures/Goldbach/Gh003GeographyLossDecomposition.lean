import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic
open Finset
namespace Geo
abbrev S := Finset ℕ
variable {E : ℕ → ℕ → Prop} {U W V : S} {x y : ℕ}
def P (E : ℕ → ℕ → Prop) (U : S) :=
  ∃ f : ℕ → ℕ, ∀ i ∈ U, f i ∈ U ∧ f (f i) = i ∧ E i (f i)
def G (E : ℕ → ℕ → Prop) (x y : ℕ) := x ≠ y ∧ E x y ∧ E y x
lemma G.rev (h : G E x y) : G E y x := ⟨h.1.symm,h.2.2,h.2.1⟩
lemma join (h : P E U) (k : P E W) (d : Disjoint U W) : P E (U ∪ W) := by
  classical
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨fun i => if i ∈ U then f i else g i, ?_⟩
  intro i hi
  rcases mem_union.mp hi with a|a
  · obtain ⟨b,c,e⟩ := hf i a
    simp [a,b,c,e]
  · obtain ⟨b,c,e⟩ := hg i a
    simp [show i ∉ U from fun w => disjoint_left.mp d w a,show g i ∉ U from fun w => disjoint_left.mp d w b,b,c,e]
lemma pair (h : P E U) (a : x ∉ U) (b : y ∉ U) (e : G E x y) :
    P E (insert x (insert y U)) := by
  have q : P E {x,y} := by
    refine ⟨fun i => if i = x then y else x, ?_⟩
    simp [e.1,e.1.symm,e.2.1,e.2.2]
  simpa using join q h (by simp [a,b])
def Good (E : ℕ → ℕ → Prop) (V : S) := ∀ i ∈ V, ¬ E i i
lemma splitP (g : Good E V) (s : U ⊆ V) (p : P E U) (a : x ∈ U) :
    ∃ b ∈ U, G E x b ∧ P E ((U.erase x).erase b) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨b,c,d⟩ := h x a
  have e := (h _ b).2.2
  rw [c] at e
  refine ⟨_,b,⟨by intro t; exact g x (s a) (by grind),d,e⟩,f,?_⟩
  simp only [mem_erase]
  rintro i ⟨i₁,i₂,i₃⟩
  obtain ⟨m,n,o⟩ := h i i₃
  exact ⟨⟨by grind,by grind,m⟩,n,o⟩
lemma exch {U W : S} {x : ℕ} (g : Good E V) (s : U ⊆ V) (t : W ⊆ V) (p : P E U) (q : P E W)
    (a : x ∈ U) (b : x ∉ W) :
    (∃ d ∈ W, d ∉ U ∧ P E (insert d (U.erase x))) ∨
    (∃ d ∈ U, d ∉ W ∧ d ≠ x ∧ P E (insert x (insert d W))) := by
  obtain ⟨z,hz,e,r⟩ := splitP g s p a
  have xz := e.1
  by_cases k : z ∈ W
  · obtain ⟨c,hc,l,u⟩ := splitP g t q k
    have zc := l.1
    by_cases j : c ∈ U
    · rcases exch (U := (U.erase x).erase z) (W := (W.erase z).erase c) (x := c) g (by grind) (by grind) r u (show c ∈ _ by grind) (by simp) with
        ⟨d,hd,nd,v⟩|⟨d,hd,nd,ne,v⟩
      · left
        refine ⟨d,by grind,by grind,?_⟩
        have w := pair v (x := z) (y := c) (by grind) (by grind) l
        convert w using 1
        ext i
        grind
      · right
        refine ⟨d,by grind,by grind,by grind,?_⟩
        have w := pair v (x := x) (y := z) (by grind) (by grind) e
        convert w using 1
        ext i
        grind
    · left
      refine ⟨c,hc,j,?_⟩
      have w := pair r (x := z) (y := c) (by grind) (by grind) l
      convert w using 1
      ext i
      grind
  · exact .inr ⟨z,hz,k,xz.symm,pair q b k e⟩
termination_by U.card
decreasing_by
  exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem a)
open Classical in
noncomputable def rank (E : ℕ → ℕ → Prop) (V : S) :=
  (V.powerset.filter (P E)).sup card
lemma bound (s : U ⊆ V) (p : P E U) : U.card ≤ rank E V := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr s,p⟩)
lemma best (E : ℕ → ℕ → Prop) (V : S) : ∃ U ⊆ V, P E U ∧ U.card = rank E V := by
  classical
  have h : (V.powerset.filter (P E)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),id,by simp⟩⟩
  obtain ⟨u,m,e⟩ := exists_mem_eq_sup _ h card
  exact ⟨u,mem_powerset.mp (mem_filter.mp m).1,(mem_filter.mp m).2,e.symm⟩
lemma monoR (E : ℕ → ℕ → Prop) (s : U ⊆ V) : rank E U ≤ rank E V := by
  obtain ⟨w,t,p,e⟩ := best E U
  exact e ▸ bound (t.trans s) p
lemma evenP {U : S} (g : Good E V) (s : U ⊆ V) (p : P E U) : U.card % 2 = 0 := by
  rcases U.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  obtain ⟨b,hb,e,r⟩ := splitP g s p ha
  have k := evenP (U := (U.erase a).erase b) g (by grind) r
  have l := mem_erase.mpr (And.intro e.1.symm hb)
  rw [card_erase_of_mem l,card_erase_of_mem ha] at k
  have := card_pos.mpr ⟨_,l⟩
  rw [card_erase_of_mem ha] at this
  omega
termination_by U.card
decreasing_by exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem ha)
def Loose (E : ℕ → ℕ → Prop) (V : S) (x : ℕ) := rank E (V.erase x) = rank E V
lemma miss (s : U ⊆ V) (p : P E U) (e : U.card = rank E V) (b : x ∉ U) :
    Loose E V x := by
  exact le_antisymm (monoR E (erase_subset _ _)) (e ▸ bound (V := V.erase x) (by grind) p)
lemma gain (s : U ⊆ V) (p : P E U) (a : x ∈ V) (b : y ∈ V)
    (c : x ∉ U) (d : y ∉ U) (e : G E x y) : U.card + 2 ≤ rank E V := by
  have h := bound (V := V) (by grind) (pair p c d e)
  rw [card_insert_of_notMem (by simp [c,e.1]),card_insert_of_notMem d] at h
  exact h
lemma strip (g : Good E V) (a : ¬ Loose E V x) (s : U ⊆ V) (p : P E U)
    (e : U.card = rank E V) (b : y ∈ U) (f : G E x y) :
    ((U.erase x).erase y).card = rank E (V.erase x) ∧ rank E (V.erase x) + 2 = rank E V := by
  have i : x ∈ U := by by_contra n; exact a (miss s p e n)
  obtain ⟨w,t,q,k⟩ := best E (V.erase x)
  have l := evenP g (t.trans (erase_subset _ _)) q
  have m := evenP g s p
  have n := monoR E (erase_subset x V)
  unfold Loose at a
  rw [card_erase_of_mem (mem_erase.mpr ⟨f.1.symm,b⟩),card_erase_of_mem i]
  obtain ⟨z,hz,u,r⟩ := splitP g s p i
  have o := bound (V := V.erase x) (by grind) r
  rw [card_erase_of_mem (mem_erase.mpr ⟨u.1.symm,hz⟩),card_erase_of_mem i] at o
  omega
def Free (E : ℕ → ℕ → Prop) (V R : S) := ∃ U ⊆ V, P E U ∧ U.card = rank E V ∧ Disjoint U R
variable {R : S}
lemma single (h : Loose E V x) : Free E V {x} := by
  obtain ⟨u,t,p,e⟩ := best E (V.erase x)
  exact ⟨u,t.trans (erase_subset _ _),p,e.trans h,by simp; grind⟩
lemma Free.lo (h : Free E V R) (m : x ∈ R) : Loose E V x := by
  obtain ⟨u,s,p,e,d⟩ := h
  exact miss s p e (fun n => disjoint_left.mp d n m)
lemma exchange (h : Free E V R) (g : Good E V) (l : Loose E V x) :
    ∃ d : ℕ, Free E V (insert x (R.erase d)) := by
  obtain ⟨u,s,p,e,z⟩ := h
  rw [disjoint_left] at z
  by_cases i : x ∈ u
  · obtain ⟨w,t,q,_,n⟩ := single l
    rcases exch g s t p q i (by simpa using n) with ⟨d,_,k,v⟩|⟨d,j,k,f,v⟩
    · refine ⟨d,_,by grind,v,?_,disjoint_left.mpr (by grind)⟩
      rw [card_insert_of_notMem (by grind),card_erase_of_mem i]
      have := card_pos.mpr ⟨_,i⟩
      omega
    · have b := bound (V := V) (by grind) v
      rw [card_insert_of_notMem (by simp_all [f.symm]),card_insert_of_notMem k] at b
      omega
  · exact ⟨x,u,s,p,e,disjoint_left.mpr (by grind)⟩
lemma cutFree (h : Free E V R) (g : Good E V) (a : ¬ Loose E V x) :
    ∃ y ∈ V, G E x y ∧ y ∉ R ∧ Free E (V.erase x) (insert y R) := by
  obtain ⟨u,s,p,e,d⟩ := h
  have i : x ∈ u := by by_contra n; exact a (miss s p e n)
  obtain ⟨y,j,f,r⟩ := splitP g s p i
  rw [disjoint_left] at d
  exact ⟨y,s j,f,d j,_,by grind,r,(strip g a s p e j f).1,disjoint_left.mpr (by grind)⟩
lemma restore (a : x ∈ V) (b : y ∈ V) (f : G E x y)
    (r : rank E (V.erase x) + 2 = rank E V) (h : Free E (V.erase x) R)
    (j : y ∈ R) : Free E V ((R.erase x).erase y) := by
  obtain ⟨u,s,p,e,d⟩ := h
  rw [disjoint_left] at d
  have c : x ∉ u := by grind
  have k : y ∉ u := by grind
  refine ⟨_,by grind,pair p c k f,?_,disjoint_left.mpr (by grind)⟩
  rw [card_insert_of_notMem (by simp [f.1,c]),card_insert_of_notMem k,e]
  exact r
lemma dropRank (g : Good E V) (a : ¬ Loose E V x) : rank E (V.erase x) + 2 = rank E V := by
  obtain ⟨u,s,p,e⟩ := best E V
  have i : x ∈ u := by by_contra n; exact a (miss s p e n)
  obtain ⟨y,j,f,_⟩ := splitP g s p i
  exact (strip g a s p e j f).2
lemma same (g : Good E V) (a : ¬ Loose E V x) (i : x ∈ V)
    (b : y ∈ V) (f : G E x y) (l : Loose E V y) {z : ℕ} (n : z ≠ x) :
    Loose E (V.erase x) z ↔ Loose E V z := by
  constructor
  · intro k
    obtain ⟨w,j,u,nw,h⟩ := cutFree (single l) g a
    obtain ⟨d,v⟩ := exchange h (fun t m => g t (mem_erase.mp m).2) k
    by_cases m : d = y
    · have ne : w ≠ y := by simpa using nw
      have r := restore i j u (dropRank g a) v (by grind)
      by_cases zw : z = w
      · subst z
        exact (restore i b f (dropRank g a) h (by simp)).lo (by grind)
      exact r.lo (by grind)
    · by_cases zy : z = y
      · exact zy.symm ▸ l
      exact (restore i b f (dropRank g a) v (by grind)).lo (by grind)
  · intro k
    obtain ⟨w,_,_,_,h⟩ := cutFree (single k) g a
    exact h.lo (by simp)
def Sym (E : ℕ → ℕ → Prop) (V : S) := ∀ i ∈ V, ∀ j ∈ V, E i j → E j i
lemma edge (g : Good E V) (s : Sym E V) (a : x ∈ V) (b : y ∈ V) (e : E x y) :
    G E x y := ⟨by rintro rfl; exact g _ a e,e,s _ a _ b e⟩
lemma game (g : Good E V) (s : Sym E V) (a : x ∈ V) :
    Loose E V x ↔ ∀ y ∈ V, E x y → ¬ Loose E (V.erase x) y := by
  constructor
  · intro h y b e k
    obtain ⟨u,t,p,r,d⟩ := single k
    have := gain (t.trans (erase_subset _ _)) p a b (by grind)
      (disjoint_singleton_right.mp d) (edge g s a b e)
    unfold Loose at h
    omega
  · intro h
    by_contra n
    obtain ⟨u,t,p,r⟩ := best E V
    obtain ⟨y,b,f,_,v⟩ := cutFree (R := ∅) ⟨u,t,p,r,by simp⟩ g n
    exact h y b f.2.1 (v.lo (by simp))
lemma gameAll (g : Good E V) (s : Sym E V) {L : S → ℕ → Prop}
    (hl : ∀ T ⊆ V, ∀ i ∈ T, L T i ↔ ∀ j ∈ T, E i j → ¬ L (T.erase i) j)
    (U : S) (t : U ⊆ V) (i : ℕ) (a : i ∈ U) : L U i ↔ Loose E U i := by
  rw [hl _ t _ a,game (fun j m => g j (t m)) (fun j m k n => s j (t m) k (t n)) a]
  exact forall_congr' fun j => forall_congr' fun b => forall_congr' fun e =>
    not_congr (gameAll g s hl _ ((erase_subset _ _).trans t) j
      (mem_erase.mpr ⟨(edge g s (t a) (t b) e).1.symm,b⟩))
termination_by U.card
decreasing_by exact card_erase_lt_of_mem a
lemma freeIff (E : ℕ → ℕ → Prop) (V R : S) :
    Free E V R ↔ ∀ x ∈ R, ∀ T ⊆ R.erase x, Loose E (V \ T) x := by
  constructor
  · rintro ⟨u,t,p,e,d⟩ x a T b
    rw [disjoint_left] at d
    have k : u ⊆ V \ T := by grind
    exact miss k p (le_antisymm (bound k p) ((monoR E sdiff_subset).trans_eq e.symm)) (fun n => d n a)
  · intro h
    suffices rank E (V \ R) = rank E V by
      obtain ⟨u,t,p,e⟩ := best E (V \ R)
      exact ⟨u,t.trans sdiff_subset,p,e.trans this,disjoint_left.mpr (by grind)⟩
    induction R using Finset.induction_on with
    | empty => simp
    | @insert x R a ih =>
      have k := h x (by simp) R (by grind)
      unfold Loose at k
      rw [show V \ insert x R = (V \ R).erase x by ext; grind,k]
      exact ih (fun y b T c => h y (by grind) T (by grind))
variable {D A F : S}
def Closed (E : ℕ → ℕ → Prop) (D F : S) :=
  ∀ i ∈ F, ∀ j ∈ D, E i j → j ∈ F
open Classical in
noncomputable def K (E : ℕ → ℕ → Prop) (D : S) (i : ℕ) :=
  D.filter fun j => ∀ X ⊆ D, i ∈ X → j ∉ X → ∃ x ∈ X, ∃ y ∈ D \ X, E x y
lemma km : y ∈ K E D x ↔ y ∈ D ∧ ∀ X ⊆ D, x ∈ X → Closed E D X → y ∈ X := by
  classical
  rw [K,mem_filter]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h X t a c
    by_contra n
    obtain ⟨i,b,j,d,e⟩ := h X t a n
    exact (mem_sdiff.mp d).2 (c i b j (mem_sdiff.mp d).1 e)
  · intro h X t a n
    by_contra! k
    exact n (h X t a fun i b j d e => by
      by_contra m
      exact k i b j (mem_sdiff.mpr ⟨d,m⟩) e)
lemma selfK (E : ℕ → ℕ → Prop) (a : x ∈ D) : x ∈ K E D x :=
  km.mpr ⟨a,fun _ _ h _ => h⟩
lemma subK (E : ℕ → ℕ → Prop) (D : S) (x : ℕ) : K E D x ⊆ D :=
  fun _ h => (km.mp h).1
lemma closedK (E : ℕ → ℕ → Prop) (D : S) (x : ℕ) : Closed E D (K E D x) := by
  intro i a j b e
  exact km.mpr ⟨b,fun X t h c => c i ((km.mp a).2 X t h c) j b e⟩
lemma eqK (s : Sym E D) (a : x ∈ D) (h : y ∈ K E D x) : K E D y = K E D x := by
  have b := (km.mp h).1
  have t : x ∈ K E D y := by
    by_contra n
    have c : Closed E D (D \ K E D y) := by
      intro i m j l e
      exact mem_sdiff.mpr ⟨l,fun u => (mem_sdiff.mp m).2
        (closedK E D y j u i (mem_sdiff.mp m).1 (s i (mem_sdiff.mp m).1 j l e))⟩
    exact (mem_sdiff.mp ((km.mp h).2 _ sdiff_subset (mem_sdiff.mpr ⟨a,n⟩) c)).2 (selfK E b)
  exact Subset.antisymm (fun _ m => (km.mp m).2 _ (subK E D x) h (closedK E D x))
    (fun _ m => (km.mp m).2 _ (subK E D y) t (closedK E D y))
def IsD (E : ℕ → ℕ → Prop) (V D : S) := ∀ i, i ∈ D ↔ i ∈ V ∧ Loose E V i
lemma IsD.sub (h : IsD E V D) : D ⊆ V := fun i a => ((h i).mp a).1
lemma incompatible (g : Good E V) (s : Sym E V) (h : IsD E V D)
    (a : x ∈ D) (b : y ∈ K E D x) (r : Free E V R) (m : x ∈ R) (n : y ∈ R) :
    x = y := by
  classical
  by_cases xy : x = y
  · exact xy
  let X := D.filter fun i => x = i ∨ ¬ Free E V {x,i}
  have c : Closed E D X := by
    intro i hi j hj e
    obtain ⟨bi,t⟩ := mem_filter.mp hi
    by_cases z : x = j
    · exact mem_filter.mpr ⟨hj,.inl z⟩
    refine mem_filter.mpr ⟨hj,.inr ?_⟩
    intro u
    have f := edge g s (h.sub bi) (h.sub hj) e
    have bad : ∀ T, Free E V T → i ∈ T → j ∈ T → False := by
      rintro T ⟨w,p,q,k,d⟩ l o
      rw [disjoint_left] at d
      have := gain p q (h.sub bi) (h.sub hj) (fun v => d v l) (fun v => d v o) f
      omega
    rcases t with rfl|t
    · exact bad _ u (by simp) (by simp)
    obtain ⟨d,v⟩ := exchange u g ((h i).mp bi).2
    by_cases k : d = j
    · obtain ⟨w,p,q,l,o⟩ := v
      rw [disjoint_left] at o
      exact t ⟨w,p,q,l,disjoint_left.mpr (by grind)⟩
    exact bad _ v (by simp) (by grind)
  have l := (km.mp b).2 X (filter_subset _ _) (by simp [X,a]) c
  rcases (mem_filter.mp l).2 with k|k
  · exact k
  obtain ⟨w,p,q,t,d⟩ := r
  rw [disjoint_left] at d
  exact False.elim (k ⟨w,p,q,t,disjoint_left.mpr (by grind)⟩)
lemma Sym.sub (s : Sym E V) (t : D ⊆ V) : Sym E D :=
  fun i a j b => s i (t a) j (t b)
lemma Good.sub (g : Good E V) (t : D ⊆ V) : Good E D := fun i a => g i (t a)
lemma parts (s : Sym E V) (c : Closed E V F) (t : U ⊆ V) (p : P E U) :
    P E (U ∩ F) ∧ P E (U \ F) := by
  obtain ⟨f,h⟩ := p
  constructor
  · refine ⟨f,?_⟩
    intro i a
    obtain ⟨b,d⟩ := mem_inter.mp a
    obtain ⟨k,l,m⟩ := h i b
    exact ⟨mem_inter.mpr ⟨k,c i d _ (t k) m⟩,l,m⟩
  · refine ⟨f,?_⟩
    intro i a
    obtain ⟨b,d⟩ := mem_sdiff.mp a
    obtain ⟨k,l,m⟩ := h i b
    exact ⟨mem_sdiff.mpr ⟨k,fun n => d (c _ n i (t b) (s i (t b) _ (t k) m))⟩,l,m⟩
lemma mix (s : Sym E V) (c : Closed E V F)
    (a : Free E V R) (b : Free E V W) : Free E V ((R ∩ F) ∪ (W \ F)) := by
  obtain ⟨u,t,p,e,d⟩ := a
  obtain ⟨w,l,q,k,n⟩ := b
  obtain ⟨i,j⟩ := parts s c t p
  obtain ⟨o,r⟩ := parts s c l q
  have h : Disjoint (u ∩ F) (w \ F) := disjoint_left.mpr (by grind)
  have z : Disjoint (w ∩ F) (u \ F) := disjoint_left.mpr (by grind)
  have m := bound (V := V) (by grind) (join o j z)
  have v := bound (V := V) (by grind) (join i r h)
  rw [disjoint_left] at d n
  refine ⟨_,by grind,join i r h,?_,disjoint_left.mpr (by grind)⟩
  rw [card_union_of_disjoint z] at m
  rw [card_union_of_disjoint h] at v ⊢
  have := card_inter_add_card_sdiff u F
  have := card_inter_add_card_sdiff w F
  omega
def Sep (E : ℕ → ℕ → Prop) (D R : S) :=
  ∀ i ∈ R, ∀ j ∈ R, K E D i = K E D j → i = j
lemma plain (g : Good E V) (s : Sym E V) (h : IsD E V D) (c : Closed E V D) :
    P E (V \ D) ∧ (∀ x ∈ D, P E ((K E D x).erase x)) ∧
    ∀ R ⊆ D, Sep E D R → Free E V R := by
  have cl : ∀ x, Closed E V (K E D x) :=
    fun x i a j b e => closedK _ _ _ _ a _ (c _ (subK _ _ _ a) _ b e) e
  constructor
  · obtain ⟨u,t,p,e⟩ := best E V
    have eq : V \ D = u \ D := by
      ext i
      have l : i ∈ V → i ∉ u → i ∈ D := fun m n => (h i).mpr ⟨m,miss t p e n⟩
      grind
    rw [eq]
    exact (parts s c t p).2
  constructor
  · intro x a
    obtain ⟨u,t,p,e,d⟩ := single ((h x).mp a).2
    have n := disjoint_singleton_right.mp d
    have eq : (K E D x).erase x = u ∩ K E D x := by
      ext y
      have l : y ∈ K E D x → y ∉ u → x = y := fun b k =>
        incompatible g s h a b (R := {x,y}) ⟨u,t,p,e,by simp [n,k]⟩ (by simp) (by simp)
      grind
    rw [eq]
    exact (parts s (cl x) t p).1
  · intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _ _
      obtain ⟨u,t,p,e⟩ := best E V
      exact ⟨u,t,p,e,by simp⟩
    | @insert x R n ih =>
      intro t z
      have a := t (mem_insert_self x R)
      have v := ih (by grind) (fun i b j d => z i (by grind) j (by grind))
      have m := mix s (cl x) (single ((h x).mp a).2) v
      have k : ∀ y ∈ R, y ∉ K E D x := fun y b u =>
        n ((z y (by grind) x (by simp) (eqK (s.sub h.sub) a u)) ▸ b)
      have := selfK E a
      rwa [show {x} ∩ K E D x ∪ (R \ K E D x) = insert x R by ext; grind] at m
def Assign (E : ℕ → ℕ → Prop) (D A R : S) :=
  ∃ f : ℕ → S, Set.InjOn f ↑A ∧ ∀ a ∈ A, Disjoint (f a) R ∧ ∃ y ∈ D, E a y ∧ f a = K E D y
open Classical in
lemma hall (s : Sym E D) (A R : S) :
    Assign E D A R ↔ ∀ X ⊆ A, X.card ≤
      ((D.image (K E D)).filter (fun F => Disjoint F R ∧ ∃ x ∈ X, ∃ y ∈ F, E x y)).card := by
  classical
  constructor
  · rintro ⟨f,i,h⟩ X t
    rw [← card_image_of_injOn (f := f) (i.mono (show (↑X : Set ℕ) ⊆ ↑A from t))]
    apply card_le_card
    intro F m
    obtain ⟨a,b,rfl⟩ := mem_image.mp m
    obtain ⟨d,y,j,e,k⟩ := h a (t b)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y,j,k.symm⟩,d,a,b,y,k.symm ▸ selfK E j,e⟩
  · intro h
    let T := fun a : ↥A => (D.image (K E D)).filter
      (fun F => Disjoint F R ∧ ∃ y ∈ F, E a y)
    have ht : ∀ X : Finset ↥A, X.card ≤ (X.biUnion T).card := by
      intro X
      have k := h (X.image Subtype.val) (by
        intro a b
        obtain ⟨u,_,rfl⟩ := mem_image.mp b
        exact u.property)
      rw [card_image_of_injective _ Subtype.val_injective] at k
      apply k.trans
      apply card_le_card
      intro F b
      obtain ⟨m,d,x,i,y,j,e⟩ := mem_filter.mp b
      obtain ⟨a,l,rfl⟩ := mem_image.mp i
      exact mem_biUnion.mpr ⟨a,l,mem_filter.mpr ⟨m,d,y,j,e⟩⟩
    obtain ⟨f,i,p⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp ht
    refine ⟨fun a => if b : a ∈ A then f ⟨a,b⟩ else ∅,?_,?_⟩
    · intro a b x j e
      change a ∈ A at b
      change x ∈ A at j
      simp only [dite_eq_left b,dite_eq_left j] at e
      exact congrArg Subtype.val (i e)
    · intro a b
      simp only [dite_eq_left b]
      obtain ⟨m,d,y,j,e⟩ := mem_filter.mp (p ⟨a,b⟩)
      obtain ⟨x,k,l⟩ := mem_image.mp m
      rw [← l] at j
      exact ⟨d,y,subK _ _ _ j,e,l.symm.trans (eqK s k j).symm⟩
lemma assignStep (s : Sym E D) (t : R ⊆ D) (a : x ∉ A) :
    (Sep E D R ∧ Assign E D (insert x A) R) ↔
    ∃ y ∈ D, E x y ∧ y ∉ R ∧ Sep E D (insert y R) ∧ Assign E D A (insert y R) := by
  constructor
  · rintro ⟨z,f,i,h⟩
    obtain ⟨d,y,j,e,k⟩ := h x (by simp)
    rw [k,disjoint_left] at d
    have n : ∀ w ∈ R, K E D w ≠ K E D y := by
      intro w m l
      exact d (l ▸ selfK E (t m)) m
    refine ⟨y,j,e,d (selfK E j),?_,f,i.mono (by simp),?_⟩
    · unfold Sep at *
      grind
    · intro w m
      obtain ⟨b,u,v,o,l⟩ := h w (by simp [m])
      have q : y ∉ f w := by
        intro r
        rw [l] at r
        have u' : w = x := i (by simp [m]) (by simp) (l.trans ((eqK s v r).symm.trans k.symm))
        exact a (u' ▸ m)
      exact ⟨by simp [q,b],u,v,o,l⟩
  · rintro ⟨y,j,e,n,z,f,i,h⟩
    have q : ∀ w ∈ A, f w ≠ K E D y := by
      intro w m l
      have d := (h w m).1
      rw [l] at d
      exact disjoint_left.mp d (selfK E j) (by simp)
    refine ⟨fun u b v c => z u (by simp [b]) v (by simp [c]),
      fun w => if w = x then K E D y else f w,?_,?_⟩
    · intro u b v c
      change u ∈ insert x A at b
      change v ∈ insert x A at c
      have k : ∀ u ∈ A, ∀ v ∈ A, f u = f v → u = v := fun _ l _ m => i l m
      grind
    · intro w m
      rcases mem_insert.mp m with rfl|b
      · simp only [ite_true]
        refine ⟨disjoint_left.mpr ?_,y,j,e,rfl⟩
        intro u l p
        exact n ((z u (by simp [p]) _ (mem_insert_self _ _) (eqK s j l)) ▸ p)
      · simp only [ite_eq_right (show w ≠ x by grind)]
        obtain ⟨d,k⟩ := h w b
        exact ⟨d.mono_right (subset_insert _ _),k⟩
def IsA (E : ℕ → ℕ → Prop) (V D A : S) :=
  ∀ i, i ∈ A ↔ (i ∈ V ∧ i ∉ D) ∧ ∃ j ∈ D, E i j
lemma decomp (A : S) (g : Good E V) (s : Sym E V) (h : IsD E V D) (k : IsA E V D A) :
    P E ((V \ D) \ A) ∧ (∀ x ∈ D, P E ((K E D x).erase x)) ∧
    ∀ R ⊆ D, Free E V R ↔ Sep E D R ∧ Assign E D A R := by
  induction A using Finset.induction_on generalizing V with
  | empty =>
    have c : Closed E V D := by
      intro i a j b e
      by_contra n
      exact notMem_empty j ((k j).mpr ⟨⟨b,n⟩,i,a,s i (h.sub a) j b e⟩)
    obtain ⟨p,q,r⟩ := plain g s h c
    refine ⟨by simpa using p,q,?_⟩
    intro R t
    refine ⟨fun u => ⟨?_,fun _ => ∅,by simp,by simp⟩,fun w => r R t w.1⟩
    intro i a j b l
    exact incompatible g s h (t a) (l.symm ▸ selfK E (t b)) u a b
  | @insert x A n ih =>
    obtain ⟨⟨a,b⟩,y,j,e⟩ := (k x).mp (by simp)
    have m : ¬ Loose E V x := fun l => b ((h x).mpr ⟨a,l⟩)
    have f := edge g s a (h.sub j) e
    have hd : IsD E (V.erase x) D := by
      intro z
      by_cases l : z = x
      · subst z
        simp [b]
      rw [h z,mem_erase,same g m a (h.sub j) f ((h y).mp j).2 l]
      simp [l]
    have ha : IsA E (V.erase x) D A := by
      intro z
      specialize k z
      rw [mem_insert] at k
      rw [mem_erase]
      grind
    obtain ⟨p,q,r⟩ := ih (g.sub (erase_subset _ _)) (s.sub (erase_subset _ _)) hd ha
    rw [show (V \ D) \ insert x A = (V.erase x \ D) \ A by ext; grind]
    refine ⟨p,q,?_⟩
    intro R t
    rw [assignStep (s.sub h.sub) t n]
    constructor
    · intro u
      obtain ⟨w,l,o,z,v⟩ := cutFree u g m
      have d := (hd w).mpr ⟨mem_erase.mpr ⟨o.1.symm,l⟩,v.lo (by simp)⟩
      exact ⟨w,d,o.2.1,z,(r _ (by grind)).mp v⟩
    · rintro ⟨w,l,o,z,v⟩
      have u := (r (insert w R) (by grind)).mpr v
      have d := restore a (h.sub l) (edge g s a (h.sub l) o) (dropRank g m) u
        (mem_insert_self w R)
      rwa [show ((insert w R).erase x).erase w = R by ext; grind] at d
lemma sepIff (s : Sym E D) (t : R ⊆ D) :
    Sep E D R ↔ ∀ F ∈ D.image (K E D), (F ∩ R).card ≤ 1 := by
  constructor
  · intro h F m
    obtain ⟨i,a,rfl⟩ := mem_image.mp m
    apply card_le_one.mpr
    intro x b y c
    obtain ⟨u,v⟩ := mem_inter.mp b
    obtain ⟨l,k⟩ := mem_inter.mp c
    exact h x v y k ((eqK s a u).trans (eqK s a l).symm)
  · intro h i a j b e
    have m := h _ (mem_image_of_mem (K E D) (t a))
    exact card_le_one.mp m i (mem_inter.mpr ⟨selfK E (t a),a⟩)
      j (mem_inter.mpr ⟨e.symm ▸ selfK E (t b),b⟩)
end Geo
open Geo
theorem Conjectures.Goldbach.Gh003GeographyLossDecomposition : (by
  classical
  exact
    ∀ (V : Finset ℕ) (E : ℕ → ℕ → Prop),
      (∀ x ∈ V, ¬ E x x) →
      (∀ x ∈ V, ∀ y ∈ V, E x y → E y x) →
      ∀ L : Finset ℕ → ℕ → Prop,
        (∀ S ⊆ V, ∀ x ∈ S, (L S x ↔ (∀ y ∈ S, E x y → ¬ L (S.erase x) y))) →
        let D := V.filter (L V)
        let A := (V \ D).filter (fun x => ∃ y ∈ D, E x y)
        let K := fun i : ℕ => D.filter (fun j => ∀ X ⊆ D, i ∈ X → j ∉ X →
          ∃ x ∈ X, ∃ y ∈ D \ X, E x y)
        let B := D.image K
        let P := fun U : Finset ℕ =>
          ∃ f : ℕ → ℕ, ∀ i ∈ U, f i ∈ U ∧ f (f i) = i ∧ E i (f i)
        P ((V \ D) \ A) ∧
        (∀ F ∈ B, ∀ x ∈ F, P (F.erase x)) ∧
        ∀ R ⊆ V,
          ((∀ x ∈ R, ∀ T ⊆ R.erase x, L (V \ T) x) ↔
           (R ⊆ D ∧ (∀ F ∈ B, (F ∩ R).card ≤ 1) ∧
             ∀ X ⊆ A, X.card ≤
               (B.filter (fun F => Disjoint F R ∧ ∃ x ∈ X, ∃ y ∈ F, E x y)).card))) := by
  classical
  intro V E g s L hl
  let D := V.filter (L V)
  let A := (V \ D).filter (fun x => ∃ y ∈ D, E x y)
  have h : IsD E V D := by
    intro i
    exact mem_filter.trans (and_congr_right fun a => gameAll g s hl V (Subset.refl _) i a)
  have k : IsA E V D A := by
    intro i
    simp only [A,mem_filter,mem_sdiff]
  obtain ⟨p,q,r⟩ := decomp A g s h k
  refine ⟨p,?_,?_⟩
  · intro F m x a
    obtain ⟨i,b,l⟩ := mem_image.mp m
    change K E D i = F at l
    subst F
    have u := q x (subK _ _ _ a)
    rw [eqK (Sym.sub s h.sub) b a] at u
    exact u
  · intro R t
    have u : (∀ x ∈ R, ∀ T ⊆ R.erase x, L (V \ T) x) ↔ Free E V R := by
      rw [freeIff]
      exact forall_congr' fun x => forall_congr' fun a => forall_congr' fun T =>
        forall_congr' fun b => gameAll g s hl _ sdiff_subset x (mem_sdiff.mpr ⟨t a,by grind⟩)
    rw [u]
    have v := Sym.sub s h.sub
    constructor
    · intro m
      have d : R ⊆ D := fun x a => (h x).mpr ⟨t a,m.lo a⟩
      obtain ⟨z,w⟩ := (r R d).mp m
      exact ⟨d,(sepIff v d).mp z,(hall v A R).mp w⟩
    · rintro ⟨d,z,w⟩
      exact (r R d).mpr ⟨(sepIff v d).mpr z,(hall v A R).mpr w⟩
