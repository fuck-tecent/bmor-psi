import Conjectures.MathEncyclopedia.SumnerTournament.Defs

section
open Finset
open scoped Classical

namespace Arborescence

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Tree (V : Type*) where
  root : V
  parent : V → V
  rank : V → ℕ
  lower : ∀ x, x ≠ root → rank (parent x) < rank x

variable {V : Type*} (T : Tree V) {M k : ℕ} (arc : ℕ → ℕ → Prop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Leaf (x : V) : Prop := ¬∃ y : V, y ≠ T.root ∧ T.parent y = x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Feedback (M : ℕ) : Prop :=
  ∀ j i, j < i → i < M → i-j ≤ 2*((Ioc j i).filter (arc j)).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Partial (M k : ℕ) (f : V → ℕ) : Prop where
  root : f T.root = 0
  bound : ∀ x, f x < k ∨ f x = M
  unique : ∀ x y, f x < M → f x = f y → x = y
  edge : ∀ x, x ≠ T.root → f x < M →
      f (T.parent x) < f x ∧ arc (f (T.parent x)) (f x)
  greedy : ∀ x i, x ≠ T.root → f (T.parent x) < i → i < f x → i < k →
      arc (f (T.parent x)) i →
      ∃ y, f y = i ∧ f (T.parent y) ≤ f (T.parent x)

variable [Fintype V]

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem preferred_min (S : Finset V) (score : V → ℕ) (y : V) (hn : S.Nonempty) :
    ∃ x ∈ S, (∀ z ∈ S, score x ≤ score z) ∧ (y ∈ S → score y = 0 → x = y) := by
  by_cases h : y ∈ S ∧ score y = 0
  · exact ⟨y,h.1,fun z _ => by rw [h.2]; omega,fun _ _ => rfl⟩
  obtain ⟨x,hx,least⟩ := exists_min_image S score hn
  exact ⟨x,hx,least,fun hy hzero => (h ⟨hy,hzero⟩).elim⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem scan (p : V) (hM : 0 < M) (hk : 1 ≤ k) (hkM : k ≤ M) :
    ∃ f, Partial T arc M k f ∧
      (2 ≤ k → p ≠ T.root → T.parent p = T.root → arc 0 1 → f p = 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      let f := fun x : V => if x = T.root then 0 else M
      refine ⟨f, ⟨by simp [f], ?_, ?_, ?_, ?_⟩, by omega⟩
      · intro x
        by_cases e : x = T.root <;> simp [f,e]
      · intro x y hx he
        by_cases e : x = T.root
        · by_cases e' : y = T.root
          · exact e.trans e'.symm
          · simp [f,e,e'] at he
            omega
        · simp [f,e] at hx
      · intro x hx hlt
        simp [f,hx] at hlt
      · intro x i _ hp _ hi
        omega
    obtain ⟨f,H,pref⟩ := ih (by omega) (by omega)
    let S := univ.filter fun x : V =>
      x ≠ T.root ∧ f x = M ∧ f (T.parent x) < k ∧ arc (f (T.parent x)) k
    have active : p ≠ T.root → T.parent p = T.root → arc 0 1 →
        (p ∈ S ∧ f (T.parent p) = 0 ∧ k = 1) ∨ (f p = 1 ∧ 1 < k) := by
      intro pr pp ha
      by_cases hk : 1 < k
      · exact Or.inr ⟨pref hk pr pp ha,hk⟩
      have zero := H.root
      have hr : f p ≠ 0 := fun e => pr (H.unique p T.root (by omega) (e.trans zero.symm))
      have hp : f p = M := by have := H.bound p; omega
      have pk : k = 1 := by omega
      have par : f (T.parent p) = 0 := pp ▸ H.root
      exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,pr,hp,by omega,by rw [par,pk]; exact ha⟩,
        par,pk⟩
    by_cases hs : S.Nonempty
    · obtain ⟨y,hy,least,priority⟩ := preferred_min S (fun x => f (T.parent x)) p hs
      obtain ⟨yr,yM,yp,ya⟩ := (mem_filter.mp hy).2
      let g := fun x => if x = y then k else f x
      have prev : ∀ x, g x < k → g x = f x := by
        intro x hx
        by_cases e : x = y
        · simp [g,e] at hx
        · simp [g,e]
      have stays : ∀ x, f x < k → g x = f x := by
        intro x hx
        have e : x ≠ y := by rintro rfl; omega
        simp [g,e]
      have old : ∀ x, g x ≤ f x := by
        intro x
        by_cases e : x = y
        · simp only [g,e,if_true,yM]
          omega
        · simp [g,e]
      refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [stays T.root (by rw [H.root]; omega), H.root]
      · intro x
        by_cases e : x = y
        · simp [g,e]
        · have := H.bound x
          simp only [g,e,if_false]
          omega
      · intro x z hx he
        by_cases e : x = y
        · by_cases e' : z = y
          · exact e.trans e'.symm
          · have := H.bound z
            simp [g,e,e'] at he
            omega
        · by_cases e' : z = y
          · have := H.bound x
            simp [g,e,e'] at he
            omega
          · apply H.unique x z
            · simpa [g,e] using hx
            · simpa [g,e,e'] using he
      · intro x hx hlt
        by_cases e : x = y
        · rw [e, stays _ yp]
          simpa [g] using And.intro yp ya
        · have fx : g x = f x := by simp [g,e]
          rw [fx] at hlt ⊢
          obtain ⟨hp,ha⟩ := H.edge x hx hlt
          have := H.bound x
          rw [stays _ (by omega)]
          exact ⟨hp,ha⟩
      · intro x i hx hp hlt hi ha
        have ee := prev (T.parent x) (by omega)
        rw [ee] at hp ha ⊢
        have oldx := old x
        by_cases eq : i = k
        · subst i
          have := H.bound x
          have xS : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx,by omega,hp,ha⟩
          exact ⟨y,by simp [g],(old _).trans (least x xS)⟩
        obtain ⟨z,hz,hpz⟩ := H.greedy x i hx hp (by omega) (by omega) ha
        exact ⟨z,(stays z (by omega)).trans hz,(old _).trans hpz⟩
      · intro _ pr pp ha
        rcases active pr pp ha with ⟨mem,zero,one⟩ | ⟨old,lt⟩
        · have eq := priority mem zero
          simp [g,eq,one]
        · exact (stays _ (by omega)).trans old
    · refine ⟨f,⟨H.root,?_,H.unique,H.edge,?_⟩,?_⟩
      · intro x
        have := H.bound x
        omega
      · intro x i hx hp hlt hi ha
        by_cases e : i = k
        · subst i
          have := H.bound x
          exact (hs ⟨x,mem_filter.mpr ⟨mem_univ _,hx,by omega,hp,ha⟩⟩).elim
        exact H.greedy x i hx hp hlt (by omega) ha
      · intro _ pr pp ha
        rcases active pr pp ha with ⟨mem,_,_⟩ | ⟨old,_⟩
        · exact (hs ⟨p,mem⟩).elim
        · exact old

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem crossing {f : V → ℕ} (H : Partial T arc M M f)
    (missing : ∃ x, f x = M) (i : ℕ) (hi : i < M) (free : ∀ x, f x ≠ i) :
    ∃ y : V, y ≠ T.root ∧ f (T.parent y) < i ∧ i < f y ∧
      ∀ z : V, z ≠ T.root → f (T.parent y) < f (T.parent z) →
        f (T.parent z) ≤ i → f z ≤ i := by
  let S := univ.filter fun x => i < f x
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image S T.rank ne
  have fx := (mem_filter.mp hx).2
  have xr : x ≠ T.root := by
    rintro rfl
    have := H.root
    omega
  have xp : f (T.parent x) < i := by
    have := free (T.parent x)
    by_contra hf
    have lower := T.lower x xr
    have high := hmin (T.parent x) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    omega
  let Q := univ.filter fun y =>
    y ≠ T.root ∧ f (T.parent y) < i ∧ i < f y
  have hn : Q.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,xr,xp,fx⟩⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image Q (fun y => f (T.parent y)) hn
  obtain ⟨yr,yp,fy⟩ := (mem_filter.mp hy).2
  refine ⟨y,yr,yp,fy,?_⟩
  intro z zr h1 h2
  have := free (T.parent z)
  by_contra h3
  have hz : z ∈ Q := mem_filter.mpr ⟨mem_univ _,zr,by omega,by omega⟩
  exact (not_le.mpr h1) (hmax z hz)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem interval {f : V → ℕ} (H : Partial T arc M M f)
    (feedback : Feedback arc M) (missing : ∃ x, f x = M)
    (i : ℕ) (hi : i < M) (free : ∀ x, f x ≠ i) :
    ∃ j < i, i-j ≤ (univ.filter fun x => j < f x ∧ f x ≤ i).card +
      ((univ.filter fun x => j < f x ∧ f x ≤ i).filter (Leaf T)).card := by
  obtain ⟨y,yr,yp,fy,closed⟩ := crossing T arc H missing i hi free
  let j := f (T.parent y)
  let B := univ.filter fun x => j < f x ∧ f x ≤ i
  let S := B.filter fun x => f (T.parent x) ≤ j
  let C := B.filter fun x => ¬ f (T.parent x) ≤ j
  let A := (Ioc j i).filter (arc j)
  let D := B.filter fun x => ¬ Leaf T x
  have hS : A.card ≤ S.card := by
    apply card_le_card_of_surjOn f
    intro s hs
    obtain ⟨hsi,ha⟩ := mem_filter.mp hs
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hsi
    obtain ⟨z,hz,hp⟩ := H.greedy y s yr hl (by omega) (by omega) ha
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,hp⟩,hz⟩
  have hC : D.card ≤ C.card := by
    apply card_le_card_of_surjOn T.parent
    intro x hx
    obtain ⟨xb,xd⟩ := mem_filter.mp hx
    obtain ⟨xl,xr⟩ := (mem_filter.mp xb).2
    obtain ⟨z,zr,pz⟩ := not_not.mp xd
    have zp : j < f (T.parent z) := by rw [pz]; exact xl
    have zm : f z ≤ i := closed z zr zp (by rw [pz]; exact xr)
    have ze := (H.edge z zr (by omega)).1
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,zm⟩,
      not_le.mpr zp⟩,pz⟩
  have split : S.card + C.card = B.card :=
    card_filter_add_card_filter_not (s := B) (fun x => f (T.parent x) ≤ j)
  have leaves : (B.filter (Leaf T)).card + D.card = B.card :=
    card_filter_add_card_filter_not (s := B) (Leaf T)
  have feed : i-j ≤ 2*A.card := feedback j i yp hi
  refine ⟨j,yp,?_⟩
  change i-j ≤ B.card+(B.filter (Leaf T)).card
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def beforeSet (f : V → ℕ) (k : ℕ) := univ.filter fun x => f x < k

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bound {f : V → ℕ} (H : Partial T arc M M f)
    (feedback : Feedback arc M) (missing : ∃ x, f x = M) (k : ℕ) (hk : k ≤ M) :
    k ≤ (beforeSet f k).card + ((beforeSet f k).filter (Leaf T)).card := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => omega
    | succ i =>
      by_cases h : ∃ x, f x = i
      · obtain ⟨x,hx⟩ := h
        have sub : beforeSet f i ⊂ beforeSet f (i+1) := by
          constructor
          · intro y hy
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans (by omega)⟩
          · intro rev
            have hi : x ∈ beforeSet f (i+1) := mem_filter.mpr ⟨mem_univ _,by omega⟩
            have := (mem_filter.mp (rev hi)).2
            omega
        have hA := card_lt_card sub
        have hL := card_le_card (filter_subset_filter (Leaf T) sub.1)
        have := ih i (by omega) (by omega)
        omega
      · obtain ⟨j,hj,intervalCost⟩ :=
          interval T arc H feedback missing i (by omega) (not_exists.mp h)
        let B := univ.filter fun x => j < f x ∧ f x ≤ i
        have eq : beforeSet f (i+1) = beforeSet f (j+1) ∪ B := by
          ext x
          simp [beforeSet,B]
          omega
        have disj : Disjoint (beforeSet f (j+1)) B := by
          rw [disjoint_left]
          intro x hx hb
          have := (mem_filter.mp hx).2
          have := (mem_filter.mp hb).2
          omega
        have disj' : Disjoint ((beforeSet f (j+1)).filter (Leaf T)) (B.filter (Leaf T)) :=
          disj.mono (filter_subset _ _) (filter_subset _ _)
        rw [eq,filter_union,card_union_of_disjoint disj,card_union_of_disjoint disj']
        have := ih (j+1) (by omega) (by omega)
        change i-j ≤ B.card + (B.filter (Leaf T)).card at intervalCost
        omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_leaf {f : V → ℕ} (H : Partial T arc M M f)
    (missing : ∃ x, f x = M) : ∃ x, Leaf T x ∧ f x = M := by
  let S := univ.filter fun x => f x = M
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S T.rank ne
  have fx := (mem_filter.mp hx).2
  refine ⟨x,?_,fx⟩
  rintro ⟨y,yr,py⟩
  have fy : f y = M := by
    rcases H.bound y with hy | hy
    · have hp := (H.edge y yr hy).1
      rw [py] at hp
      omega
    · exact hy
  have lt := T.lower y yr
  rw [py] at lt
  exact (not_le.mpr lt) (hmax y (mem_filter.mpr ⟨mem_univ _,fy⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem ordered (p : V) (feedback : Feedback arc M) (nonempty : 1 ≤ M)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ M+1) :
    ∃ f : V → ℕ, Function.Injective f ∧ f T.root = 0 ∧ (∀ x, f x < M) ∧
    (∀ x, x ≠ T.root → f (T.parent x) < f x ∧ arc (f (T.parent x)) (f x)) ∧
    (2 ≤ M → p ≠ T.root → T.parent p = T.root → f p = 1) := by
  obtain ⟨f,H,pref⟩ := scan T arc p nonempty nonempty (le_refl M)
  have full : ∀ x, f x < M := by
    intro y
    by_contra hy
    have missing : ∃ x, f x = M := ⟨y,(H.bound y).resolve_left hy⟩
    obtain ⟨x,leaf,fx⟩ := missing_leaf T arc H missing
    have hx : x ∉ beforeSet f M := by simp [beforeSet,fx]
    have h1 : beforeSet f M ⊂ univ :=
      ⟨subset_univ _,fun rev => hx (rev (mem_univ x))⟩
    have h2 : (beforeSet f M).filter (Leaf T) ⊂ univ.filter (Leaf T) :=
      ⟨filter_subset_filter (Leaf T) h1.1,fun rev =>
        hx (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,leaf⟩))).1⟩
    have hV := card_lt_card h1
    rw [card_univ] at hV
    have hL := card_lt_card h2
    have := bound T arc H feedback missing M (le_refl M)
    omega
  refine ⟨f,fun x y eq => H.unique x y (full x) eq,H.root,full,
    fun x hx => H.edge x hx (full x), ?_⟩
  intro hm pr pp
  apply pref hm pr pp
  by_contra bad
  have ff := feedback 0 1 (by omega) hm
  have emp : (Ioc 0 1).filter (arc 0) = ∅ := by
    ext z
    simp
    intro l r
    rw [l] at r
    exact bad r
  rw [emp,card_empty] at ff
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def move (i j k : ℕ) := if k = i then j else if i < k ∧ k ≤ j then k-1 else k

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem move_injective {i j : ℕ} (h : i < j) : Function.Injective (move i j) := by
  intro k l he
  unfold move at he
  split_ifs at he <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lost {i j k l : ℕ} (h : i < j) (old : k < l)
    (rev : ¬ move i j k < move i j l) : k = i ∧ i < l ∧ l ≤ j := by
  unfold move at rev
  split_ifs at rev <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gained {i j k : ℕ} (h : i < k) (h' : k ≤ j) :
    move i j k < move i j i := by
  unfold move
  split_ifs <;> omega

variable {W : Type*} [Fintype W] (R : W → W → Prop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def forward (g : W → Fin (Fintype.card W)) :=
  (univ : Finset (W × W)).filter fun e => R e.1 e.2 ∧ g e.1 < g e.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem median (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (nonempty : 0 < Fintype.card W) :
    ∃ w : ℕ → W, (∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j)
      ∧ Feedback (fun i j => R (w i) (w j)) (Fintype.card W) := by
  let S := (univ : Finset (W → Fin (Fintype.card W))).filter Function.Injective
  have ne : S.Nonempty := ⟨Fintype.equivFin W,
    mem_filter.mpr ⟨mem_univ _,(Fintype.equivFin W).injective⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image S (fun g => (forward R g).card) ne
  have inj := (mem_filter.mp hf).2
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩
  let e := Equiv.ofBijective f bij
  let w := fun k : ℕ => e.symm (if h : k < Fintype.card W then ⟨k,h⟩ else ⟨0,nonempty⟩)
  have pos : ∀ i, i < Fintype.card W → (f (w i)).val = i := by
    intro i hi
    change (e (e.symm _)).val = i
    rw [Equiv.apply_symm_apply]
    simp [hi]
  have atPos : ∀ x, w (f x).val = x :=
    fun x => inj (Fin.val_inj.mp (pos _ (f x).isLt))
  have wu : ∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j := by
    intro i j hi hj he
    have h1 := pos i hi
    rw [he,pos _ hj] at h1
    exact h1.symm
  refine ⟨w,wu,?_⟩
  intro i j hij hj
  have hi := hij.trans hj
  have valid : ∀ k, k < Fintype.card W → move i j k < Fintype.card W := by
    intro k hk
    unfold move
    split_ifs <;> omega
  let g := fun x => (⟨move i j (f x).val,valid _ (f x).isLt⟩ : Fin (Fintype.card W))
  have ginj : Function.Injective g := by
    intro x y he
    exact inj (Fin.val_inj.mp (move_injective hij (congrArg Fin.val he)))
  have maxle := hmax g (mem_filter.mpr ⟨mem_univ _,ginj⟩)
  let A := (Ioc i j).filter fun k => R (w i) (w k)
  let B := (Ioc i j).filter fun k => ¬ R (w i) (w k)
  have hA : (forward R f \ forward R g).card ≤ A.card := by
    apply card_le_card_of_surjOn (fun k => (w i,w k))
    rintro ⟨x,y⟩ he
    obtain ⟨hfwd,hrev⟩ := mem_sdiff.mp he
    obtain ⟨hr,hxy⟩ := (mem_filter.mp hfwd).2
    have hg : ¬g x < g y := fun h => hrev (mem_filter.mpr ⟨mem_univ _,hr,h⟩)
    obtain ⟨hx,hlo,hhi⟩ := lost (k := (f x).val) (l := (f y).val) hij hxy hg
    have xx : w i = x := by rw [←hx,atPos]
    refine ⟨(f y).val,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,?_⟩,?_⟩
    · rw [xx,atPos]
      exact hr
    · simp only [xx,atPos]
  have hB : B.card ≤ (forward R g \ forward R f).card := by
    apply card_le_card_of_injOn (fun k => (w k,w i))
    · intro k hk
      obtain ⟨h0,hn⟩ := mem_filter.mp hk
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h0
      have hh := hu.trans_lt hj
      have hr := (total (w i) (w k) (fun he => hl.ne (wu i k hi hh he))).resolve_left hn
      apply mem_sdiff.mpr
      constructor
      · refine mem_filter.mpr ⟨mem_univ _,hr,?_⟩
        change move i j (f (w k)).val < move i j (f (w i)).val
        rw [pos _ hh,pos _ hi]
        exact gained hl hu
      · intro bad
        have rev : (f (w k)).val < (f (w i)).val := (mem_filter.mp bad).2.2
        rw [pos _ hh,pos _ hi] at rev
        omega
    · intro k hk l hl he
      have klt := (mem_Ioc.mp (mem_filter.mp hk).1).2.trans_lt hj
      have llt := (mem_Ioc.mp (mem_filter.mp hl).1).2.trans_lt hj
      exact wu k l klt llt (congrArg Prod.fst he)
  have hm := card_sdiff_add_card (forward R f) (forward R g)
  have hn := card_sdiff_add_card (forward R g) (forward R f)
  rw [union_comm] at hn
  have eq : A.card+B.card = j-i := by
    rw [← Nat.card_Ioc]
    exact card_filter_add_card_filter_not _
  change j-i ≤ 2*A.card
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dross_havet_preferred (p : V)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x) (nonempty : 0 < Fintype.card W)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ Fintype.card W+1) :
    ∃ (g : V → W) (w : ℕ → W), Function.Injective g ∧
      (∀ x, x ≠ T.root → R (g (T.parent x)) (g x)) ∧
      (∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j) ∧
      Feedback (fun i j => R (w i) (w j)) (Fintype.card W) ∧
      g T.root = w 0 ∧ (p ≠ T.root → T.parent p = T.root → g p = w 1) := by
  obtain ⟨w,wu,feedback⟩ := median R total nonempty
  obtain ⟨f,inj,root,bounded,edge,pref⟩ :=
    ordered T (fun i j => R (w i) (w j)) p feedback nonempty size
  refine ⟨fun x => w (f x),w,?_,fun x hx => (edge x hx).2,wu,feedback,?_,?_⟩
  · intro x y he
    exact inj (wu _ _ (bounded x) (bounded y) he)
  · exact congrArg w root
  · intro pr pp
    have lt := (edge p pr).1
    rw [pp,root] at lt
    have := bounded p
    exact congrArg w (pref (by omega) pr pp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dross_havet (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (nonempty : 0 < Fintype.card W)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ Fintype.card W+1) :
    ∃ g : V → W, Function.Injective g ∧ (∀ x, x ≠ T.root → R (g (T.parent x)) (g x)) := by
  obtain ⟨g,_,inj,edge,_⟩ := dross_havet_preferred T R T.root total nonempty size
  exact ⟨g,inj,edge⟩

end Arborescence
end
