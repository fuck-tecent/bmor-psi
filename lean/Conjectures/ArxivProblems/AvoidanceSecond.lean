import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Filter.AtTopBot.Basic

/- Ulfarsson, arXiv:2603.16004. Prior formalization report:
https://lefttosolve.com/p/arxiv-2603.16004 .
Independent argument: keep a witness and inflate one monochromatic monotone
block. Among embeddings of either orientation, minimize the set of positions
outside the block. All subsequent witnesses must then have the same projected
endpoints, so their first/last comparisons agree. That excludes the reverse. -/

namespace PairedPatternsS
open Finset

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
variable {k n : ℕ}

def rev (p : Perm k) : Perm k := Fin.revPerm.trans p

lemma rev_rev (p : Perm k) : rev (rev p) = p := by
  apply Equiv.ext
  intro i
  change p i.rev.rev = p i
  rw [Fin.rev_rev]

def Has (w : Perm n) (p : Perm k) : Prop :=
  ∃ g : Fin k → Fin n, StrictMono g ∧ ∀ i j, (p i < p j ↔ w (g i) < w (g j))

lemma rev_has {w : Perm n} {p : Perm k} (h : Has w p) : Has (rev w) (rev p) := by
  obtain ⟨g,hg,hp⟩ := h
  refine ⟨fun i => (g i.rev).rev, fun _ _ h => Fin.rev_lt_rev.mpr
    (hg (Fin.rev_lt_rev.mpr h)), ?_⟩
  intro i j
  change p i.rev < p j.rev ↔ w (g i.rev).rev.rev < w (g j.rev).rev.rev
  rw [Fin.rev_rev,Fin.rev_rev]
  exact hp _ _

def Rising (w : Perm n) (T : Finset (Fin n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → w x < w y

def Falling (w : Perm n) (T : Finset (Fin n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → w y < w x

lemma long_chain (w : Perm n) (i j : ℕ) (S : Finset (Fin n)) (hs : 2^(i+j) ≤ S.card) :
    (∃ T ⊆ S, i ≤ T.card ∧ Rising w T) ∨ (∃ T ⊆ S, j ≤ T.card ∧ Falling w T) := by
  induction i generalizing j S with
  | zero => exact Or.inl ⟨∅,empty_subset _, Nat.zero_le _,fun _ h => by simp at h⟩
  | succ i ih =>
    induction j generalizing S with
    | zero => exact Or.inr ⟨∅,empty_subset _, Nat.zero_le _,fun _ h => by simp at h⟩
    | succ j jh =>
      have hne : S.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos _) hs)
      let x := S.min' hne
      have hx : x ∈ S := S.min'_mem hne
      have low (y : Fin n) (hy : y ∈ S) : x ≤ y := S.min'_le y hy
      let A := S.filter fun y => w x < w y
      let B := S.filter fun y => w y < w x
      have sub : S ⊆ insert x (A ∪ B) := by
        intro y hy
        rcases lt_trichotomy (w x) (w y) with h|h|h
        · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hy,h⟩))
        · exact mem_insert.mpr (Or.inl (w.injective h).symm)
        · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hy,h⟩))
      have hle := (card_le_card sub).trans (card_insert_le _ _)
      have hsum := card_union_le A B
      have hh : 2^(i+(j+1)) ≤ A.card ∨ 2^((i+1)+j) ≤ B.card := by
        rw [show (i+1)+(j+1) = (i+(j+1))+1 by omega, pow_succ] at hs
        rw [show (i+1)+j=i+(j+1) by omega]
        omega
      rcases hh with ha|hb
      · have hsub : A ⊆ S := filter_subset _ _
        rcases ih _ A ha with ⟨T,ht,hc,hr⟩ | ⟨T,ht,hc,hr⟩
        · have hn : x ∉ T := fun h => lt_irrefl _ (mem_filter.mp (ht h)).2
          refine Or.inl ⟨insert x T,insert_subset hx (ht.trans hsub), ?_, ?_⟩
          · rw [card_insert_of_notMem hn]
            omega
          intro a h1 b h2 hab
          rcases mem_insert.mp h2 with rfl|hm
          · exact ((low a (insert_subset hx (ht.trans hsub) h1)).not_gt hab).elim
          rcases mem_insert.mp h1 with rfl|hn'
          · exact (mem_filter.mp (ht hm)).2
          · exact hr _ hn' _ hm hab
        · exact Or.inr ⟨T,ht.trans hsub,hc,hr⟩
      · have hsub : B ⊆ S := filter_subset _ _
        rcases jh B hb with ⟨T,ht,hc,hr⟩ | ⟨T,ht,hc,hr⟩
        · exact Or.inl ⟨T,ht.trans hsub,hc,hr⟩
        have hn : x ∉ T := fun h => lt_irrefl _ (mem_filter.mp (ht h)).2
        refine Or.inr ⟨insert x T,insert_subset hx (ht.trans hsub), ?_, ?_⟩
        · rw [card_insert_of_notMem hn]
          omega
        intro a h1 b h2 hab
        rcases mem_insert.mp h2 with rfl|hm
        · exact ((low a (insert_subset hx (ht.trans hsub) h1)).not_gt hab).elim
        rcases mem_insert.mp h1 with rfl|hn'
        · exact (mem_filter.mp (ht hm)).2
        · exact hr _ hn' _ hm hab

abbrev Sig (k : ℕ) := Fin k → Bool × Bool

noncomputable def threshold (k : ℕ) : ℕ := Fintype.card (Sig k) * 2^(k+k) + k + 1

structure Reservoir (w : Perm n) (E : Finset (Fin n)) (a : Fin n)
    (s : Fin k → Fin n) (up : Bool) : Prop where
  out : a ∉ E
  mono : StrictMono s
  direction : ∀ i j, i < j → (w (s i) < w (s j) ↔ up = true)
  horiz : ∀ x ∈ E, ∀ i, (x < s i ↔ x < a) ∧ (s i < x ↔ a < x)
  vert : ∀ x ∈ E, ∀ i, (w x < w (s i) ↔ w x < w a) ∧ (w (s i) < w x ↔ w a < w x)

lemma reservoir (w : Perm n) (g : Fin k → Fin n) (hn : threshold k ≤ n) :
    ∃ a s up, Reservoir w (univ.image g) a (k := k) s up := by
  classical
  let E := univ.image g
  let f : Fin n → Sig k := fun x i => (decide (g i < x), decide (w (g i) < w x))
  have he : E.card ≤ k := card_image_le.trans (le_of_eq (card_fin k))
  have count := card_add_card_compl E
  rw [Fintype.card_fin] at count
  have hcard : (univ : Finset (Sig k)).card * 2^(k+k) < Eᶜ.card := by
    rw [card_univ]
    unfold threshold at hn
    omega
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ => mem_univ _) hcard
  let S := Eᶜ.filter (fun x => f x = b)
  have hs : 2^(k+k) < S.card := hb
  obtain ⟨a,ha⟩ := card_pos.mp (lt_trans (Nat.two_pow_pos _) hs)
  have out (x : Fin n) (hx : x ∈ S) : x ∉ E := mem_compl.mp (mem_filter.mp hx).1
  obtain ⟨T,ht,hc,hu⟩ : ∃ T ⊆ S, k ≤ T.card ∧ (Rising w T ∨ Falling w T) := by
    rcases long_chain w k k S hs.le with ⟨T,hT,hc,hr⟩|⟨T,hT,hc,hr⟩
    · exact ⟨T,hT,hc,Or.inl hr⟩
    · exact ⟨T,hT,hc,Or.inr hr⟩
  obtain ⟨U,hU,hcardU⟩ := exists_subset_card_eq hc
  let s : Fin k → Fin n := U.orderEmbOfFin hcardU
  have sm : StrictMono s := (U.orderEmbOfFin hcardU).strictMono
  have st (i) : s i ∈ T := hU (U.orderEmbOfFin_mem hcardU i)
  have ss (i) : s i ∈ S := ht (st i)
  have align (x : Fin n) (hx : x ∈ E) (i : Fin k) :
      (x < s i ↔ x < a) ∧ (w x < w (s i) ↔ w x < w a) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have h : f (s i) = f a := (mem_filter.mp (ss i)).2.trans (mem_filter.mp ha).2.symm
    have hr := congrFun h j
    simpa [f] using hr
  have both {x y z : Fin n} (a : x ≠ y) (b : x ≠ z) (h : x < y ↔ x < z) :
      y < x ↔ z < x := by
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left a, or_iff_left b,h]
  obtain ⟨up,hup⟩ : ∃ u : Bool, ∀ i j, i < j → (w (s i) < w (s j) ↔ u = true) := by
    rcases hu with hr|hr
    · exact ⟨true,fun _ _ hij => iff_of_true (hr _ (st _) _ (st _) (sm hij)) rfl⟩
    · exact ⟨false,fun _ _ hij => iff_of_false (hr _ (st _) _ (st _) (sm hij)).not_gt
        (by decide)⟩
  refine ⟨a,s,up,out a ha,sm,hup,?_,?_⟩
  · intro x hx i
    exact ⟨(align x hx i).1, both (fun h => out _ (ss i) (h ▸ hx))
      (fun h => out a ha (h ▸ hx)) (align x hx i).1⟩
  · intro x hx i
    exact ⟨(align x hx i).2, both (fun h => out _ (ss i) ((w.injective h) ▸ hx))
      (fun h => out a ha ((w.injective h) ▸ hx)) (align x hx i).2⟩

abbrev U (n : ℕ) := Fin n ×ₗ Fin n

def fst (x : U n) : Fin n := (ofLex x).1
def snd (x : U n) : Fin n := (ofLex x).2

def ordinate (w : Perm n) (up : Bool) (x : U n) : U n :=
  toLex (w (fst x), if up then snd x else (snd x).rev)

lemma fst_le {x y : U n} (h : x ≤ y) : fst x ≤ fst y := by
  rcases Prod.Lex.le_iff.mp h with h|h
  · exact h.le
  · exact h.1.le

lemma ord_compare (w : Perm n) (up : Bool) {x y : U n} (h : x < y) :
    ordinate w up x < ordinate w up y ↔
      (w (fst x) < w (fst y) ∨ fst x = fst y ∧ up = true) := by
  have ht : fst x < fst y ∨ fst x = fst y ∧ snd x < snd y := Prod.Lex.lt_iff.mp h
  rw [Prod.Lex.lt_iff]
  change (w (fst x) < w (fst y) ∨ w (fst x) = w (fst y) ∧
    (if up then snd x else (snd x).rev) < (if up then snd y else (snd y).rev)) ↔ _
  rw [w.injective.eq_iff]
  rcases ht with ht|⟨_,hs⟩
  · simp [ht.ne]
  · cases up <;> simp [Fin.rev_lt_rev,hs.not_gt,hs]

lemma ord_inj (w : Perm n) (up : Bool) : Function.Injective (ordinate w up) := by
  intro x y h
  have h1 : w (fst x) = w (fst y) := congrArg fst h
  have h2 : (if up then snd x else (snd x).rev) =
      (if up then snd y else (snd y).rev) := congrArg snd h
  have ht : snd x = snd y := by
    cases up
    · exact Fin.rev_involutive.injective h2
    · exact h2
  exact ofLex.injective (Prod.ext (w.injective h1) ht)

def Reads (w : Perm n) (up : Bool) (p : Perm k) (g : Fin k → U n) : Prop :=
  StrictMono g ∧ ∀ i j, (p i < p j ↔ ordinate w up (g i) < ordinate w up (g j))

lemma compare_all {α β : Type} [LinearOrder α] [LinearOrder β]
    (p : Fin k → α) (q : Fin k → β) (hp : Function.Injective p)
    (hq : Function.Injective q) (h : ∀ i j, i < j → (p i < p j ↔ q i < q j)) :
    ∀ i j, p i < p j ↔ q i < q j := by
  intro i j
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · exact h _ _ hlt
  · simp
  · rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq,
      or_iff_left (hp.ne hgt.ne), or_iff_left (hq.ne hgt.ne),h _ _ hgt]

lemma realize (w : Perm n) (up : Bool) (S : Finset (U n)) (hs : S.card = n) :
    ∃ z : Perm n, ∀ p : Perm k,
      Has z p ↔ ∃ g : Fin k → U n, (∀ i, g i ∈ S) ∧ Reads w up p g := by
  classical
  let T := S.image (ordinate w up)
  have ht : T.card = n := (card_image_of_injective S (ord_inj w up)).trans hs
  let h : ↥S → ↥T := fun x => ⟨ordinate w up x.val, mem_image_of_mem _ x.property⟩
  have hin : Function.Injective h := by
    intro a b he
    exact Subtype.ext (ord_inj w up (congrArg Subtype.val he))
  have hsur : Function.Surjective h := by
    intro b
    obtain ⟨a,ha,he⟩ := mem_image.mp b.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  let e := S.orderIsoOfFin hs
  let f := T.orderIsoOfFin ht
  let z := (e.toEquiv.trans (Equiv.ofBijective h ⟨hin,hsur⟩)).trans f.symm.toEquiv
  have cmp (i j : Fin n) : z i < z j ↔
      ordinate w up (e i).val < ordinate w up (e j).val :=
    f.symm.lt_iff_lt (x := h (e i)) (y := h (e j))
  refine ⟨z,?_⟩
  intro p
  constructor
  · rintro ⟨g,hg,hp⟩
    refine ⟨fun i => (e (g i)).val, fun i => (e (g i)).property,
      fun _ _ hij => e.strictMono (hg hij),?_⟩
    intro i j
    exact (hp i j).trans (cmp _ _)
  · rintro ⟨g,hm,hg,hp⟩
    let t : Fin k → Fin n := fun i => e.symm ⟨g i,hm i⟩
    refine ⟨t,fun _ _ hij => e.symm.strictMono (show (⟨_,_⟩ : ↥S) < ⟨_,_⟩ from hg hij),?_⟩
    intro i j
    rw [cmp]
    simpa only [t,e.apply_symm_apply] using hp i j

def Valid (E : Finset (Fin n)) (a : Fin n) (u : U n) : Prop :=
  fst u = a ∨ fst u ∈ E ∧ snd u = a

lemma transport {w : Perm n} {E : Finset (Fin n)} {a : Fin n}
    {s : Fin k → Fin n} {up : Bool} (hr : Reservoir w E a s up)
    {g : Fin k → U n} {p : Perm k} (hv : ∀ i, Valid E a (g i))
    (hg : Reads w up p g) : Has w p := by
  let t (i : Fin k) := if fst (g i) = a then s i else fst (g i)
  have split (i j : Fin k) (hij : i < j) :
      t i < t j ∧ (w (t i) < w (t j) ↔
      (w (fst (g i)) < w (fst (g j)) ∨ fst (g i) = fst (g j) ∧ up = true)) := by
    have hc : fst (g i) < fst (g j) ∨ fst (g i) = fst (g j) ∧ snd (g i) < snd (g j) :=
      Prod.Lex.lt_iff.mp (hg.1 hij)
    by_cases hi : fst (g i) = a
    · by_cases hj : fst (g j) = a
      · simpa [t,hi,hj] using And.intro (hr.mono hij) (hr.direction i j hij)
      have he := ((hv j).resolve_left hj).1
      have hlt : a < fst (g j) := hi ▸ hc.resolve_right (fun h => hj (h.1.symm.trans hi))
      simpa [t,hi,hj,Ne.symm hj] using And.intro (((hr.horiz _ he i).2).mpr hlt)
        (hr.vert _ he i).2
    have he := ((hv i).resolve_left hi).1
    by_cases hj : fst (g j) = a
    · have hlt : fst (g i) < a := hj ▸ hc.resolve_right (fun h => hi (h.1.trans hj))
      simpa [t,hi,hj] using And.intro (((hr.horiz _ he j).1).mpr hlt)
        (hr.vert _ he j).1
    have hlt : fst (g i) < fst (g j) :=
      hc.resolve_right (fun h => h.2.ne (((hv i).resolve_left hi).2.trans
        ((hv j).resolve_left hj).2.symm))
    simp [t,hi,hj,hlt,hlt.ne]
  have sm : StrictMono t := fun _ _ h => (split _ _ h).1
  refine ⟨t,sm,compare_all p (w ∘ t) p.injective (w.injective.comp sm.injective) ?_⟩
  intro i j hij
  exact (hg.2 _ _).trans ((ord_compare w up (hg.1 hij)).trans (split i j hij).2.symm)

def outer (a : Fin n) (g : Fin k → U n) : Finset (U n) :=
  (univ.image g).filter fun x => fst x ≠ a

lemma proj_match {a : Fin n} {g h : Fin k → U n} (hg : StrictMono g) (hh : StrictMono h)
    (he : outer a g = outer a h) (i : Fin k) : ∃ j, fst (g i) = fst (h j) := by
  by_cases hi : fst (g i) = a
  · by_contra hnone
    have hfull : univ.image h ⊆ outer a h := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j),
        fun e => hnone ⟨j,hi.trans e.symm⟩⟩
    have hsmall : outer a g ⊂ univ.image g :=
      ⟨filter_subset _ _,fun hsub =>
        (mem_filter.mp (hsub (mem_image_of_mem _ (mem_univ i)))).2 hi⟩
    have hle := card_le_card hfull
    have hlt := card_lt_card hsmall
    rw [card_image_of_injective _ hh.injective] at hle
    rw [card_image_of_injective _ hg.injective,he] at hlt
    omega
  have hm : g i ∈ outer a g := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),hi⟩
  rw [he] at hm
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp hm).1
  exact ⟨j,congrArg fst hj.symm⟩

lemma end_exclusion {a : Fin n} {w : Perm n} {up : Bool} {p : Perm k}
    {g h : Fin k → U n} (hk : 3 ≤ k)
    (hg : Reads w up p g) (hh : Reads w up (rev p) h) (he : outer a g = outer a h) : False := by
  let i : Fin k := ⟨0,by omega⟩
  let j := i.rev
  have hi (l : Fin k) : i ≤ l := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  have hj (l : Fin k) : l ≤ j := by
    rw [← Fin.rev_le_rev]
    change i.rev.rev ≤ l.rev
    rw [Fin.rev_rev]
    exact hi _
  have hij : i < j := by
    change 0 < k - (0 + 1)
    omega
  obtain ⟨s,hs⟩ := proj_match hg.1 hh.1 he i
  obtain ⟨t,ht⟩ := proj_match hh.1 hg.1 he.symm i
  have lo : fst (g i) = fst (h i) :=
    le_antisymm ((fst_le (hg.1.monotone (hi t))).trans ht.symm.le)
      ((fst_le (hh.1.monotone (hi s))).trans hs.symm.le)
  obtain ⟨u,hu⟩ := proj_match hg.1 hh.1 he j
  obtain ⟨v,hv⟩ := proj_match hh.1 hg.1 he.symm j
  have high : fst (g j) = fst (h j) :=
    le_antisymm (hu.le.trans (fst_le (hh.1.monotone (hj u))))
      (hv.le.trans (fst_le (hg.1.monotone (hj v))))
  have h1 := (hg.2 i j).trans (ord_compare w up (hg.1 hij))
  have h2 := (hh.2 i j).trans (ord_compare w up (hh.1 hij))
  rw [lo,high] at h1
  have htie : p i < p j ↔ p j < p i := by
    have hop : p i < p j ↔ p i.rev < p i.rev.rev := h1.trans h2.symm
    rw [Fin.rev_rev] at hop
    exact hop
  rcases lt_or_gt_of_ne (p.injective.ne hij.ne) with hl|hl
  · exact hl.not_gt (htie.mp hl)
  · exact hl.not_gt (htie.mpr hl)

lemma separate {w : Perm n} {p : Perm k} (hk : 3 ≤ k)
    (hn : threshold k ≤ n) (hp : Has w p) :
    ∃ z : Perm n, (∀ r : Perm k, Has z r → Has w r) ∧
      ((Has z p ∧ ¬Has z (rev p)) ∨ (Has z (rev p) ∧ ¬Has z p)) := by
  classical
  obtain ⟨g₀,hg₀,hp₀⟩ := hp
  let E := univ.image g₀
  obtain ⟨a,s,up,hr⟩ := reservoir w g₀ hn
  let good (g : Fin k → U n) := (∀ i, Valid E a (g i)) ∧
    (Reads w up p g ∨ Reads w up (rev p) g)
  let F := univ.filter good
  have hne : F.Nonempty := by
    let g : Fin k → U n := fun i => toLex (g₀ i,a)
    have sm : StrictMono g := fun _ _ h => Prod.Lex.lt_iff.mpr (Or.inl (hg₀ h))
    refine ⟨g,mem_filter.mpr ⟨mem_univ _,fun i => Or.inr
      ⟨mem_image_of_mem _ (mem_univ i),rfl⟩,Or.inl ⟨sm,?_⟩⟩⟩
    intro i j
    rw [hp₀,Prod.Lex.lt_iff]
    change w (g₀ i) < w (g₀ j) ↔ w (g₀ i) < w (g₀ j) ∨
      w (g₀ i) = w (g₀ j) ∧
        (if up then a else a.rev) < (if up then a else a.rev)
    simp
  obtain ⟨g,hg,hmin⟩ := F.exists_min_image (fun g => (outer a g).card) hne
  obtain ⟨hv,hor⟩ := (mem_filter.mp hg).2
  let C : Finset (U n) := univ.image fun i : Fin n => toLex (a,i)
  have hc : C.card = n := by
    have hinj : Function.Injective (fun i : Fin n => toLex (a,i)) :=
      fun _ _ h => congrArg snd h
    exact (card_image_of_injective univ hinj).trans (card_fin n)
  have hn' : (univ.image g).card ≤ n := by
    have h := card_image_le (s := univ) (f := g)
    rw [card_fin] at h
    unfold threshold at hn
    omega
  obtain ⟨S,hgS,hS,hcard⟩ := exists_subsuperset_card_eq
    (show univ.image g ⊆ univ.image g ∪ C from subset_union_left) hn'
    ((le_of_eq hc.symm).trans (card_le_card subset_union_right))
  have check (h : Fin k → U n) (hm : ∀ i, h i ∈ S) :
      (∀ i, Valid E a (h i)) ∧ outer a h ⊆ outer a g := by
    have cases' (i : Fin k) : h i ∈ univ.image g ∨ fst (h i) = a := by
      rcases mem_union.mp (hS (hm i)) with hgi|hci
      · exact Or.inl hgi
      obtain ⟨j,_,hj⟩ := mem_image.mp hci
      exact Or.inr (congrArg fst hj.symm)
    constructor
    · intro i
      rcases cases' i with hgi|hci
      · obtain ⟨j,_,hj⟩ := mem_image.mp hgi
        rw [← hj]
        exact hv _
      · exact Or.inl hci
    · intro x hx
      obtain ⟨hx,hxa⟩ := mem_filter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨(cases' i).resolve_right hxa,hxa⟩
  obtain ⟨z,hz⟩ := realize (k := k) w up S hcard
  have gs (i : Fin k) := hgS (mem_image_of_mem g (mem_univ i))
  have st (h : Fin k → U n) (hm : ∀ i, h i ∈ S)
      (ho : Reads w up p h ∨ Reads w up (rev p) h) : outer a h = outer a g := by
    obtain ⟨hval,hsub⟩ := check h hm
    exact eq_of_subset_of_card_le hsub
      (hmin h (mem_filter.mpr ⟨mem_univ _,hval,ho⟩))
  refine ⟨z,?_,?_⟩
  · intro r hh
    obtain ⟨h,hm,hrd⟩ := (hz r).mp hh
    exact transport hr (check h hm).1 hrd
  rcases hor with ho|ho
  · refine Or.inl ⟨(hz _).mpr ⟨g,gs,ho⟩,?_⟩
    intro h
    obtain ⟨h,hm,hread⟩ := (hz _).mp h
    exact end_exclusion hk ho hread (st h hm (Or.inr hread)).symm
  · refine Or.inr ⟨(hz _).mpr ⟨g,gs,ho⟩,?_⟩
    intro h
    obtain ⟨h,hm,hread⟩ := (hz _).mp h
    exact end_exclusion hk hread ho (st h hm (Or.inl hread))

def Drop (X : Set (Perm n)) (p : Perm k) : Set (Perm n) := {w ∈ X | ¬ Has w p}
def Legal (X : Set (Perm n)) (p : Perm k) : Prop := ∃ w ∈ X, Has w p

structure Stable (k : ℕ) (X : Set (Perm n)) : Prop where
  symmetric : ∀ w ∈ X, rev w ∈ X
  downward : ∀ w ∈ X, ∀ z : Perm n, (∀ p : Perm k, Has z p → Has w p) → z ∈ X

lemma Stable.next {X : Set (Perm n)} (h : Stable k X) (p : Perm k) :
    Stable k (Drop (Drop X p) (rev p)) := by
  constructor
  · rintro w ⟨⟨hw,h1⟩,h2⟩
    refine ⟨⟨h.symmetric w hw,?_⟩,?_⟩
    · intro hp
      have t := rev_has hp
      rw [rev_rev] at t
      exact h2 t
    · intro hp
      have t := rev_has hp
      rw [rev_rev,rev_rev] at t
      exact h1 t
  · rintro w ⟨⟨hw,h1⟩,h2⟩ z hz
    exact ⟨⟨h.downward w hw z hz,fun t => h1 (hz _ t)⟩,fun t => h2 (hz _ t)⟩

lemma Stable.reply {X : Set (Perm n)} (h : Stable k X)
    (hk : 3 ≤ k) (hn : threshold k ≤ n) {p : Perm k} (hp : Legal X p) :
    Legal (Drop X p) (rev p) := by
  obtain ⟨w,hw,hp⟩ := hp
  obtain ⟨z,hsub,hz⟩ := separate hk hn hp
  have hm := h.downward w hw z hsub
  rcases hz with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨rev z,⟨h.symmetric z hm,?_⟩,rev_has h1⟩
    intro ht
    have ht' := rev_has ht
    rw [rev_rev] at ht'
    exact h2 ht'
  · exact ⟨z,⟨hm,h2⟩,h1⟩

lemma game (hk : 3 ≤ k) (hn : threshold k ≤ n) (L : Set (Set (Perm n)))
    (hL : ∀ X : Set (Perm n), (∀ p : Perm k, Legal X p →
      Legal (Drop X p) (rev p) ∧ Drop (Drop X p) (rev p) ∈ L) → X ∈ L) :
    Set.univ ∈ L := by
  classical
  by_contra hbad
  let D := univ.filter fun X : Set (Perm n) => Stable k X ∧ X ∉ L
  have start : Stable k (Set.univ : Set (Perm n)) :=
    ⟨fun _ _ => Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _⟩
  obtain ⟨X,hX,hmin⟩ := D.exists_min_image (fun X => X.toFinset.card)
    ⟨_, mem_filter.mpr ⟨mem_univ _,start,hbad⟩⟩
  obtain ⟨hstable,hno⟩ := (mem_filter.mp hX).2
  apply hno
  apply hL X
  intro p hp
  refine ⟨hstable.reply hk hn hp,?_⟩
  by_contra hnxt
  let Y := Drop (Drop X p) (rev p)
  have hle := hmin Y (mem_filter.mpr ⟨mem_univ _,hstable.next p,hnxt⟩)
  have hsub : Y.toFinset ⊂ X.toFinset := by
    constructor
    · intro w hw
      exact Set.mem_toFinset.mpr (show w ∈ Y from Set.mem_toFinset.mp hw).1.1
    · intro hs
      obtain ⟨w,hw,hh⟩ := hp
      have hm : w ∈ Y := Set.mem_toFinset.mp (hs (Set.mem_toFinset.mpr hw))
      exact hm.1.2 hh
  exact (card_lt_card hsub).not_ge hle

end PairedPatternsS

open PairedPatternsS in
theorem Conjectures.ArxivProblems.AvoidanceSecond : (by
  classical
  exact
    ∀ k : ℕ, 3 ≤ k → ∀ᶠ n : ℕ in Filter.atTop,
    let W := Equiv.Perm (Fin n)
    let P := Equiv.Perm (Fin k)
    let has := fun w : W => fun p : P => ∃ g : Fin k → Fin n, StrictMono g ∧ ∀ i j, Iff (p i < p j) (w (g i) < w (g j))
    let take := fun X : Set W => fun p : P => {w ∈ X | ¬ has w p}
    let legal := fun X : Set W => fun p : P => ∃ w ∈ X, has w p
    ∀ L : Set (Set W), (∀ X : Set W, (∀ p : P, legal X p → ∃ q : P, legal (take X p) q ∧ take (take X p) q ∈ L) → X ∈ L) → Set.univ ∈ L) := by
  intro k hk
  apply Filter.eventually_atTop.mpr
  refine ⟨threshold k,?_⟩
  intro n hn _ _ _ _ _ L hL
  apply game hk hn L
  intro X h
  apply hL X
  intro p hp
  exact ⟨rev p,h p hp⟩
