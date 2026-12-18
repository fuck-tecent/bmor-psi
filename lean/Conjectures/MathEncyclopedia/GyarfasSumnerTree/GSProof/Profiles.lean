import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Arrows

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

namespace Degree
theorem paint {V : Type} [Finite V] (G : SimpleGraph V) (R : V → V → Prop)
    (orient : ∀ x y, G.Adj x y → R x y ∨ R y x)
    (rank : V → ℕ) (up : ∀ x y, R x y → rank x < rank y)
    (n : ℕ) (S : Set V) (deg : ∀ x ∈ S, {y | y ∈ S ∧ R x y}.ncard ≤ n) :
    χ G S ≤ n+1 := by
  classical
  rw [chi_le]
  suffices ∀ A : Finset V, ↑A ⊆ S → Paint G A (n+1) by
    simpa using this (Set.toFinite S).toFinset (by simp)
  intro A
  induction A using Finset.strongInductionOn
  rename_i A ih
  intro sub
  by_cases he : A.Nonempty
  · obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image A rank he
    obtain ⟨f,hf,pf⟩ := ih (A.erase x) (Finset.erase_ssubset hx)
      (fun _ hy => sub (Finset.mem_of_mem_erase hy))
    let B := ((A.erase x).filter (G.Adj x)).image f
    have small : B.card ≤ n := by
      refine Finset.card_image_le.trans ?_
      rw [← Set.ncard_coe_finset]
      apply le_trans _ (deg x (sub hx))
      refine Set.ncard_le_ncard ?_
      intro y hy
      obtain ⟨hm,e⟩ := Finset.mem_filter.mp hy
      have ha := Finset.mem_of_mem_erase hm
      exact ⟨sub ha,(orient x y e).resolve_right (fun r => (hmin y ha).not_gt (up _ _ r))⟩
    obtain ⟨c,hc,hb⟩ : ∃ c ∈ Finset.range (n+1), c ∉ B := by
      by_contra! hn
      have := Finset.card_le_card (show Finset.range (n+1) ⊆ B from fun u hu => hn u hu)
      rw [Finset.card_range] at this
      omega
    have avoid (y : V) (hy : y ∈ A) (e : G.Adj x y) : c ≠ f y :=
      fun eq => hb (eq.symm ▸ Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e.ne.symm,hy⟩,e⟩))
    refine ⟨fun y => if y = x then c else f y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact Finset.mem_range.mp hc
      · exact hf y (Finset.mem_erase.mpr ⟨‹_›,hy⟩)
    · intro y hy z hz e
      dsimp only
      split <;> split
      · exact (e.ne (by subst_vars; rfl)).elim
      · subst y; exact avoid z hz e
      · subst z; exact (avoid y hy e.symm).symm
      · exact pf y (Finset.mem_erase.mpr ⟨‹_›,hy⟩) z (Finset.mem_erase.mpr ⟨‹_›,hz⟩) e
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ => 0,by simp,by simp⟩
end Degree

namespace Profiles
variable {V : Type} [Finite V]

def Out (R : V → V → Prop) (A : Set V) : Set V := {y | ∃ x ∈ A, R x y}

def Lift (R : V → V → Prop) (l : ℕ) (A B : Set V) :=
  ∀ x ∈ A, l ≤ {y | y ∈ B ∧ R x y ∧ ∀ z ∈ A, R z y → z = x}.ncard

 

theorem improve (R : V → V → Prop) (l : ℕ) (C E : Set V) :
    ∃ A ⊆ C, Lift R l A E ∧
      ∀ x ∈ C, {y | y ∈ E \ Out R A ∧ R x y}.ncard ≤ l := by
  classical
  let score := fun A : Set V => ((E ∩ Out R A).ncard : ℤ) - l*A.ncard
  have ne : {A | A ⊆ C}.Nonempty := ⟨∅,Set.empty_subset _⟩
  obtain ⟨A,ha,hmax⟩ := Set.Finite.exists_maximalFor score {A | A ⊆ C} (Set.toFinite _) ne
  change A ⊆ C at ha
  have best (B : Set V) (sub : B ⊆ C) : score B ≤ score A :=
    le_of_not_gt fun h => h.not_ge (hmax sub h.le)
  refine ⟨A,ha,?_,?_⟩
  · intro x hx
    let D := {y | y ∈ E ∧ R x y ∧ ∀ z ∈ A, R z y → z = x}
    have inc : E ∩ Out R A ⊆ (E ∩ Out R (A \ {x})) ∪ D := by
      rintro y ⟨hy,z,hz,e⟩
      apply or_iff_not_imp_left.mpr
      intro h
      have uniq (w) (hw : w ∈ A) (he : R w y) : w = x :=
        by_contra fun ne => h ⟨hy,w,⟨hw,ne⟩,he⟩
      exact ⟨hy,uniq z hz e ▸ e,uniq⟩
    have n := (Set.ncard_le_ncard inc).trans (Set.ncard_union_le _ _)
    have opt := best (A \ {x}) (Set.sdiff_subset.trans ha)
    have eq : (A \ {x}).ncard + 1 = A.ncard := by
      rw [← Set.ncard_insert_of_notMem (show x ∉ A \ {x} by simp),Set.insert_sdiff_singleton,Set.insert_eq_of_mem hx]
    unfold score at opt
    rw [← eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at opt
    change l ≤ D.ncard
    omega
  · intro x hx
    let D := {y | y ∈ E \ Out R A ∧ R x y}
    have inc : (E ∩ Out R A) ∪ D ⊆ E ∩ Out R (insert x A) := by
      rintro y (⟨hy,z,hz,e⟩|⟨⟨hy,_⟩,e⟩)
      · exact ⟨hy,z,Or.inr hz,e⟩
      · exact ⟨hy,x,Or.inl rfl,e⟩
    have dis : Disjoint (E ∩ Out R A) D := Set.disjoint_left.mpr fun _ a b => b.1.2 a.2
    have n := Set.ncard_le_ncard inc
    rw [Set.ncard_union_eq dis] at n
    have opt := best (insert x A) (Set.insert_subset hx ha)
    have cost := Nat.mul_le_mul_left l (Set.ncard_insert_le x A)
    rw [Nat.mul_succ] at cost
    unfold score at opt
    change D.ncard ≤ l
    omega

def Height (R : V → V → Prop) (l : ℕ) (A : Set V) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ B, Lift R l A B ∧ Height R l B n

theorem height_sub {R : V → V → Prop} {l : ℕ} {A B : Set V} (sub : A ⊆ B) {n : ℕ}
    (h : Height R l B n) : Height R l A n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨D,d,hd⟩ := h
    refine ⟨D,?_,hd⟩
    intro x hx
    refine (d x (sub hx)).trans (Set.ncard_le_ncard ?_)
    rintro y ⟨hy,e,p⟩
    exact ⟨hy,e,fun v hv => p v (sub hv)⟩

variable {W : Type} {T : SimpleGraph W} {a : ℕ}

abbrev Family (T : SimpleGraph W) (a : ℕ) := ∀ f : Frame T a, Set f.g.V → Prop

structure Large (P : Family T a) : Prop where
  many : ∀ n, ∃ f Y, P f Y ∧ n < χ f.H Y
  her : ∀ f Y, P f Y → ∀ Z ⊆ Y, P f Z

def Tall (f : Frame T a) (l : ℕ) (p : Bool → ℕ) (A : Set f.g.V) : Prop :=
  ∀ e, Height (f.dir e) l A (p e)

theorem tall_sub {f : Frame T a} {l : ℕ} {p : Bool → ℕ} {A B : Set f.g.V}
    (h : Tall f l p B) (s : A ⊆ B) : Tall f l p A :=
  fun e => height_sub s (h e)

def Control (P : Family T a) (l : ℕ) (p : Bool → ℕ) (e : Bool) : Prop :=
  ∀ m, ∃ n, ∀ f Y, P f Y → n < χ f.H Y →
    ∃ A ⊆ Y, Tall f l p A ∧ m < χ f.H (Y ∩ Out (f.dir e) A)

def Limited (P : Family T a) (l : ℕ) (p : Bool → ℕ) (e : Bool) (b : ℕ) : Prop :=
  ∀ f Y, P f Y → ∀ A ⊆ Y, Tall f l p A → χ f.H (Y ∩ Out (f.dir e) A) ≤ b

theorem low_sub {P : Family T a} {l : ℕ} {p : Bool → ℕ} {e : Bool} (large : Large P)
    (h : ¬ Control P l p e) :
    ∃ Q : Family T a, Q ≤ P ∧ Large Q ∧ ∃ b, Limited Q l p e b := by
  classical
  unfold Control at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  let Q : Family T a := fun f Y => P f Y ∧ ∀ A ⊆ Y, Tall f l p A →
    χ f.H (Y ∩ Out (f.dir e) A) ≤ b
  refine ⟨Q,fun _ _ h => h.1,⟨?_,?_⟩,b,fun _ _ h => h.2⟩
  · intro n
    obtain ⟨f,Y,hy,big,h⟩ := hb n
    exact ⟨f,Y,⟨hy,h⟩,big⟩
  · intro f Y h Z sub
    exact ⟨large.her f Y h.1 Z sub,fun A ha ht =>
      (chi_mono _ (Set.inter_subset_inter sub (Set.Subset.refl _))).trans
      (h.2 A (ha.trans sub) ht)⟩

def raiseAt (p : Bool → ℕ) (e b : Bool) := if b = e then p b + 1 else p b

theorem starting (P : Family T a) (l : ℕ) : Control P l (fun _ => 0) true := by
  intro m
  refine ⟨m+1,?_⟩
  intro f Y _ h
  let A := Y ∩ Out (f.dir true) Y
  have low : χ f.H (Y \ A) ≤ 1 := by
    refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro u hu v hv e
    rcases (f.adj_iff_dir true u v).mp e with e|e
    · exact (hv.2 ⟨hv.1,u,hu.1,e⟩).elim
    · exact (hu.2 ⟨hu.1,v,hv.1,e⟩).elim
  refine ⟨Y,Set.Subset.refl _,fun _ => trivial,?_⟩
  have sub : Y ⊆ A ∪ (Y \ A) := fun _ hy => or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩
  exact lt_of_not_ge fun le =>
    h.not_ge ((chi_mono _ sub).trans ((chi_union _ _ _).trans (Nat.add_le_add le low)))

def Short (T : SimpleGraph W) (a l h : ℕ) :=
  ∀ (f : Frame T a) e A n, (A : Set f.g.V).Nonempty → Height (f.dir e) l A n → n < h

 

theorem maximal {P : Family T a} {l h : ℕ} (large : Large P) (short : Short T a l h) :
    ∃ (Q : Family T a) (p : Bool → ℕ) (e : Bool) (b : ℕ), Q ≤ P ∧ Large Q ∧ Control Q l p e ∧
      ∀ u v, Limited Q l (raiseAt p u) v b := by
  classical
  let can := fun n : ℕ => ∃ (Q : Family T a) (p : Bool → ℕ) (e : Bool), Q ≤ P ∧ Large Q ∧
    Control Q l p e ∧ p true + p false = n
  have bounded (n) (hn : can n) : n < h+h := by
    obtain ⟨Q,p,e,_,big,ctrl,rfl⟩ := hn
    obtain ⟨t,ht⟩ := ctrl 0
    obtain ⟨f,Y,hy,sz⟩ := big.many t
    obtain ⟨A,_,tall,gt⟩ := ht f Y hy sz
    have ne : A.Nonempty := by
      by_contra! emp
      simp [emp,Out,chi_zero] at gt
    exact Nat.add_lt_add (short f true A _ ne (tall true)) (short f false A _ ne (tall false))
  have ex : ∃ n, can n ∧ ¬ can (n+1) := by
    by_contra! fail
    have all (n : ℕ) : can n := Nat.rec
      (show can 0 from ⟨P,_,_,le_rfl,large,starting P l,rfl⟩) fail n
    exact Nat.lt_irrefl _ (bounded _ (all (h+h)))
  obtain ⟨n,⟨Q,p,e,sub,big,c,rfl⟩,no⟩ := ex
  have lower (R : Family T a) (s : R ≤ Q) (r : Large R) (u v : Bool) :
      ∃ D : Family T a, D ≤ R ∧ Large D ∧ ∃ b, Limited D l (raiseAt p u) v b := by
    apply low_sub r
    intro h
    apply no
    exact ⟨R,_,_,s.trans sub,r,h,by cases u <;> simp [raiseAt] <;> omega⟩
  have both (R : Family T a) (s : R ≤ Q) (r : Large R) (u : Bool) :
      ∃ D : Family T a, D ≤ R ∧ Large D ∧ ∃ b, ∀ v, Limited D l (raiseAt p u) v b := by
    obtain ⟨A,sa,la,b,fb⟩ := lower R s r u true
    obtain ⟨D,sd,ld,t,ft⟩ := lower A (sa.trans s) la u false
    refine ⟨D,sd.trans sa,ld,max b t,?_⟩
    intro v f Y hy B hb tall
    cases v
    · exact le_max_of_le_right (ft _ _ hy _ hb tall)
    · exact le_max_of_le_left (fb _ _ (sd _ _ hy) _ hb tall)
  obtain ⟨A,sa,la,b,fb⟩ := both Q le_rfl big true
  obtain ⟨D,sd,ld,t,ft⟩ := both A sa la false
  refine ⟨D,p,e,max b t,sd.trans (sa.trans sub),ld,?_,?_⟩
  · intro m
    obtain ⟨n,hn⟩ := c m
    exact ⟨n,fun f Y hy => hn f Y (sa _ _ (sd _ _ hy))⟩
  · intro u v f Y hy B hb tall
    cases u
    · exact le_max_of_le_right (ft v _ _ hy _ hb tall)
    · exact le_max_of_le_left (fb v _ _ (sd _ _ hy) _ hb tall)

variable {P : Family T a} {l b : ℕ} {p : Bool → ℕ} {e : Bool} {f : Frame T a}
    {Y : Set f.g.V}

theorem raised {C E R : Set f.g.V} (hc : Tall f l p C) (he : Tall f l p E)
    (hr : R ⊆ C) (lift : Lift (f.dir e) l R E) : Tall f l (raiseAt p e) R := by
  intro u
  by_cases eu : u = e
  · subst u
    rw [raiseAt, ite_eq_left rfl]
    exact ⟨E,lift,he _⟩
  · rw [raiseAt, ite_eq_right eu]
    exact height_sub hr (hc _)

theorem select (lim : ∀ u v, Limited P l (raiseAt p u) v b) (py : P f Y) (e : Bool)
    {C E : Set f.g.V} (sc : C ⊆ Y) (hc : Tall f l p C) (he : Tall f l p E) :
    ∃ R ⊆ C, χ f.H (Y ∩ Out f.H.Adj R) ≤ b+b ∧
      ∀ x ∈ C, {y | y ∈ E \ Out (f.dir e) R ∧ f.dir e x y}.ncard ≤ l := by
  obtain ⟨R,sr,priv,deg⟩ := improve (f.dir e) l C E
  refine ⟨R,sr,?_,deg⟩
  have h (v) := lim e v f Y py R (sr.trans sc) (raised hc he sr priv)
  refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add (h e) (h (!e))))
  rintro y ⟨hy,x,hx,adj⟩
  rcases (f.adj_iff_dir e _ _).mp adj with r|r
  · exact Or.inl ⟨hy,x,hx,r⟩
  · exact Or.inr ⟨hy,x,hx,(f.dir_symm e _ _).mpr r⟩

theorem small (lim : ∀ u v, Limited P l (raiseAt p u) v b) (py : P f Y)
    {C : Set f.g.V} (sc : C ⊆ Y) (hc : Tall f l p C) :
    χ f.H C ≤ b+b+(l+1) := by
  obtain ⟨R,sr,cost,deg⟩ := select lim py true sc hc hc
  let A := C \ Out (f.dir true) R
  have sm : χ f.H A ≤ l+1 := by
    refine Degree.paint f.H (f.dir true) (fun x y => (f.adj_iff_dir true x y).mp) f.γ ?_ l A (fun x hx => deg _ hx.1)
    intro x y r
    exact (f.rule.mp (by simpa [Frame.dir] using r : f.D x y)).2.1
  refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add cost sm))
  intro y hy
  apply or_iff_not_imp_left.mpr
  rintro hn
  refine ⟨hy,?_⟩
  rintro ⟨x,hx,r⟩
  exact hn ⟨sc hy,x,hx,(f.adj_iff_dir true _ _).mpr (Or.inl r)⟩

 
theorem sparse_sub {β} (hy : ∀ u, f.sparse u Y β) {Z : Set f.g.V} (sz : Z ⊆ Y) :
    ∀ u, f.sparse u Z β := by
  intro u C sc t
  refine le_trans (chi_mono _ ?_) (hy u C (sc.trans sz) t)
  exact fun _ h => ⟨sz h.1,h.2⟩

theorem bound_family {β : ℕ → ℕ}
    (fail : ¬ ∃ n, ∀ f : Frame T a, ∀ Y, (∀ e, f.sparse e Y β) → χ f.H Y ≤ n) :
    Large (T := T) (a := a) (fun f Y => ∀ e, f.sparse e Y β) := by
  push Not at fail
  exact ⟨fail, fun _ _ hy _ h => sparse_sub hy h⟩

def Test (f : Frame T a) (e : Bool) (g : ℕ → ℕ → f.g.V → f.g.V)
    (i j k r : ℕ) (x : f.g.V) := f.dir e (g j k (g k r x)) (g i r x)

 

structure Layers (f : Frame T a) (e : Bool) (l m n : ℕ) where
  A : ℕ → Set f.g.V
  g : ℕ → ℕ → f.g.V → f.g.V
  R : ℕ → ℕ → Set f.g.V
  hit : ℕ → ℕ → Bool
  exists_pt : ∀ i, i < n → (A i).Nonempty
  apart : ∀ i j, i < j → j < n → Disjoint (A i) (A j)
  enough : ∀ i j, i < j → j < n → ∀ y ∈ A j, m ≤ {x | x ∈ A i ∧ f.dir e x y}.ncard
  sub : ∀ i j, i < j → j < n → R i j ⊆ A i
  avoid : ∀ i j k, i < j → j < k → k < n → ∀ x ∈ R i j, ∀ y ∈ A k, ¬ f.H.Adj x y
  covered : ∀ i j, i < j → j < n → hit i j = true → ∀ x ∈ A j,
    g i j x ∈ R i j ∧ f.dir e (g i j x) x
  uncovered : ∀ i j, i < j → j < n → hit i j = false →
    ∀ x ∈ A i, {y | y ∈ A j ∧ f.dir e x y}.ncard ≤ l
  stable : ∀ i j k r, i < j → j < k → k < r → r < n → ∀ x ∈ A r, ∀ y ∈ A r,
    Test f e g i j k r x ↔ Test f e g i j k r y

structure Future {m n} (z : Layers f e l m n) (Y Z : Set f.g.V) (p : Bool → ℕ) : Prop where
  sub : Z ⊆ Y
  old : ∀ i, i < n → z.A i ⊆ Y
  tall : ∀ i, i < n → Tall f l p (z.A i)
  apart : ∀ i, i < n → Disjoint (z.A i) Z
  enough : ∀ i, i < n → ∀ y ∈ Z, m ≤ {x | x ∈ z.A i ∧ f.dir e x y}.ncard
  avoid : ∀ i j, i < j → j < n → ∀ x ∈ z.R i j, ∀ y ∈ Z, ¬ f.H.Adj x y

variable {m n : ℕ}
structure Next (z : Layers f e l m n) (Z : Set f.g.V) (p : Bool → ℕ) (t : ℕ) where
  C : Set f.g.V
  U : Set f.g.V
  R : ℕ → Set f.g.V
  g : ℕ → f.g.V → f.g.V
  hit : ℕ → Bool
  inZ : C ⊆ Z
  ne : C.Nonempty
  tall : Tall f l p C
  subZ : U ⊆ Z
  big : t < χ f.H U
  apart : Disjoint C U
  enough : ∀ y ∈ U, m ≤ {x | x ∈ C ∧ f.dir e x y}.ncard
  sub : ∀ i, i < n → R i ⊆ z.A i
  avoid : ∀ i, i < n → ∀ x ∈ R i, ∀ y ∈ U, ¬ f.H.Adj x y
  covered : ∀ i, i < n → hit i = true → ∀ x ∈ C, g i x ∈ R i ∧ f.dir e (g i x) x
  uncovered : ∀ i, i < n → hit i = false → ∀ x ∈ z.A i, {y | y ∈ C ∧ f.dir e x y}.ncard ≤ l
  stable : ∀ i j k, i < j → j < k → k < n → ∀ x ∈ C, ∀ y ∈ C,
    f.dir e (z.g j k (g k x)) (g i x) ↔ f.dir e (z.g j k (g k y)) (g i y)

abbrev Palette (n : ℕ) := (Fin n → Bool) × (Fin n → Fin n → Fin n → Bool)

theorem cell {K : Type} [Fintype K] (D : f.g.V → f.g.V → Prop)
    (c : f.g.V → K) (Z A : Set f.g.V) (u : ℕ)
    (big : Fintype.card K * u < χ f.H (Z ∩ Out D A)) :
    ∃ k, u < χ f.H (Z ∩ Out D {x | x ∈ A ∧ c x = k}) := by
  classical
  by_contra! h
  apply big.not_ge
  have le := chi_cover f.H Finset.univ (fun k => Z ∩ Out D {x | x ∈ A ∧ c x = k})
    u (fun k _ => h k)
  rw [Finset.card_univ] at le
  refine (chi_mono _ ?_).trans le
  rintro y ⟨hy,x,hx,r⟩
  exact ⟨c x,Finset.mem_univ _,hy,x,⟨hx,rfl⟩,r⟩

theorem grow {β : ℕ → ℕ}
    (inc : P ≤ fun f Y => ∀ u, f.sparse u Y β)
    (large : Large P) (lim : ∀ u v, Limited P l (raiseAt p u) v b)
    (ctrl : Control P l p e) (m n t : ℕ) :
    ∃ q, ∀ (f : Frame T a) (Y Z : Set f.g.V), P f Y → q < χ f.H Z →
      ∀ z : Layers f e l m n, Future z Y Z p → Nonempty (Next z Z p t) := by
  classical
  let u := b+b+(l+1)+n*(b+b)+β m+t
  obtain ⟨q,hq⟩ := ctrl (Fintype.card (Palette n)*u)
  refine ⟨q,?_⟩
  intro f Y Z py big z hz
  obtain ⟨A,az,ta,ma⟩ := hq f Z (large.her f Y py Z hz.sub) big
  have ex (i : ℕ) : ∃ R ⊆ z.A i, χ f.H (Y ∩ Out f.H.Adj R) ≤ b+b ∧
      (i < n → ∀ x ∈ z.A i, {y | y ∈ A \ Out (f.dir e) R ∧ f.dir e x y}.ncard ≤ l) := by
    by_cases h : i < n
    · obtain ⟨R,sub,cost,deg⟩ := select lim py e (hz.old i h) (hz.tall i h) ta
      exact ⟨R,sub,cost,fun _ => deg⟩
    · exact ⟨∅,Set.empty_subset _,by simp [Out,chi_zero],fun hh => (h hh).elim⟩
  choose R sub cost deg using ex
  let G := fun i x => if h : x ∈ Out (f.dir e) (R i) then Classical.choose h else x
  let c : f.g.V → Palette n := fun x =>
    (fun i => decide (x ∈ Out (f.dir e) (R i.val)),
      fun i j k => decide (f.dir e (z.g j.val k.val (G k.val x)) (G i.val x)))
  obtain ⟨v,hv⟩ := cell (f.dir e) c Z A u ma
  let C := {x | x ∈ A ∧ c x = v}
  let B := {y | ∃ i ∈ Finset.range n, y ∈ Y ∩ Out f.H.Adj (R i)}
  let D := Z ∩ Out (f.dir e) C
  let E := {y | y ∈ Y ∧ y ∉ C ∧ 1 ≤ {x | x ∈ C ∧ f.dir (!e) y x}.ncard ∧
    {x | x ∈ C ∧ f.dir (!e) y x}.ncard ≤ m}
  let U := D \ ((A ∪ B) ∪ E)
  have sc : C ⊆ A := fun _ h => h.1
  have cc := small lim py (az.trans hz.sub) ta
  have cb : χ f.H B ≤ n*(b+b) := by
    simpa only [Finset.card_range] using chi_cover f.H (Finset.range n)
      (fun i => Y ∩ Out f.H.Adj (R i)) (b+b) (fun i _ => cost i)
  have ce : χ f.H E ≤ β m := inc f Y py (!e) C (sc.trans (az.trans hz.sub)) m
  have mode (i : Fin n) (x) (hx : x ∈ C) : decide (x ∈ Out (f.dir e) (R i.val)) = v.1 i :=
    congrArg (fun w : Palette n => w.1 i) hx.2
  let hit := fun i => if h : i < n then v.1 ⟨i,h⟩ else false
  refine ⟨⟨C,U,R,G,hit,sc.trans az,?_,tall_sub ta sc,fun _ hy => hy.1.1,?_,?_,?_,
    fun i _ => sub i,?_,?_,?_,?_⟩⟩
  · by_contra! h
    change u < χ f.H (Z ∩ Out (f.dir e) C) at hv
    simp [h,Out,chi_zero] at hv
  · by_contra! h
    have cov : D ⊆ ((A ∪ B) ∪ E) ∪ U := fun _ hd => or_iff_not_imp_left.mpr fun hn => ⟨hd,hn⟩
    have cut := fun S T s t (i : χ f.H S ≤ s) (j : χ f.H T ≤ t) =>
      (chi_union _ _ _).trans (Nat.add_le_add i j)
    exact hv.not_ge ((chi_mono _ cov).trans
      (cut _ _ _ _ (cut _ _ _ _ (cut _ _ _ _ cc cb) ce) h))
  · exact Set.disjoint_left.mpr fun x hx hu => hu.2 (Or.inl (Or.inl (sc hx)))
  · rintro y ⟨⟨hy,x,hx,r⟩,hn⟩
    rw [show {x | x ∈ C ∧ f.dir e x y} = {x | x ∈ C ∧ f.dir (!e) y x}
      by ext; simp [Frame.dir_symm]]
    by_contra! low
    refine hn (Or.inr ⟨hz.sub hy,fun h => hn (Or.inl (Or.inl (sc h))),?_,low.le⟩)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,hx,(f.dir_symm e _ _).mpr r⟩
  · intro i hi x hx y hy h
    exact hy.2 (Or.inl (Or.inr ⟨i,Finset.mem_range.mpr hi,hz.sub hy.1.1,x,hx,h⟩))
  · intro i hi h x hx
    have mem := of_decide_eq_true ((mode ⟨i,hi⟩ x hx).trans (by simpa [hit,hi] using h))
    dsimp [G]
    rw [dite_eq_left mem]
    exact Classical.choose_spec mem
  · intro i hi h x hx
    refine le_trans (Set.ncard_le_ncard ?_) (deg i hi x hx)
    rintro y ⟨hy,r⟩
    refine ⟨⟨sc hy,?_⟩,r⟩
    exact of_decide_eq_false ((mode ⟨i,hi⟩ y hy).trans (by simpa [hit,hi] using h))
  · intro i j k ij jk kn x hx y hy
    have eq := congrArg (fun w : Palette n =>
      w.2 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,kn⟩) (hx.2.trans hy.2.symm)
    exact decide_eq_decide.mp eq

theorem advance {t : ℕ} {Z : Set f.g.V} {z : Layers f e l m n} (hz : Future z Y Z p)
    (d : Next z Z p t) : ∃ w : Layers f e l m (n+1), Future w Y d.U p := by
  classical
  let A := fun i => if i = n then d.C else z.A i
  let R := fun i j => if j = n then d.R i else z.R i j
  let g := fun i j => if j = n then d.g i else z.g i j
  let hit := fun i j => if j = n then d.hit i else z.hit i j
  suffices ∃ w : Layers f e l m (n+1), w.A = A ∧ w.R = R by
    obtain ⟨w,ha,hr⟩ := this
    refine ⟨w,d.subZ.trans hz.sub,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.inZ.trans hz.sub
      · simpa [A,h] using hz.old i (by omega)
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.tall
      · simpa [A,h] using hz.tall i (by omega)
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.apart
      · simpa [A,h] using (hz.apart i (by omega)).mono_right d.subZ
    · intro i hi y hy
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.enough y hy
      · simpa [A,h] using hz.enough i (by omega) y (d.subZ hy)
    · intro i j ij jn x hx y hy
      rw [hr] at hx
      by_cases h : j = n
      · exact d.avoid i (by omega) x (by simpa [R,h] using hx) y hy
      · exact hz.avoid i j ij (by omega) x (by simpa [R,h] using hx) y (d.subZ hy)
  refine ⟨⟨A,g,R,hit,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i hi
    by_cases h : i = n
    · simpa [A,h] using d.ne
    · simpa [A,h] using z.exists_pt i (by omega)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,h,hi] using (hz.apart i (by omega)).mono_right d.inZ
    · simpa [A,h,hi] using z.apart i j ij (by omega)
  · intro i j ij jn y hy
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,hi] using hz.enough i (by omega) y (d.inZ (by simpa [A,h] using hy))
    · simpa [A,hi] using z.enough i j ij (by omega) y (by simpa [A,h] using hy)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,R,h,hi] using d.sub i (by omega)
    · simpa [A,R,h,hi] using z.sub i j ij (by omega)
  · intro i j k ij jk kn x hx y hy
    have hj : j ≠ n := by omega
    have hr : x ∈ z.R i j := by simpa [R,hj] using hx
    by_cases h : k = n
    · exact hz.avoid i j ij (by omega) x hr y (d.inZ (by simpa [A,h] using hy))
    · exact z.avoid i j k ij jk (by omega) x hr y (by simpa [A,h] using hy)
  · intro i j ij jn
    by_cases h : j = n
    · simpa [A,g,R,hit,h] using d.covered i (by omega)
    · simpa [A,g,R,hit,h] using z.covered i j ij (by omega)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,hit,h,hi] using d.uncovered i (by omega)
    · simpa [A,hit,h,hi] using z.uncovered i j ij (by omega)
  · intro i j k r ij jk kr rn
    have hk : k ≠ n := by omega
    by_cases h : r = n
    · simpa [Test,A,g,h,hk] using d.stable i j k ij jk (by omega)
    · simpa [Test,A,g,h,hk] using z.stable i j k r ij jk kr (by omega)

theorem build {β : ℕ → ℕ}
    (inc : P ≤ fun f Y => ∀ u, f.sparse u Y β)
    (large : Large P) (lim : ∀ u v, Limited P l (raiseAt p u) v b)
    (ctrl : Control P l p e) (m n t : ℕ) :
    ∃ (f : Frame T a) (Y Z : Set f.g.V) (z : Layers f e l m n),
      P f Y ∧ t < χ f.H Z ∧ Future z Y Z p := by
  induction n generalizing t with
  | zero =>
    obtain ⟨f,Y,py,big⟩ := large.many t
    let z : Layers f e l m 0 := ⟨fun _ => ∅,fun _ _ => id,fun _ _ => ∅,fun _ _ => false,
      by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
    exact ⟨f,Y,Y,z,py,big,Set.Subset.refl _,by simp,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := grow inc large lim ctrl m n t
    obtain ⟨f,Y,Z,z,py,big,hz⟩ := ih q
    obtain ⟨d⟩ := hq f Y Z py big z hz
    obtain ⟨w,hw⟩ := advance hz d
    exact ⟨f,Y,d.U,w,py,d.big,hw⟩

end Profiles
end GS
