import Mathlib

namespace SierksmaCertificate

def table : List Int :=
  [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 7, 13,
   0, 0, 0, 7, 0, 7, 7, 13, 0, 7, 7, 13, 13, 13, 23, 0,
   0, 0, 0, 0, 0, 0, 2, 13, 0, 0, 0, 13, 0, 13, 23, 0,
   0, 8, 0, 13, 0, 15, 15, 0, -11, 24, 6, 7, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 20, 0, 2, 0, 20, 0, 18, 18, 0,
   0, 0, 0, 15, 0, 6, 6, 0, -5, 0, 0, 7, -6, 0, 0, 0,
   0, 0, -5, 24, -7, 0, 0, 0, 0, -12, -6, 5, -15, 0, 0, 0,
   0, -36, -18, 0, -10, 5, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0]

def flip (w : List Bool) := w.map Bool.not

def bits (w : List Bool) : Nat := w.foldl (fun s b => 2*s + b.toNat) 0

def flux (w : List Bool) : Int :=
  if w.headD false then -(table[bits (flip w)]?.getD 0) else table[bits w]?.getD 0

def splits {α : Type} (w : List α) : List (List α × α × List α) :=
  w.zipIdx.map fun p => (w.take p.2, p.1, w.drop (p.2+1))

def startSum (w : List Bool) : Int :=
  ((splits w).map fun (u,b,v) =>
    if b then flux (v ++ flip u) else flux (flip v ++ u)).sum

def jump (u v : List Bool) : Int :=
  flux (u ++ false :: true :: v) - flux (u ++ true :: false :: v)

def pairScore (u v : List Bool) := jump u v + jump v (flip u)

def ways : Nat → List Bool → Nat
  | 0, w => if w.isEmpty then 1 else 0
  | _+1, [] => 0
  | k+1, a :: w =>
    ((splits w).map fun (u,b,v) =>
      if a == b then 0 else
        ((splits v).map fun (p,c,q) =>
          if a == c then ways k (u ++ p ++ q) else 0).sum).sum

def acceptable (n : Nat) (s : Int) : Bool :=
  let d := 6 * (n : Int) - s
  n % 2 == 0 && (d == 0 || d == 3 || decide (5 ≤ d))

def checkSingle (w : List Bool) := acceptable (ways 3 w) (20 + startSum w)
def checkPair (w : List Bool) :=
  (List.range 7).all fun i => acceptable (ways 2 w) (pairScore (w.take i) (w.drop i))

def checkWords (p : List Bool → Bool) : Nat → List Bool → Bool
  | 0, w => p w
  | n+1, w => checkWords p n (false :: w) && checkWords p n (true :: w)

theorem checked {p : List Bool → Bool} {n : Nat} {w : List Bool}
    (h : checkWords p n w = true) (v : List Bool) (hv : v.length = n) :
    p (v ++ w) = true := by
  induction n generalizing v w with
  | zero => simp_all [checkWords]
  | succ n ih =>
    have ne : v ≠ [] := by intro e; simp [e] at hv
    obtain ⟨u,b,rfl⟩ : ∃ u b, v = u ++ [b] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
    rw [checkWords, Bool.and_eq_true] at h
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_right_cancel_iff] at hv
    rw [List.append_assoc]
    cases b
    · exact ih h.1 u hv
    · exact ih h.2 u hv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkPairAll : checkWords checkPair 6 [] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem checkSingleAll : checkWords checkSingle 9 [] = true := by decide +kernel

theorem single_ok (w : List Bool) (hw : w.length = 9) :
    acceptable (ways 3 w) (20 + startSum w) = true := by
  simpa only [List.append_nil, checkSingle] using checked checkSingleAll w hw

theorem pair_ok (u v : List Bool) (hw : u.length + v.length = 6) :
    acceptable (ways 2 (u ++ v)) (pairScore u v) = true := by
  have h : checkPair (u ++ v) = true := by
    simpa only [List.append_nil] using checked checkPairAll (u ++ v) (by simp [hw])
  rw [checkPair, List.all_eq_true] at h
  simpa only [List.take_left, List.drop_left] using h u.length (List.mem_range.mpr (by omega))

theorem flux_flip (w : List Bool) : flux (flip w) = -flux w := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b <;> simp [flux, flip, Function.comp_def]

theorem add_ok {n m : Nat} {a b : Int}
    (h : acceptable n a = true) (g : acceptable m b = true) :
    acceptable (n+m) (a+b) = true := by
  simp only [acceptable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, Nat.cast_add] at *
  omega

theorem sum_ok {α : Type} (l : List α) (n : α → Nat) (s : α → Int)
    (h : ∀ a ∈ l, acceptable (n a) (s a) = true) :
    acceptable (l.map n).sum (l.map s).sum = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_ok (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

def crossN (p : List Bool × List Bool) := ways 2 (p.1 ++ p.2)
def crossS (p : List Bool × List Bool) := pairScore p.1 p.2

theorem certificate (singles : List (List Bool)) (crossings : List (List Bool × List Bool))
    (ten : singles.length = 10)
    (hs : ∀ w ∈ singles, w.length = 9)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 6)
    (balance : (singles.map startSum).sum + (crossings.map crossS).sum = 0) :
    36 ≤ (singles.map (ways 3)).sum + (crossings.map crossN).sum := by
  have a := sum_ok singles (ways 3) (fun w => 20 + startSum w)
    fun w hw => single_ok w (hs w hw)
  have b := sum_ok crossings crossN crossS fun p hp => pair_ok p.1 p.2 (hc p hp)
  have h := add_ok a b
  have hconst : (singles.map (fun _ => (20 : Int))).sum = 200 := by
    simp [List.map_const', ten]
  rw [List.sum_map_add, hconst] at h
  simp only [acceptable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  omega

end SierksmaCertificate

namespace SierksmaCertificate
open Set Filter Topology

variable {ι : Type} {E : Type}

def SortedAt (xs : List ι) (f : ι → ℝ → ℝ) (x : ℝ) (l : List ι) :=
  l.Perm xs ∧ l.Pairwise (fun i j => f i x < f j x)

theorem sorted_unique {xs : List ι} {f : ι → ℝ → ℝ} {x : ℝ}
    {l m : List ι} (hl : SortedAt xs f x l) (hm : SortedAt xs f x m) : l = m :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hij hji => (lt_asymm hij hji).elim)
    hl.2 hm.2 (hl.1.trans hm.1.symm)

noncomputable def valueAt (xs : List ι) (f : ι → ℝ → ℝ) (b : ι → Bool) (x : ℝ) : Int :=
  open Classical in
  if h : ∃ l, SortedAt xs f x l then flux (h.choose.map b) else 0

theorem at_sorted {xs : List ι} {f : ι → ℝ → ℝ} {x : ℝ} {l : List ι}
    (b : ι → Bool) (h : SortedAt xs f x l) :
    valueAt xs f b x = flux (l.map b) := by
  have he : ∃ l, SortedAt xs f x l := ⟨_, h⟩
  rw [valueAt, dite_eq_left he, sorted_unique he.choose_spec h]

theorem ev_pairwise {α : Type} {L : Filter α} {l : List ι} {R : α → ι → ι → Prop}
    (h : l.Pairwise fun i j => ∀ᶠ t in L, R t i j) :
    ∀ᶠ t in L, l.Pairwise (R t) := by
  induction l with
  | nil => exact Eventually.of_forall fun t => List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    have h1 := (eventually_all_finite l.finite_toSet).mpr h.1
    filter_upwards [h1, ih h.2] with t ht ht'
    exact List.pairwise_cons.mpr ⟨ht, ht'⟩

theorem sorted_near {xs : List ι} {f : ι → ℝ → ℝ} {x : ℝ} {l : List ι}
    (cont : ∀ i, Continuous (f i)) (h : SortedAt xs f x l) :
    ∀ᶠ y in 𝓝 x, SortedAt xs f y l := by
  have h1 : l.Pairwise (fun i j => ∀ᶠ y in 𝓝 x, f i y < f j y) :=
    h.2.imp fun {i j} hij =>
      (isOpen_lt (cont i) (cont j)).mem_nhds hij
  filter_upwards [ev_pairwise (R := fun y i j => f i y < f j y) h1] with _ hy
  exact ⟨h.1, hy⟩

theorem sorted_exists {xs : List ι} {f : ι → ℝ → ℝ} {x : ℝ} (nd : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i x = f j x → i = j) :
    ∃ l, SortedAt xs f x l := by
  let le := fun i j => decide (f i x ≤ f j x)
  have p := List.mergeSort_perm xs le
  have s : (xs.mergeSort le).Pairwise (fun i j => f i x ≤ f j x) := by
    have m := List.pairwise_mergeSort (le := le) (by
      intro a b c h k
      simp [le] at *
      exact le_trans h k) (by intro i j; simp [le, le_total]) xs
    simpa [le] using m
  refine ⟨_, p, ?_⟩
  have n : (xs.mergeSort le).Pairwise (· ≠ ·) := p.nodup_iff.mpr nd
  exact (s.and n).imp_of_mem fun hi hj h =>
    lt_of_le_of_ne h.1 fun e => h.2 (inj _ (p.mem_iff.mp hi) _ (p.mem_iff.mp hj) e)

theorem sum_near {s : Finset E} {t : E → ℝ} (d : E → Int) {x : ℝ}
    (h : ∀ e ∈ s, t e ≠ x) :
    ∀ᶠ y in 𝓝 x, (∑ e ∈ s, if t e < y then d e else 0) =
      (∑ e ∈ s, if t e < x then d e else 0) := by
  have hn : ∀ᶠ y in 𝓝 x, ∀ e ∈ s, (t e < y ↔ t e < x) := by
    rw [Finset.eventually_all]
    intro e he
    rcases (h e he).lt_or_gt with hl | hl
    · filter_upwards [lt_mem_nhds hl] with y hy
      exact iff_of_true hy hl
    · filter_upwards [gt_mem_nhds hl] with y hy
      exact iff_of_false (not_lt_of_ge (le_of_lt hy)) (not_lt_of_ge hl.le)
  filter_upwards [hn] with y hy
  exact Finset.sum_congr rfl fun i hi => by simp only [hy i hi]

theorem telescope {s : Finset E} {t : E → ℝ} (d : E → Int) (v : ℝ → Int)
    (inside : ∀ e ∈ s, t e ∈ Ioo (0 : ℝ) 1)
    (distinct : Set.InjOn t (s : Set E))
    (reg : ∀ x ∈ Icc (0 : ℝ) 1, (∀ e ∈ s, t e ≠ x) → ∀ᶠ y in 𝓝 x, v y = v x)
    (step : ∀ e ∈ s, ∃ a : Int, ∀ᶠ y in 𝓝 (t e),
      y ≠ t e → v y = a + (if t e < y then d e else 0)) :
    v 1 - v 0 = ∑ e ∈ s, d e := by
  classical
  let w := fun x => v x - ∑ e ∈ s, if t e < x then d e else 0
  have localConst : ∀ x ∈ Icc (0 : ℝ) 1, ∃ a : Int, ∀ᶠ y in 𝓝[≠] x, w y = a := by
    intro x hx
    by_cases h : ∀ e ∈ s, t e ≠ x
    · refine ⟨w x, ?_⟩
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [reg x hx h, sum_near d h] with y hy hz
      simp only [w, hy, hz]
    push Not at h
    obtain ⟨e,he,rfl⟩ := h
    obtain ⟨a,ha⟩ := step e he
    have n : ∀ j ∈ s.erase e, t j ≠ t e := by
      intro j hj eq
      exact (Finset.mem_erase.mp hj).1 (distinct (Finset.mem_erase.mp hj).2 he eq)
    refine ⟨a - ∑ j ∈ s.erase e, if t j < t e then d j else 0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds,
      (sum_near d n).filter_mono nhdsWithin_le_nhds] with y hy hy' hs
    unfold w
    rw [← s.sum_erase_add _ he, hy' hy, hs]
    abel
  choose a ha using localConst
  let u := fun x => if hx : x ∈ Icc (0 : ℝ) 1 then a x hx else w x
  have uniq : ∀ x (hx : x ∈ Icc (0 : ℝ) 1) b, (∀ᶠ y in 𝓝[≠] x, w y = b) → u x = b := by
    intro x hx b h
    obtain ⟨_,h1,h2⟩ := ((ha x hx).and h).exists
    simp only [u, dite_eq_left hx, ← h1, h2]
  have cont : ContinuousOn u (Icc (0 : ℝ) 1) := by
    intro x hx
    have hn : ∀ᶠ y in 𝓝 x, y ≠ x → w y = a x hx :=
      eventually_nhdsWithin_iff.mp (ha x hx)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr_of_eventuallyEq (f := fun _ => a x hx) continuousAt_const
    filter_upwards [eventually_eventually_nhds.mpr hn] with y hy
    by_cases eq : y = x
    · subst y; simp only [u, dite_eq_left hx]
    have wh : ∀ᶠ z in 𝓝 y, w z = a x hx := by
      filter_upwards [hy, isOpen_ne.mem_nhds eq] with z hz hne
      exact hz hne
    by_cases h : y ∈ Icc (0 : ℝ) 1
    · exact uniq y h _ (wh.filter_mono nhdsWithin_le_nhds)
    · simpa only [u, dite_eq_right h] using wh.self_of_nhds
  have regular : ∀ x ∈ Icc (0 : ℝ) 1, (∀ e ∈ s, t e ≠ x) → u x = w x := by
    intro x hx h
    apply uniq x hx
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [reg x hx h, sum_near d h] with y hy hz
    simp only [w, hy, hz]
  have h0 : (0:ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1:ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have he := isPreconnected_Icc.constant cont h1 h0
  rw [regular _ h1 (fun i hi => (inside i hi).2.ne),
      regular _ h0 (fun i hi => (inside i hi).1.ne')] at he
  have l : (∑ e ∈ s, if t e < 1 then d e else 0) = ∑ e ∈ s, d e :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (inside i hi).2
  have z : (∑ e ∈ s, if t e < 0 then d e else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt_of_ge (inside i hi).1.le)
  unfold w at he
  rw [l,z] at he
  omega

def SwapAt (xs : List ι) (f : ι → ℝ → ℝ) (b : ι → Bool) (x : ℝ) (d : Int) : Prop :=
  ∃ (u v : List ι) (i j : ι), (u ++ i :: j :: v).Perm xs ∧
    (u ++ i :: v).Pairwise (fun a c => f a x < f c x) ∧
    f i x = f j x ∧
    (∀ y, y < x → f i y < f j y) ∧ (∀ y, x < y → f j y < f i y) ∧
    d = flux (u.map b ++ b j :: b i :: v.map b) - flux (u.map b ++ b i :: b j :: v.map b)

theorem insert_second {R : ι → ι → Prop} {u v : List ι} {i j : ι}
    (h1 : (u ++ i :: v).Pairwise R) (h2 : (u ++ j :: v).Pairwise R) (h : R i j) :
    (u ++ i :: j :: v).Pairwise R := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at *
  exact ⟨h1.1, ⟨⟨h,h1.2.1.1⟩,h2.2.1⟩,
    fun a ha => ⟨(h1.2.2 a ha).1,h2.2.2 a ha⟩⟩

theorem swap_step {xs : List ι} {f : ι → ℝ → ℝ} {b : ι → Bool} {x : ℝ} {d : Int}
    (cont : ∀ i, Continuous (f i)) (h : SwapAt xs f b x d) :
    ∃ a : Int, ∀ᶠ y in 𝓝 x, y ≠ x → valueAt xs f b y = a + (if x < y then d else 0) := by
  obtain ⟨u,v,i,j,p,hi,eq,h1,h2,rfl⟩ := h
  have hj : (u ++ j :: v).Pairwise (fun a c => f a x < f c x) := by
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      eq] at hi ⊢
    exact hi
  refine ⟨flux (u.map b ++ b i :: b j :: v.map b), ?_⟩
  filter_upwards [sorted_near (f := f) (l := u ++ i :: v) cont ⟨List.Perm.refl _,hi⟩,
    sorted_near (f := f) (l := u ++ j :: v) cont ⟨List.Perm.refl _,hj⟩] with y hy hz hne
  rcases hne.lt_or_gt with lt | gt
  · rw [at_sorted b ⟨p,insert_second hy.2 hz.2 (h1 y lt)⟩, ite_eq_right (not_lt.mpr lt.le)]
    simp
  · have q : (u ++ j :: i :: v).Perm xs :=
      ((List.Perm.swap i j v).append_left u).trans p
    rw [at_sorted b ⟨q,insert_second hz.2 hy.2 (h2 y gt)⟩, ite_eq_left gt]
    simp

theorem sweep {xs l r : List ι} {f : ι → ℝ → ℝ} {b : ι → Bool}
    {s : Finset E} {t : E → ℝ} {d : E → Int}
    (cont : ∀ i, Continuous (f i)) (nd : xs.Nodup)
    (left : SortedAt xs f 0 l) (right : SortedAt xs f 1 r)
    (inside : ∀ e ∈ s, t e ∈ Ioo (0 : ℝ) 1)
    (distinct : Set.InjOn t (s : Set E))
    (complete : ∀ x ∈ Icc (0 : ℝ) 1, ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → f i x = f j x →
      ∃ e ∈ s, t e = x)
    (swaps : ∀ e ∈ s, SwapAt xs f b (t e) (d e)) :
    flux (r.map b) - flux (l.map b) = ∑ e ∈ s, d e := by
  rw [← at_sorted b right, ← at_sorted b left]
  apply telescope d _ inside distinct _ (fun e he => swap_step cont (swaps e he))
  intro x hx hn
  have h : ∀ i ∈ xs, ∀ j ∈ xs, f i x = f j x → i = j := by
    intro i hi j hj eq
    by_contra ne
    obtain ⟨e,he,ht⟩ := complete x hx i hi j hj ne eq
    exact hn e he ht
  obtain ⟨l',hl'⟩ := sorted_exists nd h
  filter_upwards [sorted_near cont hl'] with y hy
  rw [at_sorted b hy, at_sorted b hl']

end SierksmaCertificate

namespace SierksmaCertificate

abbrev Label := Fin 10
abbrev Block := Finset Label
abbrev Family := Finset Block
abbrev Plane := ℝ × ℝ

def Rich (n : Nat) (R : Family → Prop) : Prop :=
  ∃ l : List Family, l.length = n ∧ l.Nodup ∧ ∀ F ∈ l, R F

theorem Rich.zero (R : Family → Prop) : Rich 0 R :=
  ⟨[], rfl, List.nodup_nil, by simp⟩

theorem Rich.weaken {n : Nat} {R T : Family → Prop} (h : Rich n R)
    (ht : ∀ F, R F → T F) : Rich n T := by
  obtain ⟨l,a,b,c⟩ := h
  exact ⟨l,a,b,fun F hf => ht F (c F hf)⟩

theorem Rich.sum {α : Type} (l : List α) (n : α → Nat)
    (R : Family → Prop) (T : α → Family → Prop)
    (h : ∀ x ∈ l, Rich (n x) (fun F => R F ∧ T x F))
    (hd : l.Pairwise (fun x y => ∀ F, R F → T x F → T y F → False)) :
    Rich (l.map n).sum R := by
  suffices hc : Rich (l.map n).sum (fun F => R F ∧ ∃ y ∈ l, T y F) from
    hc.weaken fun _ hf => hf.1
  induction l with
  | nil => exact .zero _
  | cons y l ih =>
    obtain ⟨v,hv,vn,vs⟩ := h y (by simp)
    rw [List.pairwise_cons] at hd
    obtain ⟨w,hw,wn,ws⟩ := ih (fun z hz => h z (by simp [hz])) hd.2
    refine ⟨v ++ w,by simp [hv,hw],List.nodup_append.mpr ⟨vn,wn,?_⟩,?_⟩
    · intro F hf G hg e; subst G
      obtain ⟨_,z,hz,t⟩ := ws F hg
      exact hd.1 z hz F (vs F hf).1 (vs F hf).2 t
    · intro F hf
      rcases List.mem_append.mp hf with hv' | hw'
      · exact ⟨(vs F hv').1,y,by simp,(vs F hv').2⟩
      · obtain ⟨r,z,hz,t⟩ := ws F hw'
        exact ⟨r,z,List.mem_cons_of_mem _ hz,t⟩

abbrev Cut (α : Type) := List α × α × List α

theorem cut_mem {α : Type} {l u v : List α} {a : α}
    (h : (u,a,v) ∈ splits l) : l = u ++ a :: v := by
  obtain ⟨⟨b,i⟩,hi,e⟩ := List.mem_map.mp h
  have hh := List.mem_zipIdx hi
  simp at hh
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  rw [hh.2, ← List.drop_eq_getElem_cons hh.1, List.take_append_drop]

theorem split_pairwise {α : Type} {l : List α} (h : l.Nodup) :
    (splits l).Pairwise (fun x y => x.2.1 ≠ y.2.1) := by
  rw [← List.pairwise_map (f := fun x : Cut α => x.2.1) (R := (· ≠ ·))]
  simpa [splits,Function.comp_def,List.Nodup] using h

theorem splits_map {α β : Type} (f : α → β) (l : List α) :
    splits (l.map f) = (splits l).map (fun (u,a,v) => (u.map f, f a, v.map f)) := by
  simp only [splits,List.zipIdx_map,List.map_map,Function.comp_def,
    List.map_take,List.map_drop]
  rfl


structure Pack (R : Block → Prop) (l : List Label) (k : Nat) (F : Family) : Prop where
  size : F.card = k
  good : ∀ B ∈ F, R B
  support : ∀ B ∈ F, ∀ i ∈ B, i ∈ l
  unique : ∀ i ∈ l, ∃! B, B ∈ F ∧ i ∈ B

theorem Pack.add {R : Block → Prop} {l r : List Label} {k : Nat} {F : Family} {B : Block}
    (h : Pack R l k F) (hr : R B) (ne : B.Nonempty)
    (dis : ∀ i ∈ B, i ∉ l) (cover : ∀ i, i ∈ r ↔ i ∈ B ∨ i ∈ l) :
    Pack R r (k+1) (insert B F) := by
  have bn : B ∉ F := by
    obtain ⟨i,hi⟩ := ne
    exact fun e => dis i hi (h.support B e i hi)
  refine ⟨by rw [Finset.card_insert_of_notMem bn,h.size], ?_, ?_, ?_⟩
  · intro C hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hr
    · exact h.good C hc
  · intro C hc i hi
    rw [cover]
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact .inl hi
    · exact .inr (h.support C hc i hi)
  · intro i hi
    rcases (cover i).mp hi with hi | hi
    · refine ⟨B, ⟨Finset.mem_insert_self _ _,hi⟩, ?_⟩
      rintro C ⟨hc,hc'⟩
      exact (Finset.mem_insert.mp hc).resolve_right fun he => dis i hi (h.support C he i hc')
    · obtain ⟨C,⟨hc,hc'⟩,hu⟩ := h.unique i hi
      refine ⟨C, ⟨Finset.mem_insert_of_mem hc,hc'⟩, ?_⟩
      rintro D ⟨hd,hd'⟩
      exact hu D ⟨(Finset.mem_insert.mp hd).resolve_left fun eq =>
        dis i (eq ▸ hd') hi,hd'⟩

theorem Rich.add {R : Block → Prop} {l r : List Label} {k n : Nat} {B : Block}
    (h : Rich n (Pack R l k)) (hr : R B) (ne : B.Nonempty)
    (dis : ∀ i ∈ B, i ∉ l) (cover : ∀ i, i ∈ r ↔ i ∈ B ∨ i ∈ l) :
    Rich n (fun F => Pack R r (k+1) F ∧ B ∈ F) := by
  obtain ⟨z,hz,zn,zs⟩ := h
  refine ⟨z.map (insert B),by simp [hz], (List.nodup_map_iff_inj_on zn).mpr ?_, ?_⟩
  · have bn : ∀ F ∈ z, B ∉ F := by
      obtain ⟨i,hi⟩ := ne
      exact fun F hf he => dis i hi ((zs F hf).support B he i hi)
    intro F hf G hg e
    simpa [Finset.erase_insert (bn F hf), Finset.erase_insert (bn G hg)]
      using congrArg (fun U : Family => U.erase B) e
  · intro F hf
    obtain ⟨G,hg,rfl⟩ := List.mem_map.mp hf
    exact ⟨(zs G hg).add hr ne dis cover,Finset.mem_insert_self _ _⟩

theorem Pack.same {R : Block → Prop} {l : List Label} {k : Nat} {F : Family}
    (h : Pack R l k F) {a b c d e : Label}
    (h1 : ({a,b,c} : Block) ∈ F) (h2 : ({a,d,e} : Block) ∈ F) :
    ({a,b,c} : Block) = {a,d,e} := by
  have ha := h.support _ h1 a (by simp)
  exact (h.unique a ha).unique ⟨h1, by simp⟩ ⟨h2,by simp⟩

set_option maxHeartbeats 1000000 in
theorem packWays (R : Block → Prop) (f : Label → Bool) (k : Nat) (l : List Label)
    (nd : l.Nodup)
    (tri : ∀ a b c, [a,b,c].Sublist l → f a ≠ f b → f a = f c → R {a,b,c}) :
    Rich (ways k (l.map f)) (Pack R l k) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil =>
      refine ⟨[∅], rfl, by simp, ?_⟩
      intro F h
      simp only [List.mem_singleton] at h
      subst F
      exact ⟨rfl,by simp,by simp,by simp⟩
    | cons => exact Rich.zero _
  | succ k ih =>
    cases l with
    | nil => exact Rich.zero _
    | cons a l =>
      rw [List.map_cons, ways, splits_map, List.map_map]
      have nd' := (List.nodup_cons.mp nd).2
      refine Rich.sum _ _ _ (fun x F => ∃ c, f a ≠ f x.2.1 ∧ f a = f c ∧
        ({a,x.2.1,c} : Block) ∈ F) ?_ ?_
      · rintro ⟨u,b,v⟩ h
        obtain rfl := cut_mem h
        simp only [Function.comp_apply]
        by_cases hb : f a = f b
        · simp only [hb, beq_self_eq_true, ite_true]
          exact Rich.zero _
        simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ite_false, splits_map, List.map_map]
        have nv := (List.nodup_cons.mp (List.nodup_append.mp nd').2.1).2
        refine Rich.sum _ _ _ (fun y F => f a = f y.2.1 ∧ y.2.1 ≠ a ∧
          ({a,b,y.2.1} : Block) ∈ F) ?_ ?_
        · rintro ⟨p,c,q⟩ hc
          obtain rfl := cut_mem hc
          simp only [Function.comp_apply]
          by_cases he : f a = f c
          · simp only [he, beq_self_eq_true, ite_true, ← List.map_append]
            have sn : (a :: b :: c :: (u ++ p ++ q)).Nodup := by
              rw [List.append_assoc]
              apply (List.Perm.cons a (List.Perm.trans List.perm_middle
                (List.Perm.cons b (by simpa only [List.append_assoc] using (List.perm_middle (l₁ := u ++ p) (l₂ := q) (a := c)))))).nodup_iff.mp nd
            simp only [List.nodup_cons,List.mem_cons,not_or] at sn
            have sub : (u ++ p ++ q).Sublist (a :: (u ++ b :: (p ++ c :: q))) := by
              rw [List.append_assoc]
              exact List.sublist_cons_of_sublist _ ((List.Sublist.refl _).append
                (List.sublist_cons_of_sublist _ ((List.Sublist.refl _).append
                  (List.sublist_cons_of_sublist _ (.refl _)))))
            have abc : [a,b,c].Sublist (a :: (u ++ b :: (p ++ c :: q))) := by
              apply List.cons_sublist_cons.mpr
              apply List.Sublist.trans _ (List.sublist_append_right _ _)
              apply List.cons_sublist_cons.mpr
              simp
            have sm := ih _ sn.2.2.2 (fun i j z h => tri i j z (h.trans sub))
            have add := sm.add (r := a :: (u ++ b :: (p ++ c :: q))) (tri a b c abc hb he)
              (by simp) (by simp only [Finset.mem_insert, Finset.mem_singleton]
                            rintro i (rfl|rfl|rfl)
                            · exact sn.1.2.2
                            · exact sn.2.1.2
                            · exact sn.2.2.1)
              (by intro i; simp; tauto)
            exact add.weaken fun F hF =>
              ⟨⟨hF.1,c,he ▸ hb,rfl,hF.2⟩,trivial,Ne.symm sn.1.2.1,hF.2⟩
          · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ite_false]
            exact Rich.zero _
        · apply (split_pairwise nv).imp
          rintro x y ne F ⟨hF,_⟩ ⟨hc,ha,hx⟩ ⟨_,_,hy⟩
          have mem : x.2.1 ∈ ({a,b,y.2.1} : Block) := by rw [← hF.same hx hy]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at mem
          rcases mem with e | e | e
          · exact ha e
          · exact hb (hc.trans (congrArg f e))
          · exact ne e
      · apply (split_pairwise nd').imp
        rintro x y ne F hF ⟨c,hb,_,hx⟩ ⟨d,_,hd,hy⟩
        have mem : x.2.1 ∈ ({a,y.2.1,d} : Block) := by rw [← hF.same hx hy]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at mem
        rcases mem with e | e | e
        · exact hb (congrArg f e.symm)
        · exact ne e
        · exact hb (hd.trans (congrArg f e.symm))
end SierksmaCertificate

namespace SierksmaCertificate

abbrev Config := Label → Plane
def det (a b : Plane) : ℝ := a.1 * b.2 - a.2 * b.1

theorem det_rev (x y : Plane) : det x y = -det y x := by unfold det; ring

def Hit (P : Config) (o : Plane) (B : Block) : Prop :=
  o ∈ convexHull ℝ (P '' (B : Set Label))

def Tri (P : Config) (o : Plane) (B : Block) : Prop := B.card = 3 ∧ Hit P o B

theorem pos_hit {P : Config} {o : Plane} {i j k : Label}
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a • (P i - o) + b • (P j - o) + c • (P k - o) = 0) :
    Hit P o {i,j,k} := by
  let B : Block := {i,j,k}
  let s := convexHull ℝ (P '' (B : Set Label))
  have co : Convex ℝ s := convex_convexHull ℝ _
  have mem : ∀ p ∈ B, P p ∈ s := fun p hp => subset_convexHull ℝ _ ⟨p,hp,rfl⟩
  have ab : 0 < a+b := by positivity
  have abc : 0 < a+b+c := by positivity
  have u := co (mem i (by simp [B])) (mem j (by simp [B])) (a := a/(a+b))
    (b := b/(a+b)) (by positivity) (by positivity) (by rw [← add_div,div_self ab.ne'])
  have v := co u (mem k (by simp [B])) (a := (a+b)/(a+b+c))
    (b := c/(a+b+c)) (by positivity) (by positivity) (by rw [← add_div,div_self abc.ne'])
  change o ∈ s
  convert v using 1
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  · have eq := congrArg Prod.fst h
    simp only [Prod.smul_fst,Prod.fst_add,Prod.fst_sub,Prod.fst_zero,smul_eq_mul] at eq
    field_simp
    linear_combination -eq
  · have eq := congrArg Prod.snd h
    simp only [Prod.smul_snd,Prod.snd_add,Prod.snd_sub,Prod.snd_zero,smul_eq_mul] at eq
    field_simp
    linear_combination -eq

def turn (P : Config) (o : Plane) (i j : Label) := det (P i - o) (P j - o)

theorem triangle {P : Config} {o : Plane} {i j k : Label}
    (hij : turn P o i j < 0) (hjk : turn P o j k < 0) (hik : 0 < turn P o i k) :
    Tri P o {i,j,k} := by
  have e : ∀ a, turn P o a a = 0 := by intro a; unfold turn det; ring
  have ij : i ≠ j := by intro h; subst j; simp [e] at hij
  have ik : i ≠ k := by intro h; subst k; simp [e] at hik
  have jk : j ≠ k := by intro h; subst k; simp [e] at hjk
  refine ⟨by simp [ij,ik,jk],pos_hit _ _ _ (neg_pos.mpr hjk) hik (neg_pos.mpr hij) ?_⟩
  ext <;> simp [turn, det] <;> ring

def Before (P : Config) (o : Plane) (f : Label → Bool) (i j : Label) : Prop :=
  if f i = f j then 0 < turn P o i j else turn P o i j < 0

theorem before_ne {P : Config} {o : Plane} {f : Label → Bool} {i j : Label}
    (h : Before P o f i j) : i ≠ j := by
  intro e; subst j
  simp [Before,turn,det,mul_comm] at h

theorem triangles {P : Config} {o : Plane} {f : Label → Bool} {l : List Label}
    (h : l.Pairwise (Before P o f)) (k : Nat) :
    Rich (ways k (l.map f)) (Pack (Tri P o) l k) := by
  refine packWays _ _ _ _ (h.imp fun h => before_ne h) ?_
  intro a b c sub ab ac
  have bc : f b ≠ f c := by exact fun e => ab (ac.trans e.symm)
  have tr := h.sublist sub
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,
    Before,ite_eq_right ab,ite_eq_left ac,ite_eq_right bc] at tr
  exact triangle tr.1.1 tr.2.1.1 tr.1.2.1

end SierksmaCertificate

namespace SierksmaCertificate

def Valid (P : Config) (F : Family) : Prop :=
  F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
    (∀ i : Label, ∃! B, B ∈ F ∧ i ∈ B) ∧ ∃ y : Plane, ∀ B ∈ F, Hit P y B

def tag (F : Family) := F.filter fun B => B.card < 3

structure Center (P : Config) (A : Family) (k : Nat) (w : List Bool) : Prop where
  size : A.card + k = 4
  data : ∃ (o : Plane) (l : List Label) (f : Label → Bool),
    (∀ B ∈ A, B.Nonempty ∧ B.card < 3 ∧ Hit P o B) ∧
    (∀ i ∈ l, ∀ B ∈ A, i ∉ B) ∧
    (∀ i ∉ l, ∃! B, B ∈ A ∧ i ∈ B) ∧
    l.Pairwise (Before P o f) ∧ l.map f = w

theorem extend {P : Config} {A : Family} {k : Nat} {w : List Bool}
    (h : Center P A k w) : Rich (ways k w) (fun G => Valid P G ∧ tag G = A) := by
  obtain ⟨size,o,l,f,ok,miss,cover,order,rfl⟩ := h
  obtain ⟨z,hz,zn,zs⟩ := triangles order k
  have dis : ∀ F ∈ z, Disjoint A F := by
    intro F hf
    apply Finset.disjoint_left.mpr
    intro B ha hb
    exact (ok B ha).2.1.ne ((zs F hf).good B hb).1
  refine ⟨z.map (fun F => A ∪ F), by simp [hz], (List.nodup_map_iff_inj_on zn).mpr ?_, ?_⟩
  · intro F hf G hg eq
    ext B
    by_cases b : B ∈ A
    · simp [Finset.disjoint_left.mp (dis F hf) b, Finset.disjoint_left.mp (dis G hg) b]
    · simpa [b] using (show B ∈ A ∪ F ↔ B ∈ A ∪ G by rw [eq])
  intro G hG
  obtain ⟨F,hf,rfl⟩ := List.mem_map.mp hG
  have t := zs F hf
  refine ⟨⟨by rw [Finset.card_union_of_disjoint (dis F hf), t.size, size],?_,?_,o,?_⟩,?_⟩
  · intro B hb
    rcases Finset.mem_union.mp hb with h | h
    · exact (ok _ h).1
    · exact Finset.card_pos.mp (by rw [(t.good B h).1]; decide)
  · intro i
    by_cases hi : i ∈ l
    · obtain ⟨B,⟨hb,bi⟩,hu⟩ := t.unique i hi
      refine ⟨B,⟨Finset.mem_union_right _ hb,bi⟩,?_⟩
      rintro C ⟨hc,ci⟩
      exact hu C ⟨(Finset.mem_union.mp hc).resolve_left (fun e => miss i hi C e ci),ci⟩
    · obtain ⟨B,⟨hb,bi⟩,hu⟩ := cover i hi
      refine ⟨B,⟨Finset.mem_union_left _ hb,bi⟩,?_⟩
      rintro C ⟨hc,ci⟩
      exact hu C ⟨(Finset.mem_union.mp hc).resolve_right (fun e => hi (t.support C e i ci)),ci⟩
  · intro B hb
    exact (Finset.mem_union.mp hb).elim (fun h => (ok B h).2.2) (fun h => (t.good B h).2)
  · ext B
    simp only [tag,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right fun e => h.2.ne (t.good B e).1,
      fun h => ⟨.inl h,(ok B h).2.1⟩⟩

open Classical in
noncomputable def total (P : Config) := (Finset.univ.filter (Valid P)).card

theorem count_centers {P : Config} {α : Type} (l : List α) (a : α → Family)
    (n : α → Nat) (w : α → List Bool)
    (dist : (l.map a).Nodup)
    (ok : ∀ i ∈ l, Center P (a i) (n i) (w i)) :
    (l.map fun i => ways (n i) (w i)).sum ≤ total P := by
  classical
  have r := Rich.sum l (fun i => ways (n i) (w i)) (Valid P)
    (fun i F => tag F = a i) (fun i hi => extend (ok i hi))
    ((List.pairwise_map.mp dist).imp fun ne F _ e g => ne (e.symm.trans g))
  obtain ⟨z,hz,hn,hv⟩ := r
  rw [← hz, ← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card fun F hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ F,hv F (List.mem_toFinset.mp hf)⟩

abbrev Item := Family × Nat × List Bool
abbrev Crossing := Family × List Bool × List Bool
abbrev Single := Family × List Bool

def centersList (s : List Single) (c : List Crossing) : List Item :=
  (s.map fun p => (p.1,3,p.2)) ++ (c.map fun p => (p.1,2,p.2.1 ++ p.2.2))

theorem bound {P : Config} (s : List Single) (c : List Crossing)
    (ten : s.length = 10)
    (hs : ∀ p ∈ s, p.2.length = 9 ∧ Center P p.1 3 p.2)
    (hc : ∀ p ∈ c, p.2.1.length + p.2.2.length = 6 ∧ Center P p.1 2 (p.2.1 ++ p.2.2))
    (dist : (s.map Prod.fst ++ c.map Prod.fst).Nodup)
    (balance : (s.map (fun p => startSum p.2)).sum + (c.map (fun p => crossS p.2)).sum = 0) :
    36 ≤ total P := by
  have h := certificate (s.map Prod.snd) (c.map Prod.snd) (by simp [ten])
    (by intro w hw; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw; exact (hs p hp).1)
    (by intro w hw; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw; exact (hc p hp).1)
    (by simpa [Function.comp_def] using balance)
  have step := count_centers (P := P) (centersList s c) Prod.fst (fun i => i.2.1)
    (fun i => i.2.2) (by simpa [centersList,Function.comp_def] using dist)
    (by
      intro i hi
      rcases List.mem_append.mp hi with h | h
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        exact (hs p hp).2
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        exact (hc p hp).2)
  exact h.trans (by simpa [centersList, Function.comp_def,crossN] using step)

end SierksmaCertificate

namespace SierksmaCertificate
open Set

def axis (P : Config) (o z : Plane) (i : Label) := det z (P i - o)
noncomputable def side (P : Config) (o z : Plane) (i : Label) := decide (0 < axis P o z i)
def dot (u v : Plane) := u.1*v.1 + u.2*v.2
noncomputable def key (P : Config) (o z : Plane) (i : Label) := -dot z (P i - o) / axis P o z i

variable {P : Config} {o z : Plane} {i j : Label}

theorem key_lt (hi : axis P o z i ≠ 0) (hj : axis P o z j ≠ 0) :
    key P o z i < key P o z j ↔ Before P o (side P o z) i j := by
  have pos : 0 < dot z z := by
    unfold dot
    by_cases e : z.1 = 0
    · have nz : z.2 ≠ 0 := by intro h; simp [axis,det,e,h] at hi
      nlinarith [sq_pos_of_ne_zero nz]
    · nlinarith [sq_pos_of_ne_zero e,sq_nonneg z.2]
  have eq : (key P o z j - key P o z i) * (axis P o z i * axis P o z j) =
      dot z z * turn P o i j := by
    unfold key
    field_simp
    unfold dot turn axis det
    ring
  rw [← sub_pos, Before]
  by_cases e : side P o z i = side P o z j
  · rw [ite_eq_left e]; conv_rhs => rw [← mul_pos_iff_of_pos_left pos,← eq]
    apply (mul_pos_iff_of_pos_right _).symm
    simp only [side,decide_eq_decide] at e
    rcases hi.lt_or_gt with h|h
    · exact mul_pos_of_neg_of_neg h (lt_of_not_ge fun g => (e.mpr (lt_of_le_of_ne g hj.symm)).not_ge h.le)
    · exact mul_pos h (e.mp h)
  · rw [ite_eq_right e]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ pos, mul_zero, ← eq]
    have n : axis P o z i * axis P o z j < 0 := by
      simp only [side,decide_eq_decide] at e
      rcases hi.lt_or_gt with h|h
      · exact mul_neg_of_neg_of_pos h (by by_contra g; exact e (iff_of_false (not_lt.mpr h.le) g))
      · exact mul_neg_of_pos_of_neg h (lt_of_not_ge fun g => e (iff_of_true h (lt_of_le_of_ne g hj.symm)))
    constructor
    · exact fun h => mul_neg_of_pos_of_neg h n
    · exact fun h => lt_of_not_ge fun g => h.not_ge (mul_nonneg_of_nonpos_of_nonpos g n.le)

theorem key_eq (hi : axis P o z i ≠ 0) (hj : axis P o z j ≠ 0) :
    key P o z i = key P o z j ↔ turn P o i j = 0 := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt, key_lt hi hj, key_lt hj hi]
  unfold Before turn
  simp only [det_rev (P j - o),eq_comm (a := side P o z j)]
  split <;> constructor <;> intro h <;> (first | linarith | constructor <;> linarith)

theorem sorted_key {l : List Label} (nz : ∀ i ∈ l, axis P o z i ≠ 0) :
    l.Pairwise (fun i j => key P o z i < key P o z j) ↔
    l.Pairwise (Before P o (side P o z)) :=
  ⟨fun h => h.imp_of_mem fun hi hj => (key_lt (nz _ hi) (nz _ hj)).mp,
    fun h => h.imp_of_mem fun hi hj => (key_lt (nz _ hi) (nz _ hj)).mpr⟩

theorem angle_order {l : List Label} (nd : l.Nodup)
    (nz : ∀ i ∈ l, axis P o z i ≠ 0)
    (nc : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → turn P o i j ≠ 0) :
    ∃ r, List.Perm r l ∧ r.Pairwise (Before P o (side P o z)) := by
  obtain ⟨r,p,h⟩ := sorted_exists (x := 0) (f := fun i _ => key P o z i) nd (by
    intro i hi j hj e
    by_contra ne
    exact nc i hi j hj ne ((key_eq (nz i hi) (nz j hj)).mp e))
  exact ⟨r,p,(sorted_key (fun i hi => nz i (p.mem_iff.mp hi))).mp h⟩

def rotateBits (a : Bool) (u v : List Bool) := if a then v ++ flip u else flip v ++ u

theorem before_reverse {f : Label → Bool} {i j : Label} (h : Before P o f i j) :
    (0 < turn P o i j ↔ f i = f j) ∧ (turn P o i j < 0 ↔ f i ≠ f j) := by
  unfold Before at h
  split at h <;> simp_all [not_lt_of_ge,le_of_lt]

theorem rotate_start {f : Label → Bool} {u v : List Label}
    (h : (u ++ i :: v).Pairwise (Before P o f)) :
    (v ++ u).Pairwise (Before P o (side P o (P i - o))) ∧
    (v ++ u).map (side P o (P i - o)) = rotateBits (f i) (u.map f) (v.map f) := by
  simp only [List.pairwise_append,List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at h
  have r : ∀ j ∈ v, side P o (P i - o) j = (f i == f j) := by
    intro j hj
    apply Bool.eq_iff_iff.mpr
    rw [side, decide_eq_true_eq, beq_iff_eq]
    exact (before_reverse (h.2.1.1 j hj)).1
  have l : ∀ j ∈ u, side P o (P i - o) j = !(f i == f j) := by
    intro j hj
    apply Bool.eq_iff_iff.mpr
    simp only [side,axis,decide_eq_true_eq,det_rev (P i - o),Left.neg_pos_iff,
      Bool.not_eq_true',beq_eq_false_iff_ne]
    exact (before_reverse (h.2.2 j hj).1).2.trans ne_comm
  constructor
  · rw [List.pairwise_append]
    refine ⟨h.2.1.2.imp_of_mem ?_,h.1.imp_of_mem ?_,?_⟩
    · intro a b ha hb g
      unfold Before at *
      rw [r a ha, r b hb]
      cases f i <;> simpa using g
    · intro a b ha hb g
      unfold Before at *
      rw [l a ha,l b hb]
      cases f i <;> simpa using g
    · intro a ha b hb
      have g := (h.2.2 b hb).2 a ha
      unfold Before turn at g ⊢
      rw [r a ha,l b hb,det_rev (P a - o)]
      cases f i <;> cases ea : f a <;> cases eb : f b <;> simp [ea,eb] at g ⊢ <;> exact g
  · rw [List.map_append]
    unfold rotateBits flip
    split <;> rename_i e <;> simp only [List.map_map, Function.comp_def] <;>
      congr 1 <;> apply List.map_congr_left <;> intro j hj
    · simp [r j hj,e]
    · simp [l j hj,e]
    · simp [r j hj,Bool.eq_false_iff.mpr e]
    · simp [l j hj,Bool.eq_false_iff.mpr e]

end SierksmaCertificate

namespace SierksmaCertificate
open Set

abbrev Edge := {p : Label × Label // p.1 < p.2}
def a (e : Edge) := e.val.1
def b (e : Edge) := e.val.2
theorem ab (e : Edge) : a e < b e := e.property

def edge (e : Edge) : Block := {a e,b e}
def free (e : Edge) : Finset Label := Finset.univ \ edge e
def apart (e g : Edge) := a g ∈ free e ∧ b g ∈ free e
theorem mem_free {i : Label} {e : Edge} : i ∈ free e ↔ i ≠ a e ∧ i ≠ b e := by
  simp [free, edge,not_or]
theorem apart.symm {e g : Edge} (h : apart e g) : apart g e := by
  simp only [apart,mem_free] at *
  exact ⟨⟨h.1.1.symm,h.2.1.symm⟩,h.1.2.symm,h.2.2.symm⟩

theorem edge_inj : Function.Injective edge := by
  intro e g h
  have h1 : a e ∈ edge g := by rw [← h]; simp [edge]
  have h2 : b e ∈ edge g := by rw [← h]; simp [edge]
  simp [edge] at h1 h2
  have ha := ab e
  have hb := ab g
  apply Subtype.ext
  apply Prod.ext
  · change a e = a g
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> order
  · change b e = b g
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> order

def dir (P : Config) (e : Edge) := P (b e) - P (a e)
def loc (P : Config) (e : Edge) (t : ℝ) := P (a e) + t • dir P e
def ht (P : Config) (e : Edge) := axis P (P (a e)) (dir P e)
noncomputable def color (P : Config) (e : Edge) := side P (P (a e)) (dir P e)
noncomputable def line (P : Config) (e : Edge) (i : Label) (t : ℝ) :=
  key P (loc P e t) (dir P e) i
def test (P : Config) (e g : Edge) (t : ℝ) := turn P (loc P e t) (a g) (b g)

structure Generic (P : Config) : Prop where
  nz : ∀ e i, i ∈ free e → ht P e i ≠ 0
  unique : ∀ e g h t, apart e g → apart e h → test P e g t = 0 → test P e h t = 0 → g = h

variable {P : Config} {e g : Edge} {i j : Label} {t : ℝ}
@[simp] theorem loc0 (P : Config) (e : Edge) : loc P e 0 = P (a e) := by simp [loc]
@[simp] theorem loc1 (P : Config) (e : Edge) : loc P e 1 = P (b e) := by simp [loc,dir]
theorem axis_const (P : Config) (e : Edge) (i : Label) (t : ℝ) :
    axis P (loc P e t) (dir P e) i = ht P e i := by
  simp [axis,ht,loc,det]; ring
theorem side_const (P : Config) (e : Edge) (t : ℝ) :
    side P (loc P e t) (dir P e) = color P e := by
  funext i; unfold color side; rw [axis_const]; rfl

theorem test_eq (P : Config) (e g : Edge) (t : ℝ) :
    test P e g t = (1-t)*ht P g (a e) + t*ht P g (b e) := by
  simp [test,ht,axis,turn,loc,dir,det]; ring

theorem test_det (P : Config) (e g : Edge) (t : ℝ) :
    test P e g t = det (dir P g) (loc P e t - P (a g)) := by
  simp [test,turn,dir,det]; ring

theorem line_eq (G : Generic P) (hi : i ∈ free e) (hj : j ∈ free e) :
    line P e i t = line P e j t ↔ turn P (loc P e t) i j = 0 := by
  apply key_eq <;> rw [axis_const]
  · exact G.nz e i hi
  · exact G.nz e j hj

theorem line_formula (P : Config) (e : Edge) (i : Label) (t : ℝ) :
    line P e i t = (-dot (dir P e) (P i - P (a e)) + t * dot (dir P e) (dir P e)) / ht P e i := by
  unfold line key; rw [axis_const]; congr 1; simp [loc,dot]; ring

theorem cont_line (P : Config) (e : Edge) (i : Label) : Continuous (line P e i) := by
  simp_rw [funext (line_formula P e i)]
  fun_prop

theorem turn_rev (P : Config) (o : Plane) (i j : Label) :
    turn P o i j = -turn P o j i := det_rev _ _

theorem generic_turn (G : Generic P) {k : Label} (hk : k ≠ i) (hk' : k ≠ j) (ne : i ≠ j) :
    turn P (P k) i j ≠ 0 := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h := G.nz ⟨(i,j),lt⟩ k (mem_free.mpr ⟨hk,hk'⟩)
    change det (P j - P i) (P k - P i) ≠ 0 at h
    convert h using 1
    simp [turn,det]; ring
  · have h := G.nz ⟨(j,i),lt⟩ k (mem_free.mpr ⟨hk',hk⟩)
    change det (P i - P j) (P k - P j) ≠ 0 at h
    rw [turn_rev,neg_ne_zero]
    convert h using 1
    simp [turn,det]; ring

theorem event_unique (G : Generic P) (ap : apart e g) {u v : ℝ}
    (hu : test P e g u = 0) (hv : test P e g v = 0) : u = v := by
  rw [test_eq] at hu hv
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (u-v)*ht P g (a e) = 0 by
    linear_combination u * hv - v * hu)).resolve_right (G.nz _ _ ap.symm.1)

def Event (P : Config) (e g : Edge) : Prop :=
  apart e g ∧ ∃ t ∈ Ioo (0:ℝ) 1, test P e g t = 0

noncomputable def time (P : Config) (e g : Edge) : ℝ :=
  open Classical in
  if h : Event P e g then h.2.choose else 0

theorem Event.spec (h : Event P e g) :
    time P e g ∈ Ioo (0:ℝ) 1 ∧ test P e g (time P e g) = 0 := by
  rw [time,dite_eq_left h]; exact h.2.choose_spec

theorem Event.opposite (G : Generic P) (h : Event P e g) :
    color P g (a e) ≠ color P g (b e) := by
  obtain ⟨ap,t,⟨h0,h1⟩,eq⟩ := h
  rw [test_eq] at eq
  have ma := G.nz _ _ ap.symm.1
  have mb := G.nz _ _ ap.symm.2
  change decide (0 < ht P g (a e)) ≠ decide (0 < ht P g (b e))
  intro c
  simp only [decide_eq_decide] at c
  rcases ma.lt_or_gt with ha|ha
  · have hb : ht P g (b e) < 0 := lt_of_le_of_ne (not_lt.mp (mt c.mpr ha.not_gt)) mb
    exact (add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h1) ha)
      (mul_neg_of_pos_of_neg h0 hb)).ne eq
  · exact (add_pos (mul_pos (sub_pos.mpr h1) ha) (mul_pos h0 (c.mp ha))).ne' eq

theorem event_of_opp (G : Generic P) (ap : apart e g)
    (opp : color P e (a g) ≠ color P e (b g)) : Event P g e := by
  change decide (0 < ht P e (a g)) ≠ decide (0 < ht P e (b g)) at opp
  simp only [ne_eq,decide_eq_decide] at opp
  have ha := G.nz _ _ ap.1
  have hb := G.nz _ _ ap.2
  refine ⟨ap.symm, ?_⟩
  have ht0 : test P g e 0 = ht P e (a g) := by simp [test_eq]
  have ht1 : test P g e 1 = ht P e (b g) := by simp [test_eq]
  have co : Continuous (test P g e) := by simp_rw [funext (test_eq P g e)]; fun_prop
  rcases ha.lt_or_gt with lt|lt
  · have pos : 0 < ht P e (b g) := by by_contra q; exact opp (iff_of_false lt.not_gt q)
    exact intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) co.continuousOn
      (show (0:ℝ) ∈ Ioo (test P g e 0) (test P g e 1) by rw [ht0,ht1];exact ⟨lt,pos⟩)
  · have neg : ht P e (b g) < 0 := lt_of_le_of_ne (not_lt.mp fun q => opp (iff_of_true lt q)) hb
    exact intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1) co.continuousOn
      (show (0:ℝ) ∈ Ioo (test P g e 1) (test P g e 0) by rw [ht0,ht1];exact ⟨neg,lt⟩)

theorem common (G : Generic P) (h : Event P e g) (h' : Event P g e) :
    loc P e (time P e g) = loc P g (time P g e) := by
  have h1 := h.spec.2
  have h2 := h'.spec.2
  rw [test_det] at h1 h2
  have nd : det (dir P e) (dir P g) ≠ 0 := by
    intro d
    apply G.nz _ _ h.1.symm.1
    have v : ht P g (a e) = det (dir P g) (loc P e (time P e g) - P (a g)) +
        time P e g * det (dir P e) (dir P g) := by
      simp [ht,axis,loc,det];ring
    rw [v,h1,d];ring
  have v1 : det (dir P e) (loc P e (time P e g) - loc P g (time P g e)) = 0 := by
    rw [← neg_zero,← h2]; simp [loc,det];ring
  have v2 : det (dir P g) (loc P e (time P e g) - loc P g (time P g e)) = 0 := by
    rw [← h1]; simp [loc,det];ring
  apply sub_eq_zero.mp
  generalize (loc P e (time P e g) - loc P g (time P g e)) = z at v1 v2 ⊢
  ext
  · change z.1 = 0
    apply (mul_eq_zero.mp (show det (dir P e) (dir P g) * z.1 = 0 by
      unfold det at *
      linear_combination (dir P g).1 * v1 - (dir P e).1 * v2)).resolve_left nd
  · change z.2 = 0
    apply (mul_eq_zero.mp (show det (dir P e) (dir P g) * z.2 = 0 by
      unfold det at *
      linear_combination (dir P g).2 * v1 - (dir P e).2 * v2)).resolve_left nd

theorem loc_hit (P : Config) (e : Edge) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Hit P (loc P e t) (edge e) := by
  have h : ∀ i ∈ edge e, P i ∈ convexHull ℝ (P '' (edge e : Set Label)) :=
    fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩
  exact (convex_convexHull ℝ _).add_smul_mem (h (a e) (by simp [edge]))
    (by simpa [dir] using h (b e) (by simp [edge])) ⟨ht.1.le,ht.2.le⟩

end SierksmaCertificate

namespace SierksmaCertificate
open Set

variable {P : Config} {e g : Edge} {i j : Label} {t : ℝ}

def others (e g : Edge) := free e ∩ free g

theorem make_edge (ne : i ≠ j) : ∃ g : Edge, (a g = i ∧ b g = j) ∨ (a g = j ∧ b g = i) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨⟨(i,j),h⟩,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(j,i),h⟩,.inr ⟨rfl,rfl⟩⟩

theorem line_edge (G : Generic P) (hi : i ∈ free e) (hj : j ∈ free e)
    (ne : i ≠ j) (eq : line P e i t = line P e j t) :
    ∃ g, apart e g ∧ test P e g t = 0 ∧ i ∈ edge g ∧ j ∈ edge g := by
  have h := (line_eq G hi hj).mp eq
  obtain ⟨g,q|q⟩ := make_edge ne
  · exact ⟨g,by simp [apart,q,hi,hj],by simp [test,q,h],by simp [edge,q],by simp [edge,q]⟩
  · exact ⟨g,by simp [apart,q,hi,hj],by simp [test,q,turn_rev P _ j i,h],
      by simp [edge,q],by simp [edge,q]⟩

theorem complete (G : Generic P) (ht : t ∈ Icc (0:ℝ) 1) (hi : i ∈ free e)
    (hj : j ∈ free e) (ne : i ≠ j) (eq : line P e i t = line P e j t) :
    ∃ g, Event P e g ∧ time P e g = t := by
  obtain ⟨g,ap,z,_⟩ := line_edge G hi hj ne eq
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    rw [test_eq] at z
    exact ⟨ht.1.lt_of_ne fun h => G.nz _ _ ap.symm.1 (by rw [← h] at z; simpa using z),
      ht.2.lt_of_ne fun h => G.nz _ _ ap.symm.2 (by rw [h] at z; simpa using z)⟩
  have ev : Event P e g := ⟨ap,t,ht',z⟩
  exact ⟨g,ev,event_unique G ap ev.spec.2 z⟩

structure Layout (P : Config) (e g : Edge) (u v : List Label) : Prop where
  perm : (u ++ a g :: b g :: v).Perm (free e).toList
  sorted : (u ++ a g :: v).Pairwise (Before P (loc P e (time P e g)) (color P e))

theorem layout_exists (G : Generic P) (h : Event P e g) :
    ∃ u v, Layout P e g u v := by
  let xs := ((free e).erase (b g)).toList
  have hx : ∀ i, i ∈ xs ↔ i ≠ b g ∧ i ∈ free e := by simp [xs]
  obtain ⟨r,p,s⟩ := sorted_exists (f := line P e) (x := time P e g) (xs := xs)
    (Finset.nodup_toList _) (by
      intro i hi j hj eq
      rw [hx] at hi hj
      by_contra ne
      obtain ⟨k,ap,eq',ik,jk⟩ := line_edge G hi.2 hj.2 ne eq
      have kg := G.unique e k g _ ap h.1 eq' h.spec.2
      subst k
      simp [edge,hi.1,hj.1] at ik jk
      exact ne (ik.trans jk.symm))
  have ag : a g ∈ r := p.mem_iff.mpr ((hx _).mpr ⟨(ab g).ne,h.1.1⟩)
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ag
  refine ⟨u,v,?_,?_⟩
  · have q : (b g :: xs).Perm (free e).toList := by
      apply List.perm_ext_iff_of_nodup (by rw [List.nodup_cons]; exact ⟨by simp [xs],Finset.nodup_toList _⟩) (Finset.nodup_toList _ ) |>.mpr
      intro i
      simp only [List.mem_cons, hx, Finset.mem_toList]
      by_cases he : i = b g <;> simp [he,h.1.2]
    exact (List.Perm.trans ((List.Perm.swap (b g) (a g) v).append_left u)
      (List.perm_middle.trans ((List.Perm.cons _ p).trans q)))
  · have nz : ∀ i ∈ u ++ a g :: v, axis P (loc P e (time P e g)) (dir P e) i ≠ 0 := by
      intro i hi
      rw [axis_const]
      exact G.nz _ _ ((hx _).mp (p.mem_iff.mp hi)).2
    rw [← side_const P e (time P e g)]
    exact (sorted_key nz).mp s

theorem Layout.rest {u v : List Label} (l : Layout P e g u v) :
    (u ++ v).Nodup ∧ (u ++ v).toFinset = others e g := by
  have nd := l.perm.nodup_iff.mpr (Finset.nodup_toList _)
  rw [List.nodup_middle,List.nodup_cons,List.nodup_middle,List.nodup_cons] at nd
  refine ⟨nd.2.2,?_⟩
  ext i
  have m := l.perm.mem_iff (a := i)
  simp only [List.mem_append,List.mem_cons,Finset.mem_toList] at m
  simp only [List.mem_append,List.mem_cons,not_or] at nd
  rw [List.mem_toFinset,List.mem_append,others,Finset.mem_inter,← m,mem_free]
  grind

theorem Layout.keys {u v : List Label} (G : Generic P) (l : Layout P e g u v) :
    (u ++ a g :: v).Pairwise (fun i j => line P e i (time P e g) < line P e j (time P e g)) := by
  have nz : ∀ i ∈ u ++ a g :: v, axis P (loc P e (time P e g)) (dir P e) i ≠ 0 := by
    intro i hi
    rw [axis_const]
    apply G.nz
    rw [← Finset.mem_toList,← l.perm.mem_iff]
    simp only [List.mem_append,List.mem_cons] at *
    tauto
  exact (sorted_key nz).mpr (by rw [side_const];exact l.sorted)

theorem split_unique {u v w x : List Label} (G : Generic P) (l : Layout P e g u v)
    (l' : Layout P e g w x) : u = w ∧ v = x := by
  have p := l.perm.trans l'.perm.symm
  have perm : (u ++ a g :: v).Perm (w ++ a g :: x) := by
    apply List.Perm.cons_inv (a := b g)
    exact (List.perm_middle.symm.trans ((List.Perm.swap _ _ _).append_left _)).trans
      (p.trans (((List.Perm.swap _ _ _).append_left _).trans List.perm_middle))
  have eq := sorted_unique (f := line P e) (x := time P e g) ⟨perm,l.keys G⟩
    ⟨List.Perm.refl _,l'.keys G⟩
  have nd := (l.keys G).imp (fun {i j} h => show i ≠ j by intro eq; subst j; exact (lt_irrefl _) h)
  have nd' := (l'.keys G).imp (fun {i j} h => show i ≠ j by intro eq; subst j; exact (lt_irrefl _) h)
  have n := (List.nodup_cons.mp (List.nodup_middle.mp nd)).1
  have n' := (List.nodup_cons.mp (List.nodup_middle.mp nd')).1
  have cut : ∀ a : List Label, SierksmaCertificate.a g ∉ a → ∀ b,
      (a ++ SierksmaCertificate.a g :: b).idxOf (SierksmaCertificate.a g) = a.length := by
    intro a ha b
    induction a with
    | nil => simp
    | cons c a ih =>
      simp at ha
      simp [Ne.symm ha.1,ih ha.2]
  have sz : u.length = w.length := by
    rw [← cut u (fun h => n (List.mem_append_left _ h)) v,eq,
      cut w (fun h => n' (List.mem_append_left _ h)) x]
  have e1 := congrArg (List.take u.length) eq
  rw [List.take_left,sz,List.take_left] at e1
  subst w
  exact ⟨rfl,by simpa using eq⟩

end SierksmaCertificate

namespace SierksmaCertificate
open Set
noncomputable section
variable {P : Config} {e g : Edge} {u v : List Label}

def slope (P : Config) (e : Edge) (i : Label) := dot (dir P e) (dir P e) / ht P e i

theorem line_delta (P : Config) (e : Edge) (i : Label) (x y : ℝ) :
    line P e i x - line P e i y = (x-y)*slope P e i := by
  rw [line_formula,line_formula]; unfold slope; ring

theorem slope_color (G : Generic P) (e : Edge) (i : Label) (hi : i ∈ free e) :
    color P e i = true ↔ 0 < slope P e i := by
  have h := G.nz _ _ hi
  have pos : 0 < dot (dir P e) (dir P e) := by
    unfold dot
    by_cases he : (dir P e).1 = 0
    · have nz : (dir P e).2 ≠ 0 := by intro hh; simp [ht,axis,det,he,hh] at h
      nlinarith [sq_pos_of_ne_zero nz]
    · nlinarith [sq_pos_of_ne_zero he, sq_nonneg (dir P e).2]
  change decide (0 < ht P e i) = true ↔ _
  rw [decide_eq_true_eq,slope]
  exact ⟨fun h => div_pos pos h, fun h' => lt_of_not_ge fun hn => h'.not_ge (div_nonpos_of_nonneg_of_nonpos pos.le hn)⟩

def delta (P : Config) (e g : Edge) (u v : List Label) : Int :=
  open Classical in if Event P g e then jump (u.map (color P e)) (v.map (color P e)) else 0

theorem swap_layout (G : Generic P) (h : Event P e g) (l : Layout P e g u v) :
    SwapAt (free e).toList (line P e) (color P e) (time P e g) (delta P e g u v) := by
  have eq := (line_eq G h.1.1 h.1.2).mpr h.spec.2
  have d : ∀ x, line P e (a g) x - line P e (b g) x =
      (x-time P e g)*(slope P e (a g) - slope P e (b g)) := by
    intro x
    linear_combination line_delta P e (a g) x (time P e g) -
      line_delta P e (b g) x (time P e g) + eq
  have ne : slope P e (a g) ≠ slope P e (b g) := by
    intro he
    have dd := d 0
    rw [he,sub_self,mul_zero,sub_eq_zero] at dd
    have z := (line_eq G h.1.1 h.1.2).mp dd
    rw [loc0] at z
    exact generic_turn G (mem_free.mp h.1.1).1.symm (mem_free.mp h.1.2).1.symm (ab g).ne z
  have ca := slope_color G _ _ h.1.1
  have cb := slope_color G _ _ h.1.2
  have ev : Event P g e ↔ color P e (a g) ≠ color P e (b g) :=
    ⟨Event.opposite G,event_of_opp G h.1⟩
  rcases ne.lt_or_gt with lt | gt
  · refine ⟨u,v,b g,a g,((List.Perm.swap _ _ _).append_left _).trans l.perm,?_,
      eq.symm,?_,?_,?_⟩
    · have s := l.keys G
      simp only [List.pairwise_append,List.pairwise_cons,List.mem_cons,forall_eq_or_imp,
        eq] at s ⊢
      exact s
    · intro y hy; rw [← sub_pos,d]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hy) (sub_neg.mpr lt)
    · intro y hy; rw [← sub_neg,d]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hy) (sub_neg.mpr lt)
    · have c : color P e (a g) = true → color P e (b g) = true :=
        fun hh => cb.mpr ((ca.mp hh).trans lt)
      unfold delta jump
      simp only [ev]
      cases ea : color P e (a g) <;> cases eb : color P e (b g) <;> simp [ea,eb] at c ⊢
  · refine ⟨u,v,a g,b g,l.perm,l.keys G,eq,?_,?_,?_⟩
    · intro y hy; rw [← sub_neg,d]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hy) (sub_pos.mpr gt)
    · intro y hy; rw [← sub_pos,d]; exact mul_pos (sub_pos.mpr hy) (sub_pos.mpr gt)
    · have c : color P e (b g) = true → color P e (a g) = true :=
        fun hh => ca.mpr ((cb.mp hh).trans gt)
      unfold delta jump
      simp only [ev]
      cases ea : color P e (a g) <;> cases eb : color P e (b g) <;> simp [ea,eb] at c ⊢

def layouts (P : Config) (e g : Edge) : List Label × List Label :=
  open Classical in
  if h : ∃ p : List Label × List Label, Layout P e g p.1 p.2 then h.choose else ([],[])

theorem layouts_spec (G : Generic P) (h : Event P e g) :
    Layout P e g (layouts P e g).1 (layouts P e g).2 := by
  have ex : ∃ p : List Label × List Label, Layout P e g p.1 p.2 := by
    obtain ⟨u,v,l⟩ := layout_exists G h
    exact ⟨(u,v),l⟩
  rw [layouts,dite_eq_left ex]
  exact ex.choose_spec

def jmp (P : Config) (e g : Edge) :=
  delta P e g (layouts P e g).1 (layouts P e g).2

theorem jmp_eq (G : Generic P) (h : Event P e g) (k : Event P g e) (l : Layout P e g u v) :
    jmp P e g = jump (u.map (color P e)) (v.map (color P e)) := by
  obtain ⟨h1,h2⟩ := split_unique G (layouts_spec G h) l
  simp only [jmp,delta,h1,h2,ite_eq_left k]

end
end SierksmaCertificate

namespace SierksmaCertificate
open Set
noncomputable section
variable {P : Config} {e g : Edge} {u v : List Label}

theorem turn_at (P : Config) (e : Edge) (t : ℝ) (i : Label) :
    turn P (loc P e t) (a e) i = -t * ht P e i := by
  simp [turn,loc,axis,ht,det];ring

theorem side_at (P : Config) (e : Edge) {t : ℝ} (h : 0 < t) (i : Label) :
    0 < turn P (loc P e t) (a e) i ↔ ht P e i < 0 := by
  rw [turn_at,neg_mul,Left.neg_pos_iff]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ h,mul_zero]

theorem color_at (G : Generic P) {t : ℝ} (h : 0 < t) {i : Label} (hi : i ∈ free e) :
    (0 < turn P (loc P e t) (a e) i ↔ color P e i = false) ∧
    (turn P (loc P e t) (a e) i < 0 ↔ color P e i = true) := by
  change (_ ↔ decide (0 < ht P e i) = false) ∧ (_ ↔ decide (0 < ht P e i) = true)
  rw [side_at P e h,decide_eq_false_iff_not,decide_eq_true_eq,turn_at,neg_mul,neg_lt_zero,
    mul_pos_iff_of_pos_left h]
  exact ⟨⟨fun h => h.not_gt,fun hh => lt_of_le_of_ne (not_lt.mp hh) (G.nz _ _ hi)⟩, Iff.rfl⟩

theorem rotate_layout (G : Generic P) (h : Event P e g) (k : Event P g e)
    (l : Layout P e g u v) :
    Layout P g e v u ∧
    (v.map (color P g) = if color P e (a g) then flip (v.map (color P e)) else v.map (color P e)) ∧
    (u.map (color P g) = if color P e (a g) then u.map (color P e) else flip (u.map (color P e))) := by
  let O := loc P e (time P e g)
  let f := color P e
  let r := color P g
  have rel : ∀ i ∈ free g, (0 < turn P O (a g) i ↔ r i = false) ∧
      (turn P O (a g) i < 0 ↔ r i = true) := by
    intro i hi
    unfold O
    rw [common G h k]
    exact color_at G k.spec.1.1 hi
  have me : ∀ i ∈ u ++ v, i ∈ free e ∧ i ∈ free g := by
    intro i hi
    exact Finset.mem_inter.mp (l.rest.2 ▸ List.mem_toFinset.mpr hi : i ∈ others e g)
  have ea : r (a e) = !(f (a g)) := by
    have c := (rel _ k.1.1).2
    rw [turn_rev,neg_lt_zero] at c
    have eq := c.symm.trans (color_at G h.spec.1.1 h.1.1).1
    exact Bool.eq_iff_iff.mpr (by simpa only [Bool.not_eq_true'] using eq)
  have s : (u ++ a g :: v).Pairwise (Before P O f) := l.sorted
  simp only [List.pairwise_append,List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at s
  have rv : ∀ i ∈ v, r i = !(f (a g) == f i) := by
    intro i hi
    have eq := (rel i (me i (List.mem_append_right _ hi)).2).2.symm.trans
      (before_reverse (s.2.1.1 i hi)).2
    exact Bool.eq_iff_iff.mpr (by simpa only [Bool.not_eq_true',beq_eq_false_iff_ne] using eq)
  have ru : ∀ i ∈ u, r i = (f (a g) == f i) := by
    intro i hi
    have q := (rel i (me i (List.mem_append_left _ hi)).2).2
    rw [turn_rev,neg_lt_zero] at q
    have eq := q.symm.trans (before_reverse (s.2.2 i hi).1).1
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,eq_comm (a := f (a g))];exact eq)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · have rest : (v ++ u).toFinset = free g ∩ free e := by
      rw [List.toFinset_append,Finset.union_comm,← List.toFinset_append,l.rest.2,others,Finset.inter_comm]
    have nd := List.nodup_append_comm.mp l.rest.1
    have n1 : a e ∉ v ++ u := by
      rw [← List.mem_toFinset,rest]; simp [free,edge]
    have n2 : b e ∉ v ++ u := by
      rw [← List.mem_toFinset,rest]; simp [free,edge]
    have nd' : (v ++ a e :: b e :: u).Nodup := by
      rw [List.nodup_middle,List.nodup_cons,List.nodup_middle,List.nodup_cons]
      simp only [List.mem_append,not_or] at n1
      exact ⟨by simp [n1,(ab e).ne],n2,nd⟩
    apply (List.perm_ext_iff_of_nodup nd' (Finset.nodup_toList _)).mpr
    intro i
    have m : i ∈ v ++ u ↔ i ∈ free g ∧ i ∈ free e := by
      rw [← List.mem_toFinset,rest,Finset.mem_inter]
    simp only [List.mem_append,List.mem_cons,Finset.mem_toList] at m ⊢
    rw [mem_free (e := e)] at m
    have h1 := k.1.1
    have h2 := k.1.2
    grind
  · rw [← common G h k]
    change (v ++ a e :: u).Pairwise (Before P O r)
    simp only [List.pairwise_append,List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
    refine ⟨s.2.1.2.imp_of_mem ?_,⟨?_,s.1.imp_of_mem ?_⟩,?_⟩
    · intro i j hi hj q
      unfold Before at q ⊢
      rw [rv i hi,rv j hj]
      cases f (a g) <;> simpa using q
    · intro i hi
      have d := color_at G h.spec.1.1 (me i (List.mem_append_left _ hi)).1
      change (0 < turn P O (a e) i ↔ f i = false) ∧ (turn P O (a e) i < 0 ↔ f i = true) at d
      unfold Before
      rw [ea,ru i hi]
      cases f (a g) <;> cases q : f i <;> simp [q] at d ⊢ <;> tauto
    · intro i j hi hj q
      unfold Before at q ⊢
      rw [ru i hi,ru j hj]
      cases f (a g) <;> simpa using q
    · intro i hi
      constructor
      · have d := color_at G h.spec.1.1 (me i (List.mem_append_right _ hi)).1
        change (0 < turn P O (a e) i ↔ f i = false) ∧ (turn P O (a e) i < 0 ↔ f i = true) at d
        unfold Before
        rw [ea,rv i hi,turn_rev]
        cases f (a g) <;> cases q : f i <;> simp [q] at d ⊢ <;> tauto
      · intro j hj
        have q := (s.2.2 j hj).2 i hi
        unfold Before at q ⊢
        rw [rv i hi,ru j hj,turn_rev]
        cases f (a g) <;> cases ei : f i <;> cases ej : f j <;>
          simp [ei,ej] at q ⊢ <;> exact q
  · change v.map r = if f (a g) then flip (v.map f) else v.map f
    cases d : f (a g) <;> simp only [Bool.false_eq_true,ite_false,ite_true,flip,List.map_map,Function.comp_def] <;>
      apply List.map_congr_left <;> intro i hi <;> simp [rv i hi,d]
  · change u.map r = if f (a g) then u.map f else flip (u.map f)
    cases d : f (a g) <;> simp only [Bool.false_eq_true,ite_false,ite_true,flip,List.map_map,Function.comp_def] <;>
      apply List.map_congr_left <;> intro i hi <;> simp [ru i hi,d]

theorem jump_flip (u v : List Bool) : jump (flip u) (flip v) = jump u v := by
  have m : flip u ++ false :: true :: flip v = flip (u ++ true :: false :: v) := by simp [flip]
  have n : flip u ++ true :: false :: flip v = flip (u ++ false :: true :: v) := by simp [flip]
  rw [jump,m,n,flux_flip,flux_flip,jump]
  abel

theorem jmp_pair (G : Generic P) (h : Event P e g) (k : Event P g e)
    (l : Layout P e g u v) :
    pairScore (u.map (color P e)) (v.map (color P e)) = jmp P e g + jmp P g e := by
  obtain ⟨l',q,r⟩ := rotate_layout G h k l
  rw [jmp_eq G h k l,jmp_eq G k h l',q,r,pairScore]
  cases color P e (a g)
  · rfl
  · have hf : flip (flip (u.map (color P e))) = u.map (color P e) := by simp [flip,Function.comp_def]
    simpa only [ite_true,hf] using congrArg (fun z => jump (u.map (color P e)) (v.map (color P e)) + z)
      (jump_flip (v.map (color P e)) (flip (u.map (color P e)))).symm

end
end SierksmaCertificate

namespace SierksmaCertificate
open Set
noncomputable section
variable {P : Config} {e : Edge} {i j : Label}

def rest (i : Label) := Finset.univ.erase i
def remTwo (i j : Label) := ((rest i).erase j).toList

theorem rem_mem (i j k : Label) : k ∈ remTwo i j ↔ k ≠ i ∧ k ≠ j := by
  simp [remTwo,rest,and_comm]

theorem rem_perm (e : Edge) : (remTwo (a e) (b e)).Perm (free e).toList :=
  (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (Finset.nodup_toList _)).mpr
    fun k => by simp [rest,mem_free,and_comm]

def out (P : Config) (i j : Label) :=
  valueAt (remTwo i j) (fun k _ => key P (P i) (P j - P i) k) (side P (P i) (P j - P i)) 0

theorem out_eq (G : Generic P) (ne : i ≠ j) {l : List Label}
    (p : l.Perm (remTwo i j)) (h : l.Pairwise (Before P (P i) (side P (P i) (P j - P i)))) :
    out P i j = flux (l.map (side P (P i) (P j - P i))) := by
  have nz : ∀ k ∈ l, axis P (P i) (P j - P i) k ≠ 0 := by
    intro k hk
    obtain ⟨ki,kj⟩ := (rem_mem i j k).mp (p.mem_iff.mp hk)
    exact generic_turn G ne ki.symm kj.symm
  exact at_sorted _ ⟨p,(sorted_key nz).mpr h⟩

theorem generic_inj (G : Generic P) : Function.Injective P := by
  intro i j eq
  by_contra ne
  obtain ⟨k,ki,kj⟩ : ∃ k : Label, k ≠ i ∧ k ≠ j := by
    by_cases h : (0 : Label) = i ∨ (0 : Label) = j
    · by_cases h' : (1 : Label) = i ∨ (1 : Label) = j
      · exact ⟨2,by grind⟩
      · exact ⟨1,not_or.mp h'⟩
    · exact ⟨0,not_or.mp h⟩
  apply generic_turn G ki kj ne
  simp [turn,eq,det,mul_comm]

theorem single_ref (G : Generic P) (i : Label) :
    ∃ l : List Label, ∃ f : Label → Bool, l.Perm (rest i).toList ∧
      l.Pairwise (Before P (P i) f) := by
  let T := (rest i).image (fun j => (P j - P i).2 / (P j - P i).1)
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset T
  have nz : ∀ j ∈ (rest i).toList, axis P (P i) (1,r) j ≠ 0 := by
    intro j hj eq
    rw [Finset.mem_toList] at hj
    simp only [axis,det,one_mul,sub_eq_zero] at eq
    by_cases h : (P j - P i).1 = 0
    · rw [h,mul_zero] at eq
      have pp : P j - P i = 0 := Prod.ext h eq
      exact (Finset.mem_erase.mp hj).1 (generic_inj G (sub_eq_zero.mp pp))
    · exact hr (Finset.mem_image.mpr ⟨j,hj,(div_eq_iff h).mpr eq⟩)
  obtain ⟨l,p,s⟩ := angle_order (Finset.nodup_toList _) nz
    (by intro j hj k hk; simp [rest] at hj hk; exact generic_turn G (Ne.symm hj) (Ne.symm hk))
  exact ⟨l,_,p,s⟩

theorem start_eq (G : Generic P) {l : List Label} {f : Label → Bool}
    (p : l.Perm (rest i).toList) (s : l.Pairwise (Before P (P i) f)) :
    startSum (l.map f) = ∑ j ∈ rest i, out P i j := by
  have split : (splits l).map (fun x => x.2.1) = l := by simp [splits,Function.comp_def]
  have sm : l.toFinset = rest i := by ext k; simp [p.mem_iff]
  have nd := p.nodup_iff.mpr (Finset.nodup_toList _)
  unfold startSum
  rw [← sm, List.sum_toFinset _ nd]
  simp only [splits_map,List.map_map]
  conv_rhs => rw [← split,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,j,v⟩ h
  obtain rfl := cut_mem h
  obtain ⟨ord,w⟩ := rotate_start s
  have jn : j ≠ i := by
    have h := p.mem_iff.mp (show j ∈ u ++ j :: v by simp)
    simpa [rest] using h
  have q : (v ++ u).Perm (remTwo i j) := by
    rw [List.nodup_middle,List.nodup_cons] at nd
    apply (List.perm_ext_iff_of_nodup (List.nodup_append_comm.mp nd.2) (Finset.nodup_toList _)).mpr
    intro k
    have m := p.mem_iff (a := k)
    simp only [List.mem_append,List.mem_cons,Finset.mem_toList,rest,Finset.mem_erase,Finset.mem_univ,and_true] at m
    change k ∈ v ++ u ↔ k ∈ remTwo i j
    rw [rem_mem,List.mem_append]
    simp only [List.mem_append,not_or] at nd
    grind
  simp only [Function.comp_apply]
  rw [out_eq G jn.symm q ord,w]
  cases f j <;> simp [rotateBits,flip,Function.comp_def]

theorem line_regular (G : Generic P) (e : Edge) (t : ℝ) (ht : t = 0 ∨ t = 1) :
    ∃ l, SortedAt (free e).toList (line P e) t l := by
  apply sorted_exists (Finset.nodup_toList _)
  intro i hi j hj eq
  rw [Finset.mem_toList] at hi hj
  have z := (line_eq G hi hj).mp eq
  rw [mem_free] at hi hj
  by_contra ne
  rcases ht with rfl|rfl
  · rw [loc0] at z; exact generic_turn G hi.1.symm hj.1.symm ne z
  · rw [loc1] at z; exact generic_turn G hi.2.symm hj.2.symm ne z

theorem final_flux (G : Generic P) {r : List Label} (h : SortedAt (free e).toList (line P e) 1 r) :
    flux (r.map (color P e)) = -out P (b e) (a e) := by
  have p : r.Perm (remTwo (b e) (a e)) := by
    refine h.1.trans ?_
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (Finset.nodup_toList _)).mpr
    intro k
    simp [rest,mem_free,and_comm]
  have c : ∀ i ∈ r, side P (P (b e)) (P (a e) - P (b e)) i = !(color P e i) := by
    intro i hi
    have h0 := G.nz e i (Finset.mem_toList.mp (h.1.mem_iff.mp hi))
    have eq : axis P (P (b e)) (P (a e) - P (b e)) i = -ht P e i := by
      simp [axis,ht,dir,det];ring
    apply Bool.eq_iff_iff.mpr
    rw [side,eq,decide_eq_true_eq,Bool.not_eq_true']
    change 0 < -ht P e i ↔ decide (0 < ht P e i) = false
    rw [decide_eq_false_iff_not,Left.neg_pos_iff]
    exact ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (not_lt.mp h) h0⟩
  have nz : ∀ i ∈ r, axis P (loc P e 1) (dir P e) i ≠ 0 := by
    intro i hi
    rw [axis_const]
    exact G.nz _ _ (Finset.mem_toList.mp (h.1.mem_iff.mp hi))
  have o := (sorted_key nz).mp h.2
  rw [side_const,loc1] at o
  have z : r.Pairwise (Before P (P (b e)) (side P (P (b e)) (P (a e) - P (b e)))) := by
    apply o.imp_of_mem
    intro i j hi hj he
    unfold Before at *
    rw [c i hi,c j hj]
    simpa using he
  have cc : r.map (side P (P (b e)) (P (a e) - P (b e))) = flip (r.map (color P e)) := by
    rw [flip,List.map_map]; exact List.map_congr_left c
  rw [out_eq G (ab e).ne' p z,cc,flux_flip,neg_neg]

open Classical in
def events (P : Config) (e : Edge) := Finset.univ.filter (Event P e)

theorem segment_total (G : Generic P) (e : Edge) :
    out P (a e) (b e) + out P (b e) (a e) +
      (∑ g ∈ events P e, jmp P e g) = 0 := by
  classical
  obtain ⟨l,hl⟩ := line_regular G e 0 (.inl rfl)
  obtain ⟨r,hr⟩ := line_regular G e 1 (.inr rfl)
  have ini : flux (l.map (color P e)) = out P (a e) (b e) := by
    have nz : ∀ i ∈ l, axis P (loc P e 0) (dir P e) i ≠ 0 := by
      intro i hi; rw [axis_const]; exact G.nz _ _ (Finset.mem_toList.mp (hl.1.mem_iff.mp hi))
    have o := (sorted_key nz).mp hl.2
    rw [side_const,loc0] at o
    exact (out_eq G (ab e).ne (hl.1.trans (rem_perm e).symm) o).symm
  have event : ∀ g ∈ events P e, Event P e g := fun g hg => (Finset.mem_filter.mp hg).2
  have sum := sweep (b := color P e) (s := events P e) (t := time P e) (d := jmp P e)
    (cont_line P e) (Finset.nodup_toList _) hl hr (fun g hg => (event g hg).spec.1)
    (by
      intro g hg k hk eq
      exact G.unique e g k _ (event g hg).1 (event k hk).1 (event g hg).spec.2
        (by rw [eq]; exact (event k hk).spec.2))
    (by
      intro x hx i hi j hj ne eq
      obtain ⟨g,ev,t⟩ := complete G hx (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) ne eq
      exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ev⟩,t⟩)
    (fun g hg => swap_layout G (event g hg) (layouts_spec G (event g hg)))
  rw [ini,final_flux G hr] at sum
  omega
end
end SierksmaCertificate

namespace SierksmaCertificate
noncomputable section
open Classical
variable {P : Config}

def code (e : Edge) := (a e).val * 10 + (b e).val

theorem code_inj : Function.Injective code := by
  intro e g h
  have h1 := (b e).isLt
  have h2 := (b g).isLt
  unfold code at h
  apply Subtype.ext
  apply Prod.ext
  · change a e = a g; apply Fin.ext; omega
  · change b e = b g; apply Fin.ext; omega

def allCross (P : Config) := (Finset.univ : Finset (Edge × Edge)).filter fun p =>
  code p.1 < code p.2 ∧ Event P p.1 p.2 ∧ Event P p.2 p.1

theorem mem_cross {p : Edge × Edge} :
    p ∈ allCross P ↔ code p.1 < code p.2 ∧ Event P p.1 p.2 ∧ Event P p.2 p.1 := by
  simp [allCross]

theorem sum_unordered {α : Type} [Fintype α] (f : α → α → Int) (p : α → α → Prop)
    [DecidableRel p] (r : α → α → Prop) [DecidableRel r]
    (order : ∀ x y, r x y → (p x y ↔ ¬p y x)) (sym : ∀ x y, r x y → r y x) :
    (∑ x, ∑ y, if r x y then f x y else 0) =
      ∑ z ∈ (Finset.univ : Finset (α × α)).filter (fun z => p z.1 z.2 ∧ r z.1 z.2),
        (f z.1 z.2 + f z.2 z.1) := by
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [ite_add_zero, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if p x y ∧ r x y then f y x else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r x y
  · by_cases a : p y x <;> simp [h,sym _ _ h,order _ _ h,a]
  · have g := mt (sym y x) h
    simp [h,g]

theorem sum_out (P : Config) :
    (∑ i, ∑ j ∈ rest i, out P i j) = ∑ e : Edge, (out P (a e) (b e) + out P (b e) (a e)) := by
  have h := sum_unordered (out P) (· < ·) (fun i j => j ≠ i)
    (by intro i j ne; simp only [not_lt];exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (Ne.symm ne)⟩)
    (fun _ _ h => Ne.symm h)
  have eq : ∀ i, rest i = Finset.univ.filter (fun j => j ≠ i) := by
    intro i;ext j;simp [rest]
  simp_rw [eq,Finset.sum_filter]
  rw [h]
  symm
  refine Finset.sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab e,(ab e).ne'⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro p hp
    exact ⟨⟨p,(Finset.mem_filter.mp hp).2.1⟩,Finset.mem_univ _,rfl⟩
  · intros; rfl

theorem sum_jmp (P : Config) :
    (∑ e, ∑ g ∈ events P e, jmp P e g) =
      ∑ p ∈ allCross P, (jmp P p.1 p.2 + jmp P p.2 p.1) := by
  have h := sum_unordered (jmp P) (fun e g => code e < code g)
    (fun e g => Event P e g ∧ Event P g e) (by
      intro e g ap
      have ne : code e ≠ code g := by
        intro eq
        have ee := code_inj eq
        subst g
        exact (mem_free.mp ap.1.1.1).1 rfl
      simp only [not_lt]
      exact ⟨le_of_lt,fun h => lt_of_le_of_ne h ne⟩)
    (fun _ _ h => h.symm)
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro e _
  rw [events,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases v : Event P g e
  · simp [v]
  · simp [jmp,delta,v]

theorem balance (G : Generic P) :
    (∑ i, ∑ j ∈ rest i, out P i j) +
    (∑ p ∈ allCross P, (jmp P p.1 p.2 + jmp P p.2 p.1)) = 0 := by
  rw [sum_out,← sum_jmp,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun e _ => segment_total G e
end
end SierksmaCertificate

namespace SierksmaCertificate
noncomputable section
open Classical

variable {P : Config} {e g : Edge}

def solo (i : Label) : Family := {{i}}
def duo (p : Edge × Edge) : Family := {edge p.1,edge p.2}

theorem edge_card (e : Edge) : (edge e).card = 2 := by simp [edge,(ab e).ne]

theorem duo_inj {p q : Edge × Edge} (hp : p ∈ allCross P) (hq : q ∈ allCross P)
    (eq : duo p = duo q) : p = q := by
  have h := (mem_cross.mp hp).1
  have k := (mem_cross.mp hq).1
  have a : edge p.1 ∈ duo q := by rw [← eq]; simp [duo]
  have b : edge p.2 ∈ duo q := by rw [← eq]; simp [duo]
  simp only [duo,Finset.mem_insert,Finset.mem_singleton,edge_inj.eq_iff] at a b
  rcases a with a | a <;> rcases b with b | b
  · rw [a,b] at h; exact (lt_irrefl _ h).elim
  · exact Prod.ext a b
  · rw [a,b] at h; exact (lt_asymm k h).elim
  · rw [a,b] at h; exact (lt_irrefl _ h).elim

theorem distinct (P : Config) :
    ((Finset.univ.toList.map solo) ++ (allCross P).toList.map duo).Nodup := by
  rw [List.nodup_append]
  refine ⟨(List.nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr ?_,
    (List.nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr ?_,?_⟩
  · intro i _ j _ h;simpa [solo] using h
  · exact fun _ hp _ hq => duo_inj (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq)
  · intro A hA B hB eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hB
    have h : edge p.1 ∈ solo i := by rw [eq];simp [duo]
    simp only [solo,Finset.mem_singleton] at h
    have hn := edge_card p.1
    simp [h] at hn

theorem single_data (G : Generic P) (i : Label) :
    ∃ w : List Bool, w.length = 9 ∧ Center P (solo i) 3 w ∧
      startSum w = ∑ j ∈ rest i, out P i j := by
  obtain ⟨l,f,p,s⟩ := single_ref G i
  have lm : ∀ j, j ∈ l ↔ j ≠ i := by intro j; simp [p.mem_iff,rest]
  refine ⟨l.map f,?_,⟨by simp [solo],P i,l,f,?_,?_,?_,s,rfl⟩, start_eq G p s⟩
  · rw [List.length_map,p.length_eq,Finset.length_toList, rest,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ]
    rfl
  · intro B hb
    simp [solo] at hb
    subst B
    exact ⟨by simp,by simp,subset_convexHull ℝ _ ⟨i,by simp,rfl⟩⟩
  · simp [lm,solo]
  · intro j hj
    simp [lm] at hj
    subst j
    exact ⟨{i},⟨by simp [solo],by simp⟩,fun B h => Finset.mem_singleton.mp h.1⟩

theorem crossed_data (G : Generic P) (p : Edge × Edge) (hp : p ∈ allCross P) :
    ∃ w : List Bool × List Bool, w.1.length + w.2.length = 6 ∧
      Center P (duo p) 2 (w.1 ++ w.2) ∧ crossS w = jmp P p.1 p.2 + jmp P p.2 p.1 := by
  obtain ⟨lt,h,k⟩ := mem_cross.mp hp
  obtain ⟨u,v,l⟩ := layout_exists G h
  have ne : edge p.1 ≠ edge p.2 := fun eq => lt.ne (congrArg code (edge_inj eq))
  have dis : Disjoint (edge p.1) (edge p.2) := by
    apply Finset.disjoint_right.mpr
    intro i hi
    simp only [edge,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact (Finset.mem_sdiff.mp h.1.1).2
    · exact (Finset.mem_sdiff.mp h.1.2).2
  have m : ∀ i, i ∈ u ++ v ↔ i ∉ edge p.1 ∧ i ∉ edge p.2 := by
    intro i
    rw [← List.mem_toFinset,l.rest.2]
    simp [others,free]
  refine ⟨(u.map (color P p.1),v.map (color P p.1)),?_,
    ⟨by simp [duo,ne],loc P p.1 (time P p.1 p.2),u ++ v,color P p.1,
     ?_,?_,?_,?_,List.map_append⟩,jmp_pair G h k l⟩
  · simp only [List.length_map,← List.length_append,← List.toFinset_card_of_nodup l.rest.1,l.rest.2]
    have eq : others p.1 p.2 = Finset.univ \ (edge p.1 ∪ edge p.2) := by
      ext i; simp [others,free,not_or]
    rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint dis,
      edge_card,edge_card,Finset.card_univ]
    rfl
  · intro B hb
    simp only [duo,Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact ⟨by simp [edge],by rw [edge_card];decide,loc_hit _ _ _ h.spec.1⟩
    · rw [common G h k]
      exact ⟨by simp [edge],by rw [edge_card];decide,loc_hit _ _ _ k.spec.1⟩
  · intro i hi B hb
    rw [m] at hi
    simp only [duo,Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact hi.1
    · exact hi.2
  · intro i hi
    rw [m] at hi
    by_cases h1 : i ∈ edge p.1
    · refine ⟨edge p.1,⟨by simp [duo],h1⟩,?_⟩
      rintro B ⟨hb,hb'⟩
      exact (Finset.mem_insert.mp hb).resolve_right fun e =>
        Finset.disjoint_left.mp dis h1 ((Finset.mem_singleton.mp e) ▸ hb')
    · have h2 : i ∈ edge p.2 := by tauto
      refine ⟨edge p.2,⟨by simp [duo],h2⟩,?_⟩
      rintro B ⟨hb,hb'⟩
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hb).resolve_left fun e => h1 (e ▸ hb'))
  · exact l.sorted.sublist ((List.Sublist.refl _).append (List.sublist_cons_of_sublist _ (.refl _)))

theorem generic_bound (G : Generic P) : 36 ≤ total P := by
  choose w len ok eq using single_data G
  have cross : ∀ p : Edge × Edge, ∃ r : List Bool × List Bool, p ∈ allCross P →
      r.1.length + r.2.length = 6 ∧ Center P (duo p) 2 (r.1 ++ r.2) ∧
      crossS r = jmp P p.1 p.2 + jmp P p.2 p.1 := by
    intro p
    by_cases h : p ∈ allCross P
    · obtain ⟨r,q⟩ := crossed_data G p h
      exact ⟨r,fun _ => q⟩
    · exact ⟨([],[]),fun he => (h he).elim⟩
  choose r hr using cross
  refine bound (Finset.univ.toList.map fun i => (solo i,w i))
    ((allCross P).toList.map fun p => (duo p,r p)) ?_ ?_ ?_ ?_ ?_
  · rw [List.length_map,Finset.length_toList,Finset.card_univ]; rfl
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨len i,ok i⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨(hr p (Finset.mem_toList.mp hp)).1,(hr p (Finset.mem_toList.mp hp)).2.1⟩
  · simpa only [List.map_map,Function.comp_def] using distinct P
  · simp only [List.map_map, Function.comp_def]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),
        ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,Finset.toList_toFinset]
    convert balance G using 2
    · exact Finset.sum_congr rfl fun i _ => eq i
    · exact Finset.sum_congr rfl fun p hp => (hr p hp).2.2
end
end SierksmaCertificate

namespace SierksmaCertificate
open Set Filter Topology
theorem dense_analytic (f : Config → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (h : ∃ P, f P ≠ 0) : Dense {P | f P ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U ho hu
  by_contra hn
  obtain ⟨p,hp⟩ := hu
  have e : f =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    by_contra ne
    exact hn ⟨q,hq,ne⟩
  have g := hf.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const e
  obtain ⟨q,hq⟩ := h
  exact hq (congrFun g q)

def resultant (P : Config) (e g h : Edge) :=
  ht P g (a e) * ht P h (b e) - ht P g (b e) * ht P h (a e)

theorem ht_an (e : Edge) (i : Label) : AnalyticOnNhd ℝ (fun P => ht P e i) univ := by
  unfold ht axis dir det
  simp only [Prod.fst_sub,Prod.snd_sub]
  have fst : ∀ j, AnalyticOnNhd ℝ (fun P : Config => (P j).1) univ := fun j =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j : Config →L[ℝ] Plane)).analyticOnNhd _
  have snd : ∀ j, AnalyticOnNhd ℝ (fun P : Config => (P j).2) univ := fun j =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j : Config →L[ℝ] Plane)).analyticOnNhd _
  exact (((fst _).sub (fst _)).mul ((snd _).sub (snd _))).sub
    (((snd _).sub (snd _)).mul ((fst _).sub (fst _)))

theorem res_an (e g h : Edge) : AnalyticOnNhd ℝ (fun P => resultant P e g h) univ :=
  ((ht_an g (a e)).mul (ht_an h (b e))).sub ((ht_an g (b e)).mul (ht_an h (a e)))

theorem ht_ex (e : Edge) (i : Label) (hi : i ∈ free e) :
    ∃ P, ht P e i ≠ 0 := by
  rw [mem_free] at hi
  refine ⟨fun j => if j = a e then (0,0) else if j = b e then (1,0) else (0,1), ?_⟩
  norm_num [ht,axis,dir,det,(ab e).ne',hi]

theorem res_ex (e g h : Edge) (eg : apart e g) (eh : apart e h) (ne : g ≠ h) :
    ∃ P, resultant P e g h ≠ 0 := by
  have sub : ¬edge h ⊆ edge g := fun hs =>
    ne (edge_inj (Finset.eq_of_subset_of_card_le hs (by rw [edge_card,edge_card])).symm)
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp sub
  simp only [edge,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hn
  simp only [apart,mem_free] at eg eh
  let P : Config := fun j => (if j = b e ∨ j = b g then 1 else 0,
    if j = a e ∨ j = b e ∨ j = i then 0 else 1)
  have h1 : ht P g (a e) = -1 := by
    norm_num [ht,axis,dir,det,P,eg,(ab e).ne,(ab g).ne,Ne.symm eg.2.1,
      Ne.symm hn.1,Ne.symm hn.2]
  have h2 : ht P g (b e) = -1 := by
    norm_num [ht,axis,dir,det,P,eg,(ab e).ne,(ab g).ne,
      Ne.symm hn.1,Ne.symm hn.2]
  have eq : ht P h (b e) - ht P h (a e) = (P (a h)).2 - (P (b h)).2 := by
    have e0 : P (a e) = (0,0) := by simp [P,(ab e).ne,Ne.symm eg.2.1]
    have e1 : P (b e) = (1,0) := by simp [P]
    simp only [ht,axis,dir,det,Prod.fst_sub,Prod.snd_sub,e0,e1]
    ring
  refine ⟨P,?_⟩
  rw [resultant,h1,h2,neg_one_mul,neg_one_mul,neg_sub_neg,← neg_sub,eq,neg_ne_zero]
  rcases hi with rfl|rfl <;> norm_num [P,eh,(ab h).ne,(ab h).ne']

abbrev Triple := {p : Edge × Label // p.2 ∈ free p.1}
abbrev Sext := {p : Edge × Edge × Edge // apart p.1 p.2.1 ∧ apart p.1 p.2.2 ∧ p.2.1 ≠ p.2.2}

theorem dense_generic : Dense {P | Generic P} := by
  let F := fun (i : Triple) (P : Config) => ht P i.val.1 i.val.2
  let H := fun (i : Sext) (P : Config) => resultant P i.val.1 i.val.2.1 i.val.2.2
  have nz : Dense (⋂ i : Triple, {P | F i P ≠ 0}) := by
    apply dense_iInter_of_isOpen
    · intro i; exact isOpen_ne_fun (continuousOn_univ.mp (ht_an i.val.1 i.val.2).continuousOn) continuous_const
    · intro i; exact dense_analytic _ (ht_an _ _) (ht_ex _ _ i.property)
  have res : Dense (⋂ i : Sext, {P | H i P ≠ 0}) := by
    apply dense_iInter_of_isOpen
    · intro i; exact isOpen_ne_fun (continuousOn_univ.mp (res_an i.val.1 i.val.2.1 i.val.2.2).continuousOn) continuous_const
    · intro i; exact dense_analytic _ (res_an _ _ _) (res_ex _ _ _ i.property.1 i.property.2.1 i.property.2.2)
  have ho : IsOpen (⋂ i : Sext, {P | H i P ≠ 0}) := by
    apply isOpen_iInter_of_finite
    intro i; exact isOpen_ne_fun (continuousOn_univ.mp (res_an i.val.1 i.val.2.1 i.val.2.2).continuousOn) continuous_const
  apply (nz.inter_of_isOpen_right res ho).mono
  intro P h
  constructor
  · exact fun e i hi => Set.mem_iInter.mp h.1 ⟨(e,i),hi⟩
  · intro e g k t eg ek a1 a2
    by_contra ne
    have n : resultant P e g k ≠ 0 := Set.mem_iInter.mp h.2 ⟨(e,g,k),eg,ek,ne⟩
    apply n
    rw [test_eq] at a1 a2
    unfold resultant
    linear_combination (ht P k (b e) - ht P k (a e))*a1 - (ht P g (b e) - ht P g (a e))*a2

end SierksmaCertificate

-- Closedness argument adapted from the verified TenLabelClosedTransfer proof by astra_gb_sniper_1797142666_1.
namespace TenClosed

abbrev Plane := ℝ × ℝ
abbrev Config := Fin 10 → Plane
abbrev Block := Finset (Fin 10)

noncomputable def bary (B : Block) (P : Config) (w : stdSimplex ℝ B) : Plane :=
  ∑ i : B, w.val i • P i

lemma bary_mem (B : Block) (P : Config) (y : Plane) :
    y ∈ convexHull ℝ (P '' (B : Set (Fin 10))) ↔
      ∃ w : stdSimplex ℝ B, bary B P w = y := by
  classical
  constructor
  · rw [Set.image_eq_range, convexHull_range_eq_exists_affineCombination]
    rintro ⟨s, w, h, h1, rfl⟩
    have hw : ∑ i : B, (s : Set B).indicator w i = 1 := by
      exact (Finset.sum_indicator_subset _ s.subset_univ).trans h1
    refine ⟨⟨_, ?_, hw⟩, ?_⟩
    · intro i
      by_cases hi : i ∈ s
      · simpa [hi] using h i hi
      · simp [hi]
    · rw [Finset.affineCombination_indicator_subset _ _ s.subset_univ,
        Finset.affineCombination_eq_linear_combination _ _ _ hw]
      rfl
  · rintro ⟨w, rfl⟩
    exact mem_convexHull_of_exists_fintype w.val (fun i : B => P i) w.property.1
      w.property.2 (fun i => ⟨i.val, i.property, rfl⟩) rfl

lemma project {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (p : X → Y → Prop) (h : IsClosed {z : X × Y | p z.1 z.2}) :
    IsClosed {x | ∃ y, p x y} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨(x,y), hy, rfl⟩, by rintro ⟨⟨x,y⟩, hxy, rfl⟩; exact ⟨y,hxy⟩⟩

lemma cont {X : Type} [TopologicalSpace X] (B : Block)
    {P : X → Config} {w : X → stdSimplex ℝ B} (hp : Continuous P) (hw : Continuous w) :
    Continuous (fun x => bary B (P x) (w x)) := by
  unfold bary
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp hw)).smul
    ((continuous_apply i.val).comp hp)

lemma closedHull {X : Type} [TopologicalSpace X] (B : Block)
    {P : X → Config} {y : X → Plane} (hp : Continuous P) (hy : Continuous y) :
    IsClosed {x | y x ∈ convexHull ℝ (P x '' (B : Set (Fin 10)))} := by
  simp_rw [bary_mem]
  apply project
  exact isClosed_eq (cont B (hp.comp continuous_fst) continuous_snd) (hy.comp continuous_fst)

lemma common (F : Finset Block) (hf : F.Nonempty) :
    IsClosed {P : Config | ∃ y : Plane, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))} := by
  obtain ⟨A,hA⟩ := hf
  have h : IsClosed {P : Config | ∃ w : stdSimplex ℝ A, ∀ B ∈ F,
      bary A P w ∈ convexHull ℝ (P '' (B : Set (Fin 10)))} := by
    apply project
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro B
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => closedHull B continuous_fst
      (cont A continuous_fst continuous_snd)
  convert h using 1
  ext P
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := (bary_mem A P y).mp (hy A hA)
    exact ⟨w, hy⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw⟩

lemma threshold {X I : Type} [TopologicalSpace X] [Fintype I]
    (p : X → I → Prop) [∀ x, DecidablePred (p x)]
    (h : ∀ i, IsClosed {x | p x i}) (m : ℕ) :
    IsClosed {x | m ≤ (Finset.univ.filter (p x)).card} := by
  classical
  simp_rw [Finset.le_card_iff_exists_subset_card]
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro s
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ isClosed_const
  have e : ∀ x, s ⊆ Finset.univ.filter (p x) ↔ ∀ i ∈ s, p x i := by
    intro x
    simp [Finset.subset_iff]
  simp_rw [e]
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => h i

end TenClosed

theorem SierksmaCertificate.closed (m : ℕ) :
    IsClosed {P : SierksmaCertificate.Config | m ≤ SierksmaCertificate.total P} := by
  classical
  unfold SierksmaCertificate.total
  apply TenClosed.threshold SierksmaCertificate.Valid _ m
  intro F
  unfold SierksmaCertificate.Valid SierksmaCertificate.Hit
  by_cases hf : F.card = 4
  · rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    exact isClosed_const.inter (isClosed_const.inter (isClosed_const.inter
      (TenClosed.common F (Finset.card_pos.mp (by omega)))))
  · simp [hf]

theorem Conjectures.Goldbach.SierksmaTenPlanarLabelsFourParts : (by
  classical
  exact
    let valid := fun (P : Fin 10 → ℝ × ℝ) (F : Finset (Finset (Fin 10))) =>
      F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 10, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : ℝ × ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))
    ∀ P : Fin 10 → ℝ × ℝ, 36 ≤ (Finset.univ.filter (valid P)).card) := by
  classical
  intro valid P
  have hsub : {Q | SierksmaCertificate.Generic Q} ⊆
      {Q | 36 ≤ SierksmaCertificate.total Q} := fun _ h => SierksmaCertificate.generic_bound h
  have h := (SierksmaCertificate.closed 36).closure_subset_iff.mpr hsub
  rw [SierksmaCertificate.dense_generic.closure_eq] at h
  have ht : 36 ≤ SierksmaCertificate.total P := h (Set.mem_univ P)
  unfold SierksmaCertificate.total at ht
  refine le_trans ht (Finset.card_le_card ?_)
  intro F hF
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ F,(Finset.mem_filter.mp hF).2⟩
