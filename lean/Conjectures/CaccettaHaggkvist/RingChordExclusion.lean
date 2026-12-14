import Mathlib

noncomputable section
namespace T341
open Finset
variable {V : Type} {A : V → V → Prop} {u v w : V} {m n : ℕ}
def path (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))

lemma nil (A : V → V → Prop) (v : V) : path A 0 v v :=
  ⟨fun _ => v,rfl,rfl,by intro i h; omega⟩

lemma snoc (p : path A m u v) (e : A v w) : path A (m+1) u w := by
  obtain ⟨f,hf,he,hs⟩ := p
  refine ⟨fun i => if i ≤ m then f i else w,?_,?_,?_⟩
  · simpa using hf
  · simp
  · intro i hi
    by_cases h : i = m
    · subst i
      simpa [he] using e
    · simpa [show i ≤ m by omega,show i+1 ≤ m by omega] using hs i (by omega)

lemma join (p : path A m u v) (q : path A n v w) : path A (m+n) u w := by
  induction n generalizing w with
  | zero =>
    obtain ⟨f,ha,hb,_⟩ := q
    exact (ha.symm.trans hb) ▸ p
  | succ n ih =>
    obtain ⟨f,hf,rfl,hs⟩ := q
    exact snoc (ih ⟨f,hf,rfl,fun i hi => hs i (by omega)⟩) (hs n (by omega))

lemma segment {k i j : ℕ} {f : ℕ → V} (steps : ∀ a ≤ k, A (f a) (f (a+1)))
    (hij : i ≤ j) (hj : j ≤ k+1) : path A (j-i) (f i) (f j) := by
  refine ⟨fun n => f (i+n),rfl,congrArg f (by omega),?_⟩
  intro a ha
  exact steps (i+a) (by omega)

lemma sing [DecidableEq V] (S : Finset V) (p : V → Prop) [DecidablePred p] [Fintype V]
    (ex : ∃ x ∈ S, p x) (uniq : ∀ x ∈ S, ∀ y ∈ S, p x → p y → x = y) :
    (S ∩ univ.filter p).card = 1 := by
  obtain ⟨x,hx,px⟩ := ex
  apply card_eq_one.mpr
  refine ⟨x,?_⟩
  ext y
  rw [mem_inter, mem_filter, mem_singleton]
  exact ⟨fun h => uniq y h.1 x hx h.2.2 px,
    fun e => e.symm ▸ (show x ∈ S ∧ x ∈ univ ∧ p x from ⟨hx,mem_univ _,px⟩)⟩

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    (2 ≤ k → ∀ A f, Avoid A → Word A f → Chordless A (SetOf f))
) := by
  classical
  intro k V inst ne Rel Out Rev Walk Avoid Chordless Word SetOf hk A f ha hf
  obtain ⟨last,step⟩ := hf
  have inS (i : ℕ) (hi : i ≤ k) : f i ∈ SetOf f := mem_image_of_mem f (mem_range.mpr (Nat.lt_succ_of_le hi))
  have diff (i j : ℕ) (lt : i < j) (le : j ≤ k) (eq : f i = f j) : False := by
    have h := segment (i := i) (j := j) step lt.le (by omega)
    rw [← eq] at h
    exact ha (f i) (j-i) (by omega) (by omega) h
  have chord (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (edge : A (f i) (f j)) :
      j = i+1 ∨ (i = k ∧ j = 0) := by
    by_cases h : j ≤ i
    · by_contra n
      have p := segment (i := j) (j := i) step h (by omega)
      exact ha (f j) (i-j+1) (by omega) (by omega) (snoc p edge)
    · by_contra n
      have p := segment (i := j) (j := k+1) step (by omega) le_rfl
      rw [last] at p
      have q := segment (i := 0) (j := i) step (by omega) (by omega)
      exact ha (f j) (k+1-j+(i-0)+1) (by omega) (by omega) (snoc (join p q) edge)
  refine ⟨?_,?_,?_⟩
  · refine (card_image_iff.mpr ?_).trans (card_range _)
    intro i hi j hj e
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (diff i j h (by omega) e).elim
    · exact h
    · exact (diff j i h (by omega) e.symm).elim
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have li : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    apply sing (SetOf f) (A (f i))
    · refine ⟨f (i+1),?_,step i li⟩
      by_cases h : i = k
      · rw [h,last]
        exact inS 0 (by omega)
      exact inS _ (by omega)
    · intro x hx y hy a b
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
      have lj := Nat.le_of_lt_succ (mem_range.mp hj)
      have ll := Nat.le_of_lt_succ (mem_range.mp hl)
      have u := chord i j li lj a
      have v := chord i l li ll b
      exact congrArg f (by omega)
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have li := Nat.le_of_lt_succ (mem_range.mp hi)
    apply sing (SetOf f) (fun w => A w (f i))
    · cases i with
      | zero =>
        refine ⟨f k,inS _ le_rfl,?_⟩
        rw [← last]
        exact step k le_rfl
      | succ i => exact ⟨f i,inS i (by omega),step i (by omega)⟩
    · intro x hx y hy a b
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
      have lj := Nat.le_of_lt_succ (mem_range.mp hj)
      have ll := Nat.le_of_lt_succ (mem_range.mp hl)
      have u := chord j i lj li a
      have v := chord l i ll li b
      exact congrArg f (by omega)

end T341
end

theorem Conjectures.CaccettaHaggkvist.RingChordExclusion : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    (2 ≤ k → ∀ A f, Avoid A → Word A f → Chordless A (SetOf f))
) := by
  classical
  exact T341.bound
