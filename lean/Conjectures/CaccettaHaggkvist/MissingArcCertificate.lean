import Mathlib

noncomputable section
namespace T338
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

def plus (A : V → V → Prop) (a b x y : V) := A x y ∨ (x = a ∧ y = b)

lemma splitArc {a b : V} (h : path (plus A a b) m u v) :
    path A m u v ∨ ∃ i j, i + j < m ∧ path A i u a ∧ path A j b v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨f,rfl,rfl,_⟩ := h
    exact Or.inl (nil _ _)
  | succ m ih =>
    obtain ⟨f,hf,rfl,hs⟩ := h
    have prev := ih (v := f m) ⟨f,hf,rfl,fun i hi => hs i (by omega)⟩
    rcases hs m (by omega) with edge | ⟨ha,hb⟩
    · rcases prev with p | ⟨i,j,lt,p,q⟩
      · exact Or.inl (snoc p edge)
      · exact Or.inr ⟨i,j+1,by omega,p,snoc q edge⟩
    · rw [hb]
      rcases prev with p | ⟨i,j,lt,p,_⟩
      · exact Or.inr ⟨m,0,by omega,ha ▸ p,nil _ _⟩
      · exact Or.inr ⟨i,0,by omega,p,nil _ _⟩

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Visible : Rel → Prop := fun A => ∀ u v, ¬ A v u → Within A u v (k-1)
    (2 ≤ k → ∀ A, Avoid A → (Sat A ↔ Visible A))
) := by
  classical
  intro k V inst non Rel Walk Avoid Within AddArc Sat Visible hk A ha
  constructor
  · intro h u v ne
    have hh := h v u ne
    change ¬ ∀ z m, 0 < m → m ≤ k → ¬ path (plus A v u) m z z at hh
    push Not at hh
    obtain ⟨z,m,hp,hk',p⟩ := hh
    rcases splitArc p with q | ⟨i,j,lt,q,r⟩
    · exact (ha z m hp hk' q).elim
    · exact ⟨j+i,by omega,join r q⟩
  · intro h i j ne free
    obtain ⟨n,hn,f,hf,he,hs⟩ := h j i ne
    have p : path (plus A i j) n j i :=
      ⟨f,hf,he,fun l hl => Or.inl (hs l hl)⟩
    exact free j (n+1) (by omega) (by omega) (snoc p (Or.inr ⟨rfl,rfl⟩))

end T338
end

theorem Conjectures.CaccettaHaggkvist.MissingArcCertificate : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Visible : Rel → Prop := fun A => ∀ u v, ¬ A v u → Within A u v (k-1)
    (2 ≤ k → ∀ A, Avoid A → (Sat A ↔ Visible A))
) := by
  classical
  exact T338.bound
