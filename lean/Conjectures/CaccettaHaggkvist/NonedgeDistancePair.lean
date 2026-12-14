import Mathlib

noncomputable section
namespace T370
open Finset
-- Path operations adapted from my MissingArcCertificate proof.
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
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    (2 ≤ k → ∀ A, Avoid A → Sat A → ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse A u v i ∧ Lapse A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < k ∧ j < k ∧ k < i+j)
) := by
  classical
  intro k V inst non Rel Walk Avoid Lapse AddArc Sat hk A ha sat u v uv nu nv
  have shortest (a b : V) (missing : ¬ A b a) : ∃ l, Lapse A a b l ∧ l < k := by
    have hh := sat b a missing
    change ¬ ∀ z m, 0 < m → m ≤ k → ¬ path (plus A b a) m z z at hh
    push Not at hh
    obtain ⟨z,m,hp,hk',p⟩ := hh
    have ex : ∃ l, path A l a b ∧ l < k := by
      rcases splitArc p with q | ⟨i,j,lt,q,r⟩
      · exact (ha z m hp hk' q).elim
      · exact ⟨j+i,join r q,by omega⟩
    have spec := Nat.find_spec ex
    exact ⟨Nat.find ex,⟨spec.1,fun i hi h => Nat.find_min ex hi ⟨h,hi.trans spec.2⟩⟩,spec.2⟩
  have low (a b : V) (ne : a ≠ b) (no : ¬ A a b) (l) (p : Walk A l a b) : 2 ≤ l := by
    obtain ⟨f,hf,he,hs⟩ := p
    by_contra! h
    rcases show l = 0 ∨ l = 1 by omega with rfl|rfl
    · exact ne (hf.symm.trans he)
    · apply no
      rw [← hf,← he]
      exact hs 0 (by omega)
  obtain ⟨i,hi,ik⟩ := shortest u v nv
  obtain ⟨j,hj,jk⟩ := shortest v u nu
  have ip := low u v uv nu i hi.1
  have jp := low v u uv.symm nv j hj.1
  refine ⟨i,j,hi,hj,ip,jp,ik,jk,?_⟩
  exact lt_of_not_ge fun le => ha u (i+j) (by omega) le (join hi.1 hj.1)

end T370
end

theorem Conjectures.CaccettaHaggkvist.NonedgeDistancePair : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    (2 ≤ k → ∀ A, Avoid A → Sat A → ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse A u v i ∧ Lapse A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < k ∧ j < k ∧ k < i+j)
) := by
  classical
  exact T370.bound
