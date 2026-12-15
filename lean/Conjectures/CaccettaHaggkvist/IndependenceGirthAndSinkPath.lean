import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Find

namespace SinkPaths
open Finset
open scoped Classical

variable {V : Type} {A : V → V → Prop} {p q i j a m : ℕ} {x y z : V}

def Walk (A : V → V → Prop) (d : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f d = y ∧ ∀ i < d, A (f i) (f (i + 1))

def Cycle (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def IndepLe (A : V → V → Prop) (a : ℕ) : Prop :=
  ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y) → S.card ≤ a

lemma edge (h : A x y) : Walk A 1 x y := by
  refine ⟨fun k => if k = 0 then x else y,by simp,by simp,?_⟩
  intro k hk
  have : k = 0 := by omega
  simpa [this] using h

lemma Walk.join (h : Walk A p x y) (t : Walk A q y z) : Walk A (p+q) x z := by
  obtain ⟨f,f0,fp,fh⟩ := h
  obtain ⟨g,g0,gq,gh⟩ := t
  let u := fun i : ℕ => if i < p then f i else g (i-p)
  have lo : ∀ i ≤ p, u i = f i := by
    intro i h
    by_cases a : i < p
    · exact ite_eq_left a
    · have : i = p := by omega
      simp [u,this,g0,fp]
  have hi : ∀ i, p ≤ i → u i = g (i-p) := fun _ h => ite_eq_right (by omega)
  refine ⟨u,(lo 0 (by omega)).trans f0,by rw [hi _ (by omega),Nat.add_sub_cancel_left,gq],?_⟩
  intro i h
  by_cases a : i < p
  · rw [lo _ (by omega),lo _ (by omega)]
    exact fh _ a
  · rw [hi _ (by omega),hi _ (by omega),show i+1-p=i-p+1 by omega]
    exact gh _ (by omega)

lemma segment {f : ℕ → V} (h : ∀ i < m, A (f i) (f (i+1)))
    (lo : i ≤ j) (hi : j ≤ m) : Walk A (j-i) (f i) (f j) := by
  refine ⟨fun t => f (i+t),by simp,?_,?_⟩
  · change f (i+(j-i)) = f j
    rw [show i+(j-i)=j by omega]
  intro t ht
  change A (f (i+t)) (f (i+(t+1)))
  rw [← Nat.add_assoc]
  exact h _ (by omega)

lemma diff {f : ℕ → V} (h : ∀ i < m, A (f i) (f (i+1)))
    (lo : i < j) (hi : j ≤ m) (e : f i = f j) : Walk A (j-i) (f i) (f i) := by
  have w := segment h lo.le hi
  rw [← e] at w
  exact w

lemma thin {f : ℕ → V} (h : ∀ i < m, A (f i) (f (i+1)))
    (bound : IndepLe A a)
    (back : ∀ x n, 0 < n → n ≤ 2*a+1 → ¬ Walk A n x x)
    (opt : ∀ n, 0 < n → n < m → ¬ Walk A n (f 0) (f m)) :
    m < 2*a := by
  by_contra long
  let g := fun i : ℕ => f (2*i)
  have sep : ∀ i j : ℕ, i < j → j ≤ a → g i ≠ g j ∧ ¬ A (g i) (g j) ∧ ¬ A (g j) (g i) := by
    intro i j ij ja
    dsimp only [g]
    refine ⟨fun e => back _ (2*j-2*i) (by omega) (by omega)
      (diff h (by omega) (by omega) e),?_,?_⟩
    · intro e
      have up := segment (i := 0) (j := 2*i) h (by omega) (by omega)
      have dn := segment (i := 2*j) (j := m) h (by omega) (by omega)
      exact opt (2*i-0+1+(m-2*j)) (by omega) (by omega) ((up.join (edge e)).join dn)
    intro e
    have mid := segment (i := 2*i) (j := 2*j) h (by omega) (by omega)
    exact back _ (2*j-2*i+1) (by omega) (by omega) (mid.join (edge e))
  have inj : Set.InjOn g (range (a+1)) := by
    intro i hi j hj eq
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    rcases lt_trichotomy i j with lt|r|gt
    · exact False.elim ((sep i j lt (by omega)).1 eq)
    · exact r
    · exact False.elim ((sep j i gt (by omega)).1 eq.symm)
  have small : ((range (a+1)).image g).card ≤ a := by
    apply bound
    intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    rcases lt_trichotomy i j with lt|r|gt
    · exact (sep i j lt (by omega)).2.1
    · exact False.elim (ne (congrArg g r))
    · exact (sep j i gt (by omega)).2.2
  rw [card_image_of_injOn inj,card_range] at small
  omega

lemma close (h : Cycle A m) (hp : 0 < m) : ∃ x, Walk A m x x := by
  obtain ⟨f, _, hf⟩ := h
  let g := fun i : ℕ => f ⟨i % m, Nat.mod_lt _ hp⟩
  refine ⟨g 0,g,rfl,by simp [g],?_⟩
  intro i hi
  dsimp only [g]
  rw [show (⟨i % m,Nat.mod_lt _ hp⟩ : Fin m) = ⟨i,hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
  exact hf ⟨i,hi⟩

lemma smallCycle (free : ∀ x, ¬ A x x) (bound : IndepLe A a)
    (hc : ∃ m, 2 ≤ m ∧ Cycle A m) : ∃ m, 2 ≤ m ∧ m ≤ 2*a+1 ∧ Cycle A m := by
  have h : ∃ n, 0 < n ∧ ∃ x, Walk A n x x := by
    obtain ⟨n,hn,c⟩ := hc
    exact ⟨n,by omega,close c (by omega)⟩
  let m := Nat.find h
  obtain ⟨hm,x,f,hf,fx,hw⟩ := Nat.find_spec h
  change 0 < m at hm
  change f m = x at fx
  change ∀ i < m, A (f i) (f (i+1)) at hw
  have opt : ∀ y n, 0 < n → n < m → ¬ Walk A n y y := by
    intro y n hn hnm w
    have : m ≤ n := Nat.find_min' h ⟨hn,y,w⟩
    omega
  have two : 2 ≤ m := by
    by_contra no
    have t := hw 0 hm
    rw [show 0+1=m by omega,fx,hf] at t
    exact free x t
  have ml : m ≤ 2*a+1 := by
    by_contra high
    have low := thin hw bound (fun y n pn bn => opt y n pn (by omega))
      (fun n pn sn => by rw [hf,fx]; exact opt x n pn sn)
    omega
  have different : ∀ i j : ℕ, i < j → j < m → f i ≠ f j := by
    intro i j lo hi eq
    exact opt _ (j-i) (by omega) (by omega) (diff hw lo hi.le eq)
  refine ⟨m,two,ml,fun i => f i.val,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|r|gt
    · exact False.elim (different _ _ lt j.isLt eq)
    · exact r
    · exact False.elim (different _ _ gt i.isLt eq.symm)
  intro i
  change A (f i.val) (f ((i.val+1) % m))
  have t := hw _ i.isLt
  by_cases b : i.val+1 < m
  · rw [Nat.mod_eq_of_lt b]
    exact t
  have e : i.val+1 = m := by omega
  rw [e,fx] at t
  rw [e,Nat.mod_self,hf]
  exact t

lemma sink [Fintype V] (acyc : ∀ x n, 0 < n → ¬ Walk A n x x) (v : V) :
    ∃ m, ∃ w, Walk A m v w ∧ ∀ u, ¬ A w u := by
  by_contra no
  have grow : ∀ m, ∃ w, Walk A m v w := by
    intro m
    induction m with
    | zero => exact ⟨v,fun _ => v,rfl,rfl,by simp⟩
    | succ m ih =>
      obtain ⟨w,pw⟩ := ih
      have step : ∃ u, A w u := by
        by_contra absent
        exact no ⟨m,w,pw,fun u hu => absent ⟨u,hu⟩⟩
      obtain ⟨u,hu⟩ := step
      exact ⟨u,pw.join (edge hu)⟩
  let n := Fintype.card V
  obtain ⟨_,f,_,_,hw⟩ := grow n
  have neq : ∀ i j, i < j → j ≤ n → f i ≠ f j := by
    intro i j lo hi eq
    exact acyc _ (j-i) (by omega) (diff hw lo hi eq)
  have inj : Function.Injective (fun i : Fin (n+1) => f i.val) := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|r|gt
    · exact False.elim (neq _ _ lt (by omega) eq)
    · exact r
    · exact False.elim (neq _ _ gt (by omega) eq.symm)
  have sz := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at sz
  change n+1 ≤ n at sz
  omega

lemma smallSink [Fintype V] (bound : IndepLe A a)
    (acyc : ∀ x n, 0 < n → ¬ Walk A n x x) (v : V) :
    ∃ w : V, ∃ m, m ≤ 2*a-1 ∧ Walk A m v w ∧ ∀ u, ¬ A w u := by
  have h := sink acyc v
  let m := Nat.find h
  obtain ⟨w,hw,stop⟩ := Nat.find_spec h
  change Walk A m v w at hw
  refine ⟨w,m,?_,hw,stop⟩
  obtain ⟨f,h0,hm,step⟩ := hw
  have opt : ∀ n, 0 < n → n < m → ¬ Walk A n (f 0) (f m) := by
    rw [h0,hm]
    intro n _ lt p
    have : m ≤ n := Nat.find_min' h ⟨w,p,stop⟩
    omega
  have := thin step bound (fun x n hn _ => acyc x n hn) opt
  omega

end SinkPaths

theorem Conjectures.CaccettaHaggkvist.IndependenceGirthAndSinkPath : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
      ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Acyclic : Rel → Prop := fun A => ∀ v m, 0 < m → ¬ Walk A m v v
    let IndepSet : Rel → Finset V → Prop := fun A S =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
    let IndepLe : Rel → ℕ → Prop := fun A a =>
      ∀ S : Finset V, IndepSet A S → S.card ≤ a
    ∀ A a, (∀ i, ¬ A i i) → IndepLe A a →
      ((∃ m, 2 ≤ m ∧ Cycle A m) → ∃ m, 2 ≤ m ∧ m ≤ 2 * a + 1 ∧ Cycle A m) ∧
      (Acyclic A → 1 ≤ a → ∀ v : V, ∃ w : V, ∃ m, m ≤ 2 * a - 1 ∧ Walk A m v w ∧ ∀ u : V, ¬ A w u)) := by
  classical
  intro V inst ne
  dsimp only
  intro A a free bound
  exact ⟨SinkPaths.smallCycle free bound, fun ac _ v => SinkPaths.smallSink bound ac v⟩
